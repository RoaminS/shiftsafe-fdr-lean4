module
/- Copyright 2026 Romain Kocupyr.
Released under Apache 2.0 license as described at https://www.apache.org/licenses/LICENSE-2.0
-/
public import Mathlib

@[expose] public section
noncomputable section

namespace ShiftSafeFDR

open scoped BigOperators

/-! ## Section 1: Finite Probability Spaces and Batch Selection Primitives -/

/-- Boolean indicator cast to `ℝ` (`true ↦ 1`, `false ↦ 0`). -/
def b2r (b : Bool) : ℝ := if b then 1 else 0

/-- A finite probability distribution `P` on `Ω`. -/
def IsProbDist {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) : Prop :=
  (∀ ω : Ω, 0 ≤ P ω) ∧ (∑ ω : Ω, P ω) = 1

/-- Expectation of a real random variable `f` under finite distribution `P`. -/
def expect {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, P ω * f ω

/-- Total number of discoveries (rejections) for boolean decision vector `R`. -/
def rejCount {m : ℕ} (R : Fin m → Bool) : ℝ :=
  ∑ j : Fin m, b2r (R j)

/-- Number of false discoveries (`H j = true` and `R j = true`). -/
def falseDisc {m : ℕ} (H R : Fin m → Bool) : ℝ :=
  ∑ j : Fin m, b2r (H j && R j)

/-- False Discovery Proportion `FDP(H, R) = V / max(1, |R|)`. -/
def fdp {m : ℕ} (H R : Fin m → Bool) : ℝ :=
  falseDisc H R / max 1 (rejCount R)

/-- Site-weighted shift-compensated self-consistency predicate:
every rejected hypothesis `j` satisfies `m * ρ_j ≤ α * w_j * |R| * E_j`. -/
def IsShiftSafeSelfConsistent {m : ℕ} (α : ℝ) (ρ w E : Fin m → ℝ) (R : Fin m → Bool) : Prop :=
  ∀ j : Fin m, R j = true → (m : ℝ) * ρ j ≤ α * w j * rejCount R * E j

/-- Maximal self-consistent selection predicate characterizing weighted `ShiftSafe-eBH`. -/
def IsShiftSafeEbh {m : ℕ} (α : ℝ) (ρ w E : Fin m → ℝ) (R : Fin m → Bool) : Prop :=
  IsShiftSafeSelfConsistent α ρ w E R ∧
  ∀ R' : Fin m → Bool, IsShiftSafeSelfConsistent α ρ w E R' → rejCount R' ≤ rejCount R

/-! ## Section 2: Online Sequential Testing, Stopping Times, and Wealth Processes -/

/-- Number of rejections strictly before step `t` in a horizon-`T` online stream. -/
def prevRej {T : ℕ} (R : Fin T → Bool) (t : Fin T) : ℝ :=
  ∑ s : Fin T, if s.val < t.val then b2r (R s) else 0

/-- Cumulative rejections up to stopping time `τ` (indices `t.val < τ`). -/
def stopRej {T : ℕ} (R : Fin T → Bool) (τ : ℕ) : ℝ :=
  ∑ t : Fin T, if t.val < τ then b2r (R t) else 0

/-- Cumulative false discoveries up to stopping time `τ`. -/
def stopFalseDisc {T : ℕ} (H R : Fin T → Bool) (τ : ℕ) : ℝ :=
  ∑ t : Fin T, if t.val < τ then b2r (H t && R t) else 0

/-- Stopped False Discovery Proportion at stopping time `τ`. -/
def stopFdp {T : ℕ} (H R : Fin T → Bool) (τ : ℕ) : ℝ :=
  stopFalseDisc H R τ / max 1 (stopRej R τ)

/-- Online shift-compensated rejection threshold rule: `R_t = true → ρ_t ≤ φ_t * E_t`. -/
def OnlineThreshRule {T : ℕ} (ρ φ E : Fin T → ℝ) (R : Fin T → Bool) : Prop :=
  ∀ t : Fin T, R t = true → ρ t ≤ φ t * E t

/-- Recursive wealth sequence for adaptive `ShiftSafe-e-GAI-FDR` (`γ_t ∈ [0, 1)`):
`W_{t+1} = W_t * (1 - γ_t)` after investing `φ_t = γ_t * (D_{t-1} + 1) * W_t`. -/
def egaiFdrWealth (α : ℝ) (γ : ℕ → ℝ) : ℕ → ℝ
  | 0 => α
  | t + 1 => egaiFdrWealth α γ t * (1 - γ t)

/-- Recursive wealth sequence for `ShiftSafe-e-GAI-mFDR` with full `+α` regeneration
after the first rejection (`D_t ≥ 1`). -/
def egaiMfdrWealth (α : ℝ) (γ : ℕ → ℝ) (R : ℕ → Bool) : ℕ → ℝ
  | 0 => α
  | t + 1 =>
      let W := egaiMfdrWealth α γ R t
      let hadPrev : Bool := (List.range t).any R
      W * (1 - γ t) + if R t && hadPrev then α else 0

/-! ## Section 3: Explicit Finite Branching-Tree Filtration for Online e-GAI -/

/-- Explicit finite-horizon adaptive decision tree with branching factor `K`.
At each internal node, the decision-maker chooses predictable shift bound `ρ > 0`
and investment `φ ≥ 0` BEFORE observing branch `a : Fin K` (probability `π a`,
null indicator `H a`, e-value `E a`, rejection `R a`, and next subtree `next a`). -/
inductive OnlineTree (K : ℕ) : Type
  | stop : OnlineTree K
  | step
      (π : Fin K → ℝ)
      (H : Fin K → Bool)
      (E : Fin K → ℝ)
      (R : Fin K → Bool)
      (ρ φ : ℝ)
      (next : Fin K → OnlineTree K) : OnlineTree K

/-- Exact tree expectation of stopped FDP starting from accumulated false discoveries `V`
and total discoveries `D`. -/
def treeFdp {K : ℕ} : OnlineTree K → ℝ → ℝ → ℝ
  | .stop, V, D => V / max 1 D
  | .step π H E R _ _ next, V, D =>
      let _ := E
      ∑ a : Fin K, π a * treeFdp (next a) (V + b2r (H a && R a)) (D + b2r (R a))

/-- Exact tree expectation of the mFDR linear potential `V - α * max(1, D)`. -/
def treeMfdrExcess {K : ℕ} (α : ℝ) : OnlineTree K → ℝ → ℝ → ℝ
  | .stop, V, D => V - α * max 1 D
  | .step π H E R _ _ next, V, D =>
      let _ := E
      ∑ a : Fin K, π a * treeMfdrExcess α (next a) (V + b2r (H a && R a)) (D + b2r (R a))

/-- Validity predicate for an adaptive `ShiftSafe-e-GAI-FDR` tree with initial wealth `W`
and current accumulated discovery count `D ≥ 0`. -/
def TreeFdrValid {K : ℕ} : OnlineTree K → ℝ → ℝ → Prop
  | .stop, W, _ => 0 ≤ W
  | .step π H E R ρ φ next, W, D =>
      IsProbDist π ∧
      0 < ρ ∧ 0 ≤ φ ∧ (∀ a, 0 ≤ E a) ∧
      (∀ a, R a = true → ρ ≤ φ * E a) ∧
      (∑ a : Fin K, π a * (b2r (H a) * E a)) ≤ ρ ∧
      φ / (D + 1) ≤ W ∧
      ∀ a : Fin K, TreeFdrValid (next a) (W - φ / (D + 1)) (D + b2r (R a))

/-- Validity predicate for an adaptive `ShiftSafe-e-GAI-mFDR` tree with wealth recycling
(`+α` whenever a rejection occurs with `D ≥ 1`). -/
def TreeMfdrValid {K : ℕ} (α : ℝ) : OnlineTree K → ℝ → ℝ → Prop
  | .stop, W, _ => 0 ≤ W
  | .step π H E R ρ φ next, W, D =>
      IsProbDist π ∧
      0 < ρ ∧ 0 ≤ φ ∧ (∀ a, 0 ≤ E a) ∧
      (∀ a, R a = true → ρ ≤ φ * E a) ∧
      (∑ a : Fin K, π a * (b2r (H a) * E a)) ≤ ρ ∧
      φ ≤ W ∧
      ∀ a : Fin K,
        TreeMfdrValid α (next a)
          (W - φ + if R a = true ∧ 1 ≤ D then α else 0)
          (D + b2r (R a))

end ShiftSafeFDR
