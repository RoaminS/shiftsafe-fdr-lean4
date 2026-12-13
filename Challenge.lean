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

/-! ## Challenge Theorem Statements (10 Declarations) -/

/-- **Theorem 1 (Deterministic Pointwise FDP Envelope for Weighted ShiftSafe Self-Consistent Rules):**
For any `m ≥ 1`, level `α ≥ 0`, positive shift bounds `ρ j > 0`, non-negative weights `w j ≥ 0`,
non-negative e-values `E j ≥ 0`, and any self-consistent rejection vector `R`,
`fdp H R ≤ (α / m) * ∑ j, w j * (b2r (H j) * E j / ρ j)`. -/
theorem pointwise_fdp_bound {m : ℕ} (hm : 0 < m) (α : ℝ) (hα : 0 ≤ α)
    (ρ w E : Fin m → ℝ) (H R : Fin m → Bool)
    (hρ : ∀ j, 0 < ρ j) (hw : ∀ j, 0 ≤ w j) (hE : ∀ j, 0 ≤ E j)
    (hsc : IsShiftSafeSelfConsistent α ρ w E R) :
    fdp H R ≤ (α / (m : ℝ)) * ∑ j : Fin m, w j * (b2r (H j) * E j / ρ j) := by
  sorry

/-- **Theorem 2 (Exact Finite-Sample FDR Control of Multi-Site Heterogeneous ShiftSafe-eBH under Arbitrary Dependence):**
For ANY finite probability space `(Ω, P)`, ANY joint dependence across `m ≥ 1` hypotheses,
ANY site-specific prevalence-shift bounds `expect P (fun ω => b2r (H ω j) * E ω j) ≤ ρ j`,
and ANY weights `∑ j, w j ≤ m`, any rule satisfying `IsShiftSafeSelfConsistent` pointwise
achieves exact finite-sample `FDR = expect P (fun ω => fdp (H ω) (R ω)) ≤ α`. -/
theorem shiftsafe_ebh_fdr_control {Ω : Type*} [Fintype Ω] {m : ℕ}
    (hm : 0 < m) (P : Ω → ℝ) (hP : IsProbDist P)
    (α : ℝ) (hα : 0 ≤ α) (ρ w : Fin m → ℝ)
    (hρ : ∀ j, 0 < ρ j) (hw : ∀ j, 0 ≤ w j) (hw_sum : (∑ j : Fin m, w j) ≤ (m : ℝ))
    (H R : Ω → Fin m → Bool) (E : Ω → Fin m → ℝ)
    (hE : ∀ ω j, 0 ≤ E ω j)
    (hshift : ∀ j : Fin m, expect P (fun ω => b2r (H ω j) * E ω j) ≤ ρ j)
    (hsc : ∀ ω : Ω, IsShiftSafeSelfConsistent α ρ w (E ω) (R ω)) :
    expect P (fun ω => fdp (H ω) (R ω)) ≤ α := by
  sorry

/-- **Theorem 3 (Constructive Existence & Optimality of Maximal ShiftSafe-eBH):**
For every `(m, α, ρ, w, E)` with `α ≥ 0, ρ > 0, w ≥ 0, E ≥ 0`, there exists a maximal
self-consistent rejection vector `R` (`IsShiftSafeEbh α ρ w E R`). -/
theorem ebh_existence_and_optimality {m : ℕ} (α : ℝ) (ρ w E : Fin m → ℝ) :
    ∃ R : Fin m → Bool, IsShiftSafeEbh α ρ w E R := by
  sorry

/-- **Theorem 4 (Exact Non-Asymptotic Sharpness of Prevalence-Shift Inflation & Failure of Naive e-BH):**
For EVERY `m ≥ 1`, level `0 < α < 1`, and upward prevalence shift `1 < ρ` with `α * ρ ≤ 1`,
there exists a concrete finite probability space `(Fin 2, P)` and shifted null e-values with
`expect P (b2r (H · j) * E · j) = ρ` on which naive uncompensated e-BH (`ρ ≡ 1`) attains
exact `FDR = α * ρ > α`, whereas `ShiftSafe-eBH` (compensating by `ρ`) maintains `FDR ≤ α`. -/
theorem prevalence_shift_inflation_sharpness {m : ℕ} (hm : 0 < m)
    (α ρ : ℝ) (hα0 : 0 < α) (hρ1 : 1 < ρ) (hαρ : α * ρ ≤ 1) :
    ∃ (P : Fin 2 → ℝ) (H R_naive R_safe : Fin 2 → Fin m → Bool) (E : Fin 2 → Fin m → ℝ),
      IsProbDist P ∧
      (∀ ω j, 0 ≤ E ω j) ∧
      (∀ j : Fin m, expect P (fun ω => b2r (H ω j) * E ω j) = ρ) ∧
      (∀ ω : Fin 2, IsShiftSafeEbh α (fun _ => 1) (fun _ => 1) (E ω) (R_naive ω)) ∧
      (∀ ω : Fin 2, IsShiftSafeSelfConsistent α (fun _ => ρ) (fun _ => 1) (E ω) (R_safe ω)) ∧
      expect P (fun ω => fdp (H ω) (R_naive ω)) = α * ρ ∧
      α < expect P (fun ω => fdp (H ω) (R_naive ω)) ∧
      expect P (fun ω => fdp (H ω) (R_safe ω)) ≤ α := by
  sorry

/-- **Theorem 5 (Exact Finite-Sample FDR Control under Unknown Prevalence Shift Estimated from Target Data):**
Closing the asymptotic-only gap of conformal selection under prevalence shift: for ANY unknown
true shift `ρ_true > 0` and ANY random upper confidence bound `U_hat : Ω → ℝ` (`U_hat ω > 0`,
possibly arbitrarily dependent on the test e-values!) with miscoverage probability
`expect P (fun ω => if U_hat ω < ρ_true then 1 else 0) ≤ δ` (`0 ≤ δ ≤ α`), running
`ShiftSafe-eBH` at level `α - δ` with plug-in bound `U_hat ω` guarantees exact finite-sample
unconditional `FDR ≤ α`. -/
theorem adaptive_shift_estimator_finite_fdr {Ω : Type*} [Fintype Ω] {m : ℕ}
    (hm : 0 < m) (P : Ω → ℝ) (hP : IsProbDist P)
    (α δ ρ_true : ℝ) (hδ0 : 0 ≤ δ) (hδα : δ ≤ α) (hρ : 0 < ρ_true)
    (U_hat : Ω → ℝ) (hU_pos : ∀ ω, 0 < U_hat ω)
    (hcov : expect P (fun ω => if U_hat ω < ρ_true then 1 else 0) ≤ δ)
    (H R : Ω → Fin m → Bool) (E : Ω → Fin m → ℝ)
    (hE : ∀ ω j, 0 ≤ E ω j)
    (hshift : ∀ j : Fin m, expect P (fun ω => b2r (H ω j) * E ω j) ≤ ρ_true)
    (hsc : ∀ ω : Ω, IsShiftSafeSelfConsistent (α - δ) (fun _ => U_hat ω) (fun _ => 1) (E ω) (R ω)) :
    expect P (fun ω => fdp (H ω) (R ω)) ≤ α := by
  sorry

/-- **Theorem 6 (Strict Dominance of Heterogeneous Multi-Site ShiftSafe-eBH over Uniform Worst-Case Scaling):**
(1) Pointwise dominance: whenever `0 < ρ j ≤ ρ_max` for every site `j`, maximal heterogeneous
`ShiftSafe-eBH` rejects at least as many candidates as uniform worst-case scaling (`ρ_max`) on
every dataset;
(2) Strict separation: whenever `m ≥ 2` and `0 < ρ_lo < ρ_hi`, there exists an explicit dataset
with site shifts in `{ρ_lo, ρ_hi}` where uniform worst-case scaling makes `0` discoveries while
heterogeneous `ShiftSafe-eBH` makes strictly positive discoveries (`rejCount R_het ≥ 1`). -/
theorem heterogeneous_dominates_uniform :
    (∀ {m : ℕ} (α ρ_max : ℝ) (ρ w E : Fin m → ℝ) (R_unif R_het : Fin m → Bool),
      (∀ j, 0 < ρ j ∧ ρ j ≤ ρ_max) →
      IsShiftSafeSelfConsistent α (fun _ => ρ_max) w E R_unif →
      IsShiftSafeEbh α ρ w E R_het →
      rejCount R_unif ≤ rejCount R_het) ∧
    (∀ {m : ℕ} (hm : 2 ≤ m) (α ρ_lo ρ_hi : ℝ),
      0 < α → 0 < ρ_lo → ρ_lo < ρ_hi →
      ∃ (ρ E : Fin m → ℝ) (R_unif R_het : Fin m → Bool),
        (∀ j, ρ j = ρ_lo ∨ ρ j = ρ_hi) ∧
        (∀ j, 0 ≤ E j) ∧
        IsShiftSafeEbh α (fun _ => ρ_hi) (fun _ => 1) E R_unif ∧
        IsShiftSafeEbh α ρ (fun _ => 1) E R_het ∧
        rejCount R_unif = 0 ∧ 1 ≤ rejCount R_het) := by
  sorry

/-- **Theorem 7 (Online ShiftSafe-e-GAI Exact Anytime FDR Control at Arbitrary Stopping Time `τ`):**
For ANY finite horizon `T`, ANY stopping time `τ : Ω → ℕ`, ANY time-varying predictable shift
bounds `ρ ω t > 0`, and ANY adaptive investing policy `φ ω t ≥ 0` maintaining the online budget
`∑_{t < τ(ω)} φ(ω, t) / (prevRej R ω t + 1) ≤ α` deterministically, if the stopped predictable
investments satisfy the martingale shift validity condition, then `expect P (stopFdp H R τ) ≤ α`. -/
theorem online_shiftsafe_egai_fdr {Ω : Type*} [Fintype Ω] {T : ℕ}
    (P : Ω → ℝ) (hP : IsProbDist P) (α : ℝ)
    (H R : Ω → Fin T → Bool) (ρ φ E : Ω → Fin T → ℝ) (τ : Ω → ℕ)
    (hρ : ∀ ω t, 0 < ρ ω t) (hφ : ∀ ω t, 0 ≤ φ ω t) (hE : ∀ ω t, 0 ≤ E ω t)
    (hrule : ∀ ω, OnlineThreshRule (ρ ω) (φ ω) (E ω) (R ω))
    (hbudget : ∀ ω, (∑ t : Fin T, if t.val < τ ω then φ ω t / (prevRej (R ω) t + 1) else 0) ≤ α)
    (hmart : ∀ t : Fin T,
      expect P (fun ω =>
        (if t.val < τ ω then φ ω t / (prevRej (R ω) t + 1) else 0) * (b2r (H ω t) * E ω t / ρ ω t)) ≤
      expect P (fun ω => if t.val < τ ω then φ ω t / (prevRej (R ω) t + 1) else 0)) :
    expect P (fun ω => stopFdp (H ω) (R ω) (τ ω)) ≤ α := by
  sorry

/-- **Theorem 8 (Online ShiftSafe-e-GAI Exact Anytime mFDR Control with Full `+α` Wealth Regeneration):**
Under the wealth-recycling invariant `∑_{t < τ(ω)} φ(ω, t) ≤ α * max 1 (stopRej (R ω) (τ ω))`
(achieved by earning reward `+α` on every rejection after the first), every stopping time `τ`
satisfies exact finite-sample `mFDR`: `expect P (stopFalseDisc) ≤ α * expect P (max 1 stopRej)`. -/
theorem online_shiftsafe_egai_mfdr {Ω : Type*} [Fintype Ω] {T : ℕ}
    (P : Ω → ℝ) (hP : IsProbDist P) (α : ℝ)
    (H R : Ω → Fin T → Bool) (ρ φ E : Ω → Fin T → ℝ) (τ : Ω → ℕ)
    (hρ : ∀ ω t, 0 < ρ ω t) (hφ : ∀ ω t, 0 ≤ φ ω t) (hE : ∀ ω t, 0 ≤ E ω t)
    (hrule : ∀ ω, OnlineThreshRule (ρ ω) (φ ω) (E ω) (R ω))
    (hwealth : ∀ ω, (∑ t : Fin T, if t.val < τ ω then φ ω t else 0) ≤ α * max 1 (stopRej (R ω) (τ ω)))
    (hmart : ∀ t : Fin T,
      expect P (fun ω => (if t.val < τ ω then φ ω t else 0) * (b2r (H ω t) * E ω t / ρ ω t)) ≤
      expect P (fun ω => if t.val < τ ω then φ ω t else 0)) :
    expect P (fun ω => stopFalseDisc (H ω) (R ω) (τ ω)) ≤
      α * expect P (fun ω => max 1 (stopRej (R ω) (τ ω))) := by
  sorry

/-- **Theorem 9 (Zero `α`-Death and Wealth Regeneration Invariant for Adaptive ShiftSafe-e-GAI):**
(1) For `egaiFdrWealth` with `α > 0` and any fractional investments `γ t < 1`, wealth stays
strictly positive at every step `t : ℕ` (`0 < egaiFdrWealth α γ t`), and the cumulative scaled
investments satisfy `∑_{s < N} γ s * egaiFdrWealth α γ s = α - egaiFdrWealth α γ N ≤ α`;
(2) For `egaiMfdrWealth` with `α > 0`, `0 ≤ γ t < 1`, wealth stays strictly positive forever,
every rejection after the first immediately restores `α ≤ egaiMfdrWealth α γ R (t + 1)`, and
cumulative investments satisfy the exact recycling budget
`∑_{s < N} γ s * egaiMfdrWealth α γ R s ≤ α * max 1 (∑_{s < N} b2r (R s))`. -/
theorem online_zero_alpha_death (α : ℝ) (hα : 0 < α) (γ : ℕ → ℝ) (R : ℕ → Bool)
    (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t < 1) :
    (∀ t : ℕ, 0 < egaiFdrWealth α γ t) ∧
    (∀ N : ℕ, (∑ t ∈ Finset.range N, γ t * egaiFdrWealth α γ t) = α - egaiFdrWealth α γ N) ∧
    (∀ t : ℕ, 0 < egaiMfdrWealth α γ R t) ∧
    (∀ t : ℕ, R t = true → (List.range t).any R = true → α ≤ egaiMfdrWealth α γ R (t + 1)) ∧
    (∀ N : ℕ,
      (∑ t ∈ Finset.range N, γ t * egaiMfdrWealth α γ R t) ≤
        α * max 1 (∑ t ∈ Finset.range N, b2r (R t))) := by
  sorry

/-- **Theorem 10 (End-to-End Branching-Tree Filtration Soundness for Adaptive Online ShiftSafe-e-GAI):**
Without assuming any external martingale hypothesis, on ANY finite adaptive stochastic decision
tree `T : OnlineTree K`:
(1) Every `TreeFdrValid T α 0` adaptive strategy achieves exact expected stopped FDP `treeFdp T 0 0 ≤ α`;
(2) Every `TreeMfdrValid α T α 0` adaptive wealth-recycling strategy achieves exact mFDR excess
`treeMfdrExcess α T 0 0 ≤ 0` (i.e., `E[V_τ] ≤ α * E[max(1, D_τ)]`). -/
theorem tree_filtration_tower_validity {K : ℕ} (T : OnlineTree K) (α : ℝ) (hα : 0 ≤ α) :
    (TreeFdrValid T α 0 → treeFdp T 0 0 ≤ α) ∧
    (TreeMfdrValid α T α 0 → treeMfdrExcess α T 0 0 ≤ 0) := by
  sorry

end ShiftSafeFDR
