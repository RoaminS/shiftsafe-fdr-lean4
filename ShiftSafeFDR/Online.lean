module
/- Copyright 2026 Romain Kocupyr.
Released under Apache 2.0 license as described at https://www.apache.org/licenses/LICENSE-2.0
-/
public import ShiftSafeFDR.Batch

@[expose] public section
noncomputable section

namespace ShiftSafeFDR

open scoped BigOperators

/-! ## Section 1: Online Discovery Monotonicity Lemmas -/

private lemma prevRej_nonneg {T : ℕ} (R : Fin T → Bool) (t : Fin T) : 0 ≤ prevRej R t :=
  Finset.sum_nonneg (fun s _ => by split_ifs <;> [exact b2r_nonneg (R s); exact le_rfl])

private lemma prevRej_add_one_le_stopRej {T : ℕ} {R : Fin T → Bool} {τ : ℕ} {t : Fin T}
    (ht : t.val < τ) (hRt : R t = true) :
    prevRej R t + 1 ≤ stopRej R τ := by
  unfold prevRej stopRej
  have hterm : (if t.val < τ then b2r (R t) else 0) = 1 := by simp [ht, b2r, hRt]
  have hle : (∑ s : Fin T, if s.val < t.val then b2r (R s) else 0) +
      (if t.val < τ then b2r (R t) else 0) ≤
      ∑ s : Fin T, if s.val < τ then b2r (R s) else 0 := by
    have hsplit : (∑ s : Fin T, if s.val < t.val then b2r (R s) else 0) =
        ∑ s ∈ Finset.univ.erase t, if s.val < t.val then b2r (R s) else 0 := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ t)]
      simp
    have hrhs : (∑ s : Fin T, if s.val < τ then b2r (R s) else 0) =
        (∑ s ∈ Finset.univ.erase t, if s.val < τ then b2r (R s) else 0) +
          (if t.val < τ then b2r (R t) else 0) :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ t)).symm
    rw [hsplit, hrhs]
    refine add_le_add ?_ le_rfl
    apply Finset.sum_le_sum
    intro s _
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (lt_trans h1 ht) h2
    · exact b2r_nonneg (R s)
    · exact le_rfl
  linarith

/-! ## Section 2: Proof of Theorems 7 & 8 (Online ShiftSafe-e-GAI FDR & mFDR) -/

/-- **Theorem 7 (Online ShiftSafe-e-GAI Exact Anytime FDR Control at Arbitrary Stopping Time `τ`):** -/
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
  -- Pointwise domination: stopFdp ≤ ∑_{t < τ} (φ_t / (prevRej_t + 1)) * (H_t * E_t / ρ_t)
  have hpt : ∀ ω : Ω,
      stopFdp (H ω) (R ω) (τ ω) ≤
        ∑ t : Fin T, (if t.val < τ ω then φ ω t / (prevRej (R ω) t + 1) else 0) *
          (b2r (H ω t) * E ω t / ρ ω t) := by
    intro ω
    unfold stopFdp stopFalseDisc
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro t _
    have hden_pos : 0 < max 1 (stopRej (R ω) (τ ω)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hprev_pos : 0 < prevRej (R ω) t + 1 := by linarith [prevRej_nonneg (R ω) t]
    by_cases ht : t.val < τ ω
    · simp only [ht, ↓reduceIte]
      cases hRt : R ω t with
      | false =>
        have hz : b2r (H ω t && false) = 0 := by cases H ω t <;> simp [b2r]
        rw [hz, zero_div]
        exact mul_nonneg (div_nonneg (hφ ω t) (le_of_lt hprev_pos))
          (div_nonneg (mul_nonneg (b2r_nonneg _) (hE ω t)) (le_of_lt (hρ ω t)))
      | true =>
        cases hHt : H ω t with
        | false => simp [b2r]
        | true =>
          simp only [Bool.true_and, b2r, ↓reduceIte, one_mul]
          have h1 : prevRej (R ω) t + 1 ≤ max 1 (stopRej (R ω) (τ ω)) :=
            (prevRej_add_one_le_stopRej ht hRt).trans (le_max_right _ _)
          have h2 : 1 / max 1 (stopRej (R ω) (τ ω)) ≤ 1 / (prevRej (R ω) t + 1) :=
            div_le_div_of_nonneg_left zero_le_one hprev_pos h1
          have h3 : 1 ≤ φ ω t * E ω t / ρ ω t := (one_le_div (hρ ω t)).mpr (hrule ω t hRt)
          have h4 : 1 / (prevRej (R ω) t + 1) ≤ (1 / (prevRej (R ω) t + 1)) * (φ ω t * E ω t / ρ ω t) := by
            have := mul_le_mul_of_nonneg_left h3 (div_nonneg zero_le_one (le_of_lt hprev_pos))
            linarith
          have heq : (1 / (prevRej (R ω) t + 1)) * (φ ω t * E ω t / ρ ω t) =
              φ ω t / (prevRej (R ω) t + 1) * (E ω t / ρ ω t) := by ring
          linarith
    · simp only [ht, ↓reduceIte, zero_div, zero_mul, le_rfl]
  calc expect P (fun ω => stopFdp (H ω) (R ω) (τ ω))
      ≤ expect P (fun ω => ∑ t : Fin T, (if t.val < τ ω then φ ω t / (prevRej (R ω) t + 1) else 0) *
          (b2r (H ω t) * E ω t / ρ ω t)) := expect_mono hP hpt
    _ = ∑ t : Fin T, expect P (fun ω => (if t.val < τ ω then φ ω t / (prevRej (R ω) t + 1) else 0) *
          (b2r (H ω t) * E ω t / ρ ω t)) := expect_finset_sum P Finset.univ _
    _ ≤ ∑ t : Fin T, expect P (fun ω => if t.val < τ ω then φ ω t / (prevRej (R ω) t + 1) else 0) :=
        Finset.sum_le_sum (fun t _ => hmart t)
    _ = expect P (fun ω => ∑ t : Fin T, if t.val < τ ω then φ ω t / (prevRej (R ω) t + 1) else 0) :=
        (expect_finset_sum P Finset.univ _).symm
    _ ≤ expect P (fun _ => α) := expect_mono hP hbudget
    _ = α := expect_const hP α

/-- **Theorem 8 (Online ShiftSafe-e-GAI Exact Anytime mFDR Control with Full `+α` Wealth Regeneration):** -/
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
  have hpt : ∀ ω : Ω,
      stopFalseDisc (H ω) (R ω) (τ ω) ≤
        ∑ t : Fin T, (if t.val < τ ω then φ ω t else 0) * (b2r (H ω t) * E ω t / ρ ω t) := by
    intro ω
    unfold stopFalseDisc
    apply Finset.sum_le_sum
    intro t _
    by_cases ht : t.val < τ ω
    · simp only [ht, ↓reduceIte]
      cases hRt : R ω t with
      | false =>
        have hz : b2r (H ω t && false) = 0 := by cases H ω t <;> simp [b2r]
        rw [hz]
        exact mul_nonneg (hφ ω t) (div_nonneg (mul_nonneg (b2r_nonneg _) (hE ω t)) (le_of_lt (hρ ω t)))
      | true =>
        cases hHt : H ω t with
        | false => simp [b2r]
        | true =>
          simp only [Bool.true_and, b2r, ↓reduceIte, one_mul]
          have h1 : 1 ≤ φ ω t * E ω t / ρ ω t := (one_le_div (hρ ω t)).mpr (hrule ω t hRt)
          have heq : φ ω t * E ω t / ρ ω t = φ ω t * (E ω t / ρ ω t) := by ring
          linarith
    · simp only [ht, ↓reduceIte, zero_mul, le_rfl]
  calc expect P (fun ω => stopFalseDisc (H ω) (R ω) (τ ω))
      ≤ expect P (fun ω => ∑ t : Fin T, (if t.val < τ ω then φ ω t else 0) * (b2r (H ω t) * E ω t / ρ ω t)) :=
        expect_mono hP hpt
    _ = ∑ t : Fin T, expect P (fun ω => (if t.val < τ ω then φ ω t else 0) * (b2r (H ω t) * E ω t / ρ ω t)) :=
        expect_finset_sum P Finset.univ _
    _ ≤ ∑ t : Fin T, expect P (fun ω => if t.val < τ ω then φ ω t else 0) :=
        Finset.sum_le_sum (fun t _ => hmart t)
    _ = expect P (fun ω => ∑ t : Fin T, if t.val < τ ω then φ ω t else 0) :=
        (expect_finset_sum P Finset.univ _).symm
    _ ≤ expect P (fun ω => α * max 1 (stopRej (R ω) (τ ω))) := expect_mono hP hwealth
    _ = α * expect P (fun ω => max 1 (stopRej (R ω) (τ ω))) := expect_const_mul P α _

/-! ## Section 3: Proof of Theorem 9 (Zero `α`-Death and Wealth Regeneration Invariant) -/

private lemma any_range_iff_sum_ge_one (R : ℕ → Bool) (N : ℕ) :
    ((List.range N).any R = true ↔ 1 ≤ ∑ t ∈ Finset.range N, b2r (R t)) ∧
    ((List.range N).any R = false ↔ ∑ t ∈ Finset.range N, b2r (R t) = 0) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    have hrange : (List.range (N + 1)).any R = ((List.range N).any R || R N) := by
      rw [List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
    rw [hrange, Finset.sum_range_succ]
    have hnn : 0 ≤ ∑ t ∈ Finset.range N, b2r (R t) := Finset.sum_nonneg (fun t _ => b2r_nonneg (R t))
    have hbF : b2r false = 0 := by simp [b2r]
    have hbT : b2r true = 1 := by simp [b2r]
    cases hany : (List.range N).any R <;> cases hRN : R N <;> simp only [Bool.false_or, Bool.true_or, hbF, hbT]
    · have hz := ih.2.mp hany
      constructor
      · constructor
        · intro h; cases h
        · intro h; linarith
      · exact ⟨fun _ => by linarith, fun _ => trivial⟩
    · have hz := ih.2.mp hany
      constructor
      · exact ⟨fun _ => by linarith, fun _ => trivial⟩
      · constructor
        · intro h; cases h
        · intro h; linarith
    · have hge := ih.1.mp hany
      constructor
      · exact ⟨fun _ => by linarith, fun _ => trivial⟩
      · constructor
        · intro h; cases h
        · intro h; linarith
    · have hge := ih.1.mp hany
      constructor
      · exact ⟨fun _ => by linarith, fun _ => trivial⟩
      · constructor
        · intro h; cases h
        · intro h; linarith

/-- **Theorem 9 (Zero `α`-Death and Wealth Regeneration Invariant for Adaptive ShiftSafe-e-GAI):** -/
theorem online_zero_alpha_death (α : ℝ) (hα : 0 < α) (γ : ℕ → ℝ) (R : ℕ → Bool)
    (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t < 1) :
    (∀ t : ℕ, 0 < egaiFdrWealth α γ t) ∧
    (∀ N : ℕ, (∑ t ∈ Finset.range N, γ t * egaiFdrWealth α γ t) = α - egaiFdrWealth α γ N) ∧
    (∀ t : ℕ, 0 < egaiMfdrWealth α γ R t) ∧
    (∀ t : ℕ, R t = true → (List.range t).any R = true → α ≤ egaiMfdrWealth α γ R (t + 1)) ∧
    (∀ N : ℕ,
      (∑ t ∈ Finset.range N, γ t * egaiMfdrWealth α γ R t) ≤
        α * max 1 (∑ t ∈ Finset.range N, b2r (R t))) := by
  have _ := hγ0
  have hW_fdr_pos : ∀ t : ℕ, 0 < egaiFdrWealth α γ t := by
    intro t; induction t with
    | zero => exact hα
    | succ t ih =>
      unfold egaiFdrWealth
      exact mul_pos ih (by linarith [hγ1 t])
  have hW_fdr_sum : ∀ N : ℕ, (∑ t ∈ Finset.range N, γ t * egaiFdrWealth α γ t) = α - egaiFdrWealth α γ N := by
    intro N; induction N with
    | zero => simp [egaiFdrWealth]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hstep : egaiFdrWealth α γ (N + 1) = egaiFdrWealth α γ N * (1 - γ N) := rfl
      rw [hstep]; ring
  have hW_mfdr_pos : ∀ t : ℕ, 0 < egaiMfdrWealth α γ R t := by
    intro t; induction t with
    | zero => exact hα
    | succ t ih =>
      unfold egaiMfdrWealth
      dsimp only
      have h1 : 0 < egaiMfdrWealth α γ R t * (1 - γ t) := mul_pos ih (by linarith [hγ1 t])
      split_ifs <;> linarith
  have hW_mfdr_regen : ∀ t : ℕ, R t = true → (List.range t).any R = true → α ≤ egaiMfdrWealth α γ R (t + 1) := by
    intro t hRt hany
    unfold egaiMfdrWealth
    dsimp only
    rw [hRt, hany]
    simp only [Bool.true_and, ↓reduceIte]
    have h1 : 0 < egaiMfdrWealth α γ R t * (1 - γ t) := mul_pos (hW_mfdr_pos t) (by linarith [hγ1 t])
    linarith
  have hW_mfdr_exact : ∀ N : ℕ,
      (∑ t ∈ Finset.range N, γ t * egaiMfdrWealth α γ R t) + egaiMfdrWealth α γ R N =
        α * max 1 (∑ t ∈ Finset.range N, b2r (R t)) := by
    intro N; induction N with
    | zero => simp [egaiMfdrWealth]
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hstep : egaiMfdrWealth α γ R (N + 1) =
          egaiMfdrWealth α γ R N * (1 - γ N) + if R N && (List.range N).any R then α else 0 := rfl
      rw [hstep]
      have hiff := any_range_iff_sum_ge_one R N
      have hbF : b2r false = 0 := by simp [b2r]
      have hbT : b2r true = 1 := by simp [b2r]
      cases hany : (List.range N).any R <;> cases hRN : R N <;> simp only [Bool.and_false, Bool.false_and, Bool.true_and, hbF, hbT, Bool.false_eq_true, ↓reduceIte]
      · have hz := hiff.2.mp hany
        rw [hz, max_eq_left zero_le_one, mul_one] at ih
        rw [hz]; simp only [add_zero]; rw [max_eq_left zero_le_one, mul_one]; linarith
      · have hz := hiff.2.mp hany
        rw [hz, max_eq_left zero_le_one, mul_one] at ih
        rw [hz]; simp only [zero_add, add_zero]; rw [max_self, mul_one]; linarith
      · have hge := hiff.1.mp hany
        rw [max_eq_right hge] at ih
        simp only [add_zero]; rw [max_eq_right hge]; linarith
      · have hge := hiff.1.mp hany
        rw [max_eq_right hge] at ih
        rw [max_eq_right (by linarith : 1 ≤ (∑ t ∈ Finset.range N, b2r (R t)) + 1)]
        linarith
  have hW_mfdr_budget : ∀ N : ℕ,
      (∑ t ∈ Finset.range N, γ t * egaiMfdrWealth α γ R t) ≤
        α * max 1 (∑ t ∈ Finset.range N, b2r (R t)) := by
    intro N
    have h1 := hW_mfdr_exact N
    have hpos := hW_mfdr_pos N
    linarith
  exact ⟨hW_fdr_pos, hW_fdr_sum, hW_mfdr_pos, hW_mfdr_regen, hW_mfdr_budget⟩

/-! ## Section 4: Proof of Theorem 10 (End-to-End Branching-Tree Filtration Soundness) -/

private lemma tree_fdr_ind {K : ℕ} (T : OnlineTree K) :
    ∀ (W V D : ℝ), 0 ≤ V → 0 ≤ D → TreeFdrValid T W D →
      treeFdp T V D ≤ V / max 1 D + W := by
  induction T with
  | stop =>
    intro W V D _ _ hW
    unfold treeFdp; unfold TreeFdrValid at hW
    linarith
  | step π H E R ρ φ next ih =>
    intro W V D hV hD hval
    rcases hval with ⟨hπ, hρ, hφ, hE, hrule, hshift, _hbud, hnext⟩
    unfold treeFdp
    have hD1_pos : 0 < D + 1 := by linarith
    have hmaxD_pos : 0 < max 1 D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hbranch : ∀ a : Fin K,
        treeFdp (next a) (V + b2r (H a && R a)) (D + b2r (R a)) ≤
          V / max 1 D + W + (φ / (D + 1)) * (b2r (H a) * E a / ρ - 1) := by
      intro a
      have hVa : 0 ≤ V + b2r (H a && R a) := add_nonneg hV (b2r_nonneg _)
      have hDa : 0 ≤ D + b2r (R a) := add_nonneg hD (b2r_nonneg _)
      have hih := ih a (W - φ / (D + 1)) (V + b2r (H a && R a)) (D + b2r (R a)) hVa hDa (hnext a)
      have hV_le : V / max 1 (D + b2r (R a)) ≤ V / max 1 D := by
        apply div_le_div_of_nonneg_left hV hmaxD_pos
        exact max_le_max_left 1 (by linarith [b2r_nonneg (R a)])
      have hnew_le : b2r (H a && R a) / max 1 (D + b2r (R a)) ≤ (φ / (D + 1)) * (b2r (H a) * E a / ρ) := by
        cases hRa : R a with
        | false =>
          have hz : b2r (H a && false) = 0 := by cases H a <;> simp [b2r]
          rw [hz, zero_div]
          exact mul_nonneg (div_nonneg hφ (le_of_lt hD1_pos))
            (div_nonneg (mul_nonneg (b2r_nonneg _) (hE a)) (le_of_lt hρ))
        | true =>
          cases hHa : H a with
          | false => simp [b2r]
          | true =>
            simp only [Bool.true_and, b2r, ↓reduceIte, one_mul]
            rw [max_eq_right (by linarith : (1 : ℝ) ≤ D + 1)]
            have h1 : 1 ≤ φ * E a / ρ := (one_le_div hρ).mpr (hrule a hRa)
            have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg zero_le_one (le_of_lt hD1_pos))
            have heq : 1 / (D + 1) * (φ * E a / ρ) = φ / (D + 1) * (E a / ρ) := by ring
            linarith
      rw [add_div] at hih
      linarith
    have hsum : ∑ a : Fin K, π a * treeFdp (next a) (V + b2r (H a && R a)) (D + b2r (R a)) ≤
        ∑ a : Fin K, π a * (V / max 1 D + W + (φ / (D + 1)) * (b2r (H a) * E a / ρ - 1)) :=
      Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hbranch a) (hπ.1 a))
    have hrew : ∑ a : Fin K, π a * (V / max 1 D + W + (φ / (D + 1)) * (b2r (H a) * E a / ρ - 1)) =
        V / max 1 D + W + (φ / (D + 1)) * ((∑ a : Fin K, π a * (b2r (H a) * E a)) / ρ - 1) := by
      have h1 : ∀ a : Fin K,
          π a * (V / max 1 D + W + (φ / (D + 1)) * (b2r (H a) * E a / ρ - 1)) =
          π a * (V / max 1 D + W - φ / (D + 1)) + (φ / ((D + 1) * ρ)) * (π a * (b2r (H a) * E a)) := by
        intro a; field_simp [ne_of_gt hD1_pos, ne_of_gt hρ]; ring
      simp_rw [h1]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hπ.2, one_mul]
      field_simp [ne_of_gt hD1_pos, ne_of_gt hρ]
      ring
    have hshift_div : (∑ a : Fin K, π a * (b2r (H a) * E a)) / ρ ≤ 1 := (div_le_one hρ).mpr hshift
    have hnonpos : (φ / (D + 1)) * ((∑ a : Fin K, π a * (b2r (H a) * E a)) / ρ - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg hφ (le_of_lt hD1_pos)) (by linarith)
    linarith

private lemma tree_mfdr_ind {K : ℕ} (α : ℝ) (T : OnlineTree K) :
    ∀ (W V : ℝ) (n : ℕ), TreeMfdrValid α T W (n : ℝ) →
      treeMfdrExcess α T V (n : ℝ) ≤ V - α * max 1 (n : ℝ) + W := by
  induction T with
  | stop =>
    intro W V n hW
    unfold treeMfdrExcess; unfold TreeMfdrValid at hW
    linarith
  | step π H E R ρ φ next ih =>
    intro W V n hval
    rcases hval with ⟨hπ, hρ, hφ, hE, hrule, hshift, _hbud, hnext⟩
    unfold treeMfdrExcess
    have hbranch : ∀ a : Fin K,
        treeMfdrExcess α (next a) (V + b2r (H a && R a)) ((n : ℝ) + b2r (R a)) ≤
          V - α * max 1 (n : ℝ) + W + φ * (b2r (H a) * E a / ρ - 1) := by
      intro a
      let n' : ℕ := n + if R a then 1 else 0
      have hn'_eq : (n' : ℝ) = (n : ℝ) + b2r (R a) := by
        dsimp only [n']; cases R a <;> simp [b2r]
      have hnext_a := hnext a
      rw [← hn'_eq] at hnext_a
      have hih := ih a (W - φ + if R a = true ∧ 1 ≤ (n : ℝ) then α else 0) (V + b2r (H a && R a)) n' hnext_a
      rw [hn'_eq] at hih
      -- Exact cancellation: -α * max 1 (n + b2r (R a)) + (if R a = true ∧ 1 ≤ n then α else 0) = -α * max 1 n
      have hcancel : -α * max 1 ((n : ℝ) + b2r (R a)) + (if R a = true ∧ 1 ≤ (n : ℝ) then α else 0) =
          -α * max 1 (n : ℝ) := by
        cases hRa : R a with
        | false =>
          simp [b2r]
        | true =>
          cases n with
          | zero =>
            simp only [Nat.cast_zero, b2r, ↓reduceIte, zero_add, max_self, true_and]
            have hnot : ¬ (1 : ℝ) ≤ 0 := not_le.mpr zero_lt_one
            simp [hnot]
          | succ k =>
            have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
            simp only [b2r, ↓reduceIte, true_and, hk1]
            rw [max_eq_right hk1, max_eq_right (by linarith : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1)]
            ring
      have hnew_le : b2r (H a && R a) ≤ φ * (b2r (H a) * E a / ρ) := by
        cases hRa : R a with
        | false =>
          have hz : b2r (H a && false) = 0 := by cases H a <;> simp [b2r]
          rw [hz]
          exact mul_nonneg hφ (div_nonneg (mul_nonneg (b2r_nonneg _) (hE a)) (le_of_lt hρ))
        | true =>
          cases hHa : H a with
          | false => simp [b2r]
          | true =>
            simp only [Bool.true_and, b2r, ↓reduceIte, one_mul]
            have h1 : 1 ≤ φ * E a / ρ := (one_le_div hρ).mpr (hrule a hRa)
            have heq : φ * E a / ρ = φ * (E a / ρ) := by ring
            linarith
      linarith
    have hsum : ∑ a : Fin K, π a * treeMfdrExcess α (next a) (V + b2r (H a && R a)) ((n : ℝ) + b2r (R a)) ≤
        ∑ a : Fin K, π a * (V - α * max 1 (n : ℝ) + W + φ * (b2r (H a) * E a / ρ - 1)) :=
      Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hbranch a) (hπ.1 a))
    have hrew : ∑ a : Fin K, π a * (V - α * max 1 (n : ℝ) + W + φ * (b2r (H a) * E a / ρ - 1)) =
        V - α * max 1 (n : ℝ) + W + φ * ((∑ a : Fin K, π a * (b2r (H a) * E a)) / ρ - 1) := by
      have h1 : ∀ a : Fin K,
          π a * (V - α * max 1 (n : ℝ) + W + φ * (b2r (H a) * E a / ρ - 1)) =
          π a * (V - α * max 1 (n : ℝ) + W - φ) + (φ / ρ) * (π a * (b2r (H a) * E a)) := by
        intro a; ring
      simp_rw [h1]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hπ.2, one_mul]
      field_simp [ne_of_gt hρ]
      ring
    have hshift_div : (∑ a : Fin K, π a * (b2r (H a) * E a)) / ρ ≤ 1 := (div_le_one hρ).mpr hshift
    have hnonpos : φ * ((∑ a : Fin K, π a * (b2r (H a) * E a)) / ρ - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hφ (by linarith)
    linarith

/-- **Theorem 10 (End-to-End Branching-Tree Filtration Soundness for Adaptive Online ShiftSafe-e-GAI):** -/
theorem tree_filtration_tower_validity {K : ℕ} (T : OnlineTree K) (α : ℝ) (hα : 0 ≤ α) :
    (TreeFdrValid T α 0 → treeFdp T 0 0 ≤ α) ∧
    (TreeMfdrValid α T α 0 → treeMfdrExcess α T 0 0 ≤ 0) := by
  have _ := hα
  refine ⟨?_, ?_⟩
  · intro hv
    have h1 := tree_fdr_ind T α 0 0 le_rfl le_rfl hv
    rw [zero_div, zero_add] at h1
    exact h1
  · intro hv
    have h1 := tree_mfdr_ind α T α 0 0 (by simpa using hv)
    simp only [Nat.cast_zero, zero_sub] at h1
    rw [max_eq_left zero_le_one, mul_one] at h1
    linarith

end ShiftSafeFDR
