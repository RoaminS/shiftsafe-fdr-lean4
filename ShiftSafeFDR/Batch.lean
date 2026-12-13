module
/- Copyright 2026 Romain Kocupyr.
Released under Apache 2.0 license as described at https://www.apache.org/licenses/LICENSE-2.0
-/
public import ShiftSafeFDR.Defs

@[expose] public section
noncomputable section

namespace ShiftSafeFDR

open scoped BigOperators

/-! ## Section 1: Helper Lemmas for Indicators, Sums, and Expectations -/

lemma b2r_nonneg (b : Bool) : 0 ≤ b2r b := by
  cases b <;> simp [b2r]

lemma b2r_le_one (b : Bool) : b2r b ≤ 1 := by
  cases b <;> simp [b2r]

lemma b2r_and_le_right (a b : Bool) : b2r (a && b) ≤ b2r b := by
  cases a <;> cases b <;> simp [b2r]

lemma rejCount_nonneg {m : ℕ} (R : Fin m → Bool) : 0 ≤ rejCount R :=
  Finset.sum_nonneg (fun j _ => b2r_nonneg (R j))

lemma falseDisc_nonneg {m : ℕ} (H R : Fin m → Bool) : 0 ≤ falseDisc H R :=
  Finset.sum_nonneg (fun j _ => b2r_nonneg (H j && R j))

lemma falseDisc_le_rejCount {m : ℕ} (H R : Fin m → Bool) : falseDisc H R ≤ rejCount R :=
  Finset.sum_le_sum (fun j _ => b2r_and_le_right (H j) (R j))

lemma fdp_nonneg {m : ℕ} (H R : Fin m → Bool) : 0 ≤ fdp H R :=
  div_nonneg (falseDisc_nonneg H R) (le_trans zero_le_one (le_max_left 1 (rejCount R)))

lemma fdp_le_one {m : ℕ} (H R : Fin m → Bool) : fdp H R ≤ 1 := by
  unfold fdp
  have hden : 0 < max 1 (rejCount R) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  exact (div_le_one hden).mpr ((falseDisc_le_rejCount H R).trans (le_max_right _ _))

lemma rejCount_ge_one_of_mem {m : ℕ} {R : Fin m → Bool} {j : Fin m} (hj : R j = true) :
    1 ≤ rejCount R := by
  unfold rejCount
  have h1 : b2r (R j) = 1 := by simp [b2r, hj]
  rw [← h1]
  exact Finset.single_le_sum (fun i _ => b2r_nonneg (R i)) (Finset.mem_univ j)

lemma expect_mono {Ω : Type*} [Fintype Ω] {P f g : Ω → ℝ}
    (hP : IsProbDist P) (hfg : ∀ ω, f ω ≤ g ω) :
    expect P f ≤ expect P g :=
  Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hfg ω) (hP.1 ω))

lemma expect_const {Ω : Type*} [Fintype Ω] {P : Ω → ℝ} (hP : IsProbDist P) (c : ℝ) :
    expect P (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, hP.2, one_mul]

lemma expect_add {Ω : Type*} [Fintype Ω] (P f g : Ω → ℝ) :
    expect P (fun ω => f ω + g ω) = expect P f + expect P g := by
  unfold expect
  simp_rw [mul_add]
  exact Finset.sum_add_distrib

lemma expect_const_mul {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (c : ℝ) (f : Ω → ℝ) :
    expect P (fun ω => c * f ω) = c * expect P f := by
  unfold expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun ω _ => by ring)

lemma expect_finset_sum {Ω ι : Type*} [Fintype Ω] (P : Ω → ℝ) (s : Finset ι) (f : ι → Ω → ℝ) :
    expect P (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, expect P (f i) := by
  unfold expect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-! ## Section 2: Proof of Theorems 1 & 2 (Pointwise FDP & Multi-Site ShiftSafe-eBH FDR) -/

/-- **Theorem 1 (Deterministic Pointwise FDP Envelope for Weighted ShiftSafe Self-Consistent Rules):** -/
theorem pointwise_fdp_bound {m : ℕ} (hm : 0 < m) (α : ℝ) (hα : 0 ≤ α)
    (ρ w E : Fin m → ℝ) (H R : Fin m → Bool)
    (hρ : ∀ j, 0 < ρ j) (hw : ∀ j, 0 ≤ w j) (hE : ∀ j, 0 ≤ E j)
    (hsc : IsShiftSafeSelfConsistent α ρ w E R) :
    fdp H R ≤ (α / (m : ℝ)) * ∑ j : Fin m, w j * (b2r (H j) * E j / ρ j) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  by_cases hR0 : rejCount R = 0
  · have hfd0 : falseDisc H R = 0 :=
      le_antisymm ((falseDisc_le_rejCount H R).trans (le_of_eq hR0)) (falseDisc_nonneg H R)
    have hfdp0 : fdp H R = 0 := by unfold fdp; simp [hfd0]
    rw [hfdp0]
    apply mul_nonneg (div_nonneg hα (le_of_lt hm_pos))
    exact Finset.sum_nonneg (fun j _ =>
      mul_nonneg (hw j) (div_nonneg (mul_nonneg (b2r_nonneg (H j)) (hE j)) (le_of_lt (hρ j))))
  · have hR_pos : 0 < rejCount R := lt_of_le_of_ne (rejCount_nonneg R) (Ne.symm hR0)
    have hR_ge1 : 1 ≤ rejCount R := by
      by_contra hlt
      push Not at hlt
      have hall : ∀ j : Fin m, R j = false := by
        intro j
        cases hRj : R j with
        | false => rfl
        | true => exact absurd (rejCount_ge_one_of_mem hRj) (not_le.mpr hlt)
      have hzero : rejCount R = 0 := by
        unfold rejCount
        exact Finset.sum_eq_zero (fun j _ => by simp [b2r, hall j])
      exact hR0 hzero
    have hmax_eq : max 1 (rejCount R) = rejCount R := max_eq_right hR_ge1
    unfold fdp
    rw [hmax_eq]
    have hterm : ∀ j : Fin m,
        b2r (H j && R j) ≤ (α / (m : ℝ)) * rejCount R * (w j * (b2r (H j) * E j / ρ j)) := by
      intro j
      cases hRj : R j with
      | false =>
        have hlhs : b2r (H j && false) = 0 := by cases H j <;> simp [b2r]
        rw [hlhs]
        exact mul_nonneg (mul_nonneg (div_nonneg hα (le_of_lt hm_pos)) (le_of_lt hR_pos))
          (mul_nonneg (hw j) (div_nonneg (mul_nonneg (b2r_nonneg (H j)) (hE j)) (le_of_lt (hρ j))))
      | true =>
        cases hHj : H j with
        | false => simp [b2r]
        | true =>
          simp only [Bool.true_and, b2r, ↓reduceIte, one_mul]
          have h1 : (m : ℝ) * ρ j ≤ α * w j * rejCount R * E j := hsc j hRj
          have hden : 0 < (m : ℝ) * ρ j := mul_pos hm_pos (hρ j)
          have h2 : 1 ≤ (α * w j * rejCount R * E j) / ((m : ℝ) * ρ j) := (one_le_div hden).mpr h1
          have heq : (α * w j * rejCount R * E j) / ((m : ℝ) * ρ j) =
              α / (m : ℝ) * rejCount R * (w j * (E j / ρ j)) := by
            field_simp [ne_of_gt hm_pos, ne_of_gt (hρ j)]
          linarith
    have hsum : falseDisc H R ≤
        ((α / (m : ℝ)) * ∑ j : Fin m, w j * (b2r (H j) * E j / ρ j)) * rejCount R := by
      unfold falseDisc
      calc ∑ j : Fin m, b2r (H j && R j)
          ≤ ∑ j : Fin m, ((α / (m : ℝ)) * rejCount R) * (w j * (b2r (H j) * E j / ρ j)) :=
            Finset.sum_le_sum (fun j _ => hterm j)
        _ = ((α / (m : ℝ)) * rejCount R) * ∑ j : Fin m, w j * (b2r (H j) * E j / ρ j) := by
            rw [← Finset.mul_sum]
        _ = ((α / (m : ℝ)) * ∑ j : Fin m, w j * (b2r (H j) * E j / ρ j)) * rejCount R := by ring
    exact (div_le_iff₀ hR_pos).mpr hsum

/-- **Theorem 2 (Exact Finite-Sample FDR Control of Multi-Site Heterogeneous ShiftSafe-eBH under Arbitrary Dependence):** -/
theorem shiftsafe_ebh_fdr_control {Ω : Type*} [Fintype Ω] {m : ℕ}
    (hm : 0 < m) (P : Ω → ℝ) (hP : IsProbDist P)
    (α : ℝ) (hα : 0 ≤ α) (ρ w : Fin m → ℝ)
    (hρ : ∀ j, 0 < ρ j) (hw : ∀ j, 0 ≤ w j) (hw_sum : (∑ j : Fin m, w j) ≤ (m : ℝ))
    (H R : Ω → Fin m → Bool) (E : Ω → Fin m → ℝ)
    (hE : ∀ ω j, 0 ≤ E ω j)
    (hshift : ∀ j : Fin m, expect P (fun ω => b2r (H ω j) * E ω j) ≤ ρ j)
    (hsc : ∀ ω : Ω, IsShiftSafeSelfConsistent α ρ w (E ω) (R ω)) :
    expect P (fun ω => fdp (H ω) (R ω)) ≤ α := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1 : expect P (fun ω => fdp (H ω) (R ω)) ≤
      expect P (fun ω => (α / (m : ℝ)) * ∑ j : Fin m, w j * (b2r (H ω j) * E ω j / ρ j)) :=
    expect_mono hP (fun ω => pointwise_fdp_bound hm α hα ρ w (E ω) (H ω) (R ω) hρ hw (hE ω) (hsc ω))
  rw [expect_const_mul, expect_finset_sum] at h1
  have hterm : ∀ j : Fin m, expect P (fun ω => w j * (b2r (H ω j) * E ω j / ρ j)) ≤ w j := by
    intro j
    have heq : (fun ω => w j * (b2r (H ω j) * E ω j / ρ j)) =
        fun ω => (w j / ρ j) * (b2r (H ω j) * E ω j) := by
      ext ω; ring
    rw [heq, expect_const_mul]
    have hmul := mul_le_mul_of_nonneg_left (hshift j) (div_nonneg (hw j) (le_of_lt (hρ j)))
    have hcancel : w j / ρ j * ρ j = w j := div_mul_cancel₀ _ (ne_of_gt (hρ j))
    linarith
  have hsum_le : (∑ j : Fin m, expect P (fun ω => w j * (b2r (H ω j) * E ω j / ρ j))) ≤ (m : ℝ) :=
    (Finset.sum_le_sum (fun j _ => hterm j)).trans hw_sum
  have hfinal : (α / (m : ℝ)) * (∑ j : Fin m, expect P (fun ω => w j * (b2r (H ω j) * E ω j / ρ j))) ≤ α := by
    have hmul := mul_le_mul_of_nonneg_left hsum_le (div_nonneg hα (le_of_lt hm_pos))
    have hcancel : α / (m : ℝ) * (m : ℝ) = α := div_mul_cancel₀ _ (ne_of_gt hm_pos)
    linarith
  exact h1.trans hfinal

/-! ## Section 3: Proof of Theorem 3 (Constructive Existence & Optimality of Maximal ShiftSafe-eBH) -/

/-- **Theorem 3 (Constructive Existence & Optimality of Maximal ShiftSafe-eBH):** -/
theorem ebh_existence_and_optimality {m : ℕ} (α : ℝ) (ρ w E : Fin m → ℝ) :
    ∃ R : Fin m → Bool, IsShiftSafeEbh α ρ w E R := by
  classical
  let S : Finset (Fin m → Bool) := Finset.univ.filter (fun R => IsShiftSafeSelfConsistent α ρ w E R)
  have hfalse_sc : IsShiftSafeSelfConsistent α ρ w E (fun _ => false) := by
    intro j hj; cases hj
  have hne : S.Nonempty := ⟨fun _ => false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfalse_sc⟩⟩
  obtain ⟨R, hRmem, hRmax⟩ := Finset.exists_max_image S rejCount hne
  refine ⟨R, (Finset.mem_filter.mp hRmem).2, ?_⟩
  intro R' hR'
  exact hRmax R' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR'⟩)

/-! ## Section 4: Proof of Theorem 4 (Exact Non-Asymptotic Prevalence-Shift Inflation Sharpness) -/

/-- **Theorem 4 (Exact Non-Asymptotic Sharpness of Prevalence-Shift Inflation & Failure of Naive e-BH):** -/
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
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hρ0 : 0 < ρ := lt_trans zero_lt_one hρ1
  -- 2-point distribution: ω = 0 with probability p = α * ρ (all null, E = 1 / α), ω = 1 with probability 1 - p (E = 0)
  let P : Fin 2 → ℝ := fun ω => if ω = 0 then α * ρ else 1 - α * ρ
  let H : Fin 2 → Fin m → Bool := fun _ _ => true
  let E : Fin 2 → Fin m → ℝ := fun ω _ => if ω = 0 then 1 / α else 0
  let R_naive : Fin 2 → Fin m → Bool := fun ω _ => if ω = 0 then true else false
  let R_safe : Fin 2 → Fin m → Bool := fun _ _ => false
  have hP : IsProbDist P := by
    refine ⟨?_, ?_⟩
    · intro ω
      by_cases hω : ω = 0
      · dsimp only [P]; simp only [hω, ↓reduceIte]; exact mul_nonneg (le_of_lt hα0) (le_of_lt hρ0)
      · dsimp only [P]; simp only [hω, ↓reduceIte]; linarith
    · rw [Fin.sum_univ_two]; dsimp only [P]; simp only [↓reduceIte, Fin.reduceEq]; ring
  have hE_nn : ∀ ω j, 0 ≤ E ω j := by
    intro ω j
    by_cases hω : ω = 0
    · dsimp only [E]; simp only [hω, ↓reduceIte]; exact div_nonneg zero_le_one (le_of_lt hα0)
    · dsimp only [E]; simp only [hω, ↓reduceIte, le_rfl]
  have hshift : ∀ j : Fin m, expect P (fun ω => b2r (H ω j) * E ω j) = ρ := by
    intro j
    unfold expect
    rw [Fin.sum_univ_two]
    dsimp only [P, H, E]
    simp only [b2r, ↓reduceIte, Fin.reduceEq, one_mul, mul_zero, add_zero]
    field_simp [ne_of_gt hα0]
  have hrej_true : rejCount (fun _ : Fin m => true) = (m : ℝ) := by
    unfold rejCount; simp [b2r]
  have hrej_le_m : ∀ R : Fin m → Bool, rejCount R ≤ (m : ℝ) := by
    intro R; unfold rejCount
    calc ∑ j : Fin m, b2r (R j) ≤ ∑ _j : Fin m, (1 : ℝ) := Finset.sum_le_sum (fun j _ => b2r_le_one (R j))
      _ = (m : ℝ) := by simp
  have hnaive_ebh : ∀ ω : Fin 2, IsShiftSafeEbh α (fun _ => 1) (fun _ => 1) (E ω) (R_naive ω) := by
    intro ω
    by_cases hω : ω = 0
    · subst hω
      refine ⟨?_, ?_⟩
      · intro j _
        dsimp only [R_naive, E]
        simp only [↓reduceIte, mul_one, hrej_true]
        have heq : α * (m : ℝ) * (1 / α) = (m : ℝ) := by field_simp [ne_of_gt hα0]
        linarith
      · intro R' _
        dsimp only [R_naive]; simp only [↓reduceIte, hrej_true]
        exact hrej_le_m R'
    · refine ⟨?_, ?_⟩
      · intro j hj; dsimp only [R_naive] at hj; simp only [hω, ↓reduceIte] at hj; cases hj
      · intro R' hR'
        have hall : ∀ j : Fin m, R' j = false := by
          intro j
          cases hRj : R' j with
          | false => rfl
          | true =>
            have h1 := hR' j hRj
            dsimp only [E] at h1
            simp only [hω, ↓reduceIte, mul_one, mul_zero] at h1
            linarith
        have hz : rejCount R' = 0 := by
          unfold rejCount; exact Finset.sum_eq_zero (fun j _ => by simp [b2r, hall j])
        have hz0 : rejCount (R_naive ω) = 0 := by
          unfold rejCount; dsimp only [R_naive]; simp [b2r, hω]
        linarith
  have hsafe_sc : ∀ ω : Fin 2, IsShiftSafeSelfConsistent α (fun _ => ρ) (fun _ => 1) (E ω) (R_safe ω) := by
    intro ω j hj; dsimp only [R_safe] at hj; cases hj
  have hfdp_naive : expect P (fun ω => fdp (H ω) (R_naive ω)) = α * ρ := by
    unfold expect
    rw [Fin.sum_univ_two]
    dsimp only
    have h0 : fdp (H 0) (R_naive 0) = 1 := by
      unfold fdp falseDisc rejCount
      dsimp only [H, R_naive]
      simp only [↓reduceIte, Bool.true_and, b2r, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [max_eq_right hm1, div_self (ne_of_gt hm_pos)]
    have h1 : fdp (H 1) (R_naive 1) = 0 := by
      unfold fdp falseDisc
      dsimp only [H, R_naive]
      simp [b2r]
    rw [h0, h1]
    dsimp only [P]
    simp only [↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero]
  have hsafe_fdr : expect P (fun ω => fdp (H ω) (R_safe ω)) ≤ α := by
    apply shiftsafe_ebh_fdr_control hm P hP α (le_of_lt hα0) (fun _ => ρ) (fun _ => 1)
      (fun _ => hρ0) (fun _ => zero_le_one) (by simp) H R_safe E hE_nn (fun j => le_of_eq (hshift j)) hsafe_sc
  have hstrict : α < α * ρ := by
    have := mul_lt_mul_of_pos_left hρ1 hα0; linarith
  exact ⟨P, H, R_naive, R_safe, E, hP, hE_nn, hshift, hnaive_ebh, hsafe_sc, hfdp_naive, by linarith, hsafe_fdr⟩

/-! ## Section 5: Proof of Theorem 5 (Finite-Sample Adaptive Unknown-Prevalence Shift Estimator) -/

/-- **Theorem 5 (Exact Finite-Sample FDR Control under Unknown Prevalence Shift Estimated from Target Data):** -/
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
  have _ := hδ0; have _ := hU_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hαδ : 0 ≤ α - δ := by linarith
  have hpt : ∀ ω : Ω,
      fdp (H ω) (R ω) ≤
        (if U_hat ω < ρ_true then (1 : ℝ) else 0) +
        ((α - δ) / (m : ℝ)) * ∑ j : Fin m, (1 : ℝ) * (b2r (H ω j) * E ω j / ρ_true) := by
    intro ω
    have hsum_nn : 0 ≤ ((α - δ) / (m : ℝ)) * ∑ j : Fin m, (1 : ℝ) * (b2r (H ω j) * E ω j / ρ_true) :=
      mul_nonneg (div_nonneg hαδ (le_of_lt hm_pos))
        (Finset.sum_nonneg (fun j _ => mul_nonneg zero_le_one (div_nonneg (mul_nonneg (b2r_nonneg _) (hE ω j)) (le_of_lt hρ))))
    by_cases hbad : U_hat ω < ρ_true
    · simp only [hbad, ↓reduceIte]
      have h1 := fdp_le_one (H ω) (R ω)
      linarith
    · push Not at hbad
      simp only [not_lt.mpr hbad, ↓reduceIte, zero_add]
      have hsc_true : IsShiftSafeSelfConsistent (α - δ) (fun _ => ρ_true) (fun _ => 1) (E ω) (R ω) := by
        intro j hj
        have h1 := hsc ω j hj
        have hmul := mul_le_mul_of_nonneg_left hbad (le_of_lt hm_pos)
        linarith
      exact pointwise_fdp_bound hm (α - δ) hαδ (fun _ => ρ_true) (fun _ => 1) (E ω) (H ω) (R ω)
        (fun _ => hρ) (fun _ => zero_le_one) (hE ω) hsc_true
  have h1 := expect_mono hP hpt
  rw [expect_add, expect_const_mul, expect_finset_sum] at h1
  have hterm : ∀ j : Fin m, expect P (fun ω => (1 : ℝ) * (b2r (H ω j) * E ω j / ρ_true)) ≤ 1 := by
    intro j
    have heq : (fun ω => (1 : ℝ) * (b2r (H ω j) * E ω j / ρ_true)) =
        fun ω => (1 / ρ_true) * (b2r (H ω j) * E ω j) := by ext ω; ring
    rw [heq, expect_const_mul]
    have hmul := mul_le_mul_of_nonneg_left (hshift j) (div_nonneg zero_le_one (le_of_lt hρ))
    have hcancel : 1 / ρ_true * ρ_true = 1 := div_mul_cancel₀ _ (ne_of_gt hρ)
    linarith
  have hsum_le : (∑ j : Fin m, expect P (fun ω => (1 : ℝ) * (b2r (H ω j) * E ω j / ρ_true))) ≤ (m : ℝ) := by
    calc ∑ j : Fin m, expect P (fun ω => (1 : ℝ) * (b2r (H ω j) * E ω j / ρ_true))
        ≤ ∑ _j : Fin m, (1 : ℝ) := Finset.sum_le_sum (fun j _ => hterm j)
      _ = (m : ℝ) := by simp
  have h2 : ((α - δ) / (m : ℝ)) * (∑ j : Fin m, expect P (fun ω => (1 : ℝ) * (b2r (H ω j) * E ω j / ρ_true))) ≤ α - δ := by
    have hmul := mul_le_mul_of_nonneg_left hsum_le (div_nonneg hαδ (le_of_lt hm_pos))
    have hcancel : (α - δ) / (m : ℝ) * (m : ℝ) = α - δ := div_mul_cancel₀ _ (ne_of_gt hm_pos)
    linarith
  linarith

/-! ## Section 6: Proof of Theorem 6 (Heterogeneous Multi-Site Dominance over Uniform Scaling) -/

/-- **Theorem 6 (Strict Dominance of Heterogeneous Multi-Site ShiftSafe-eBH over Uniform Worst-Case Scaling):** -/
theorem heterogeneous_dominates_uniform :
    (∀ {m : ℕ} (α ρ_max : ℝ) (ρ w E : Fin m → ℝ) (R_unif R_het : Fin m → Bool),
      (∀ j, 0 < ρ j ∧ ρ j ≤ ρ_max) →
      IsShiftSafeSelfConsistent α (fun _ => ρ_max) w E R_unif →
      IsShiftSafeEbh α ρ w E R_het →
      rejCount R_unif ≤ rejCount R_het) ∧
    (∀ {m : ℕ}, 2 ≤ m → ∀ (α ρ_lo ρ_hi : ℝ),
      0 < α → 0 < ρ_lo → ρ_lo < ρ_hi →
      ∃ (ρ E : Fin m → ℝ) (R_unif R_het : Fin m → Bool),
        (∀ j, ρ j = ρ_lo ∨ ρ j = ρ_hi) ∧
        (∀ j, 0 ≤ E j) ∧
        IsShiftSafeEbh α (fun _ => ρ_hi) (fun _ => 1) E R_unif ∧
        IsShiftSafeEbh α ρ (fun _ => 1) E R_het ∧
        rejCount R_unif = 0 ∧ 1 ≤ rejCount R_het) := by
  refine ⟨?_, ?_⟩
  · intro m α ρ_max ρ w E R_unif R_het hρ hsc_u hhet
    have hsc_het : IsShiftSafeSelfConsistent α ρ w E R_unif := by
      intro j hj
      have h1 := hsc_u j hj
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hmul := mul_le_mul_of_nonneg_left (hρ j).2 hm_nn
      linarith
    exact hhet.2 R_unif hsc_het
  · intro m hm α ρ_lo ρ_hi hα0 hρlo hlt
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) hm)
    let j0 : Fin m := ⟨0, by omega⟩
    let ρ : Fin m → ℝ := fun j => if j = j0 then ρ_lo else ρ_hi
    -- Place signal strictly between m * ρ_lo / α and m * ρ_hi / α ONLY at j0, and 0 elsewhere!
    let E : Fin m → ℝ := fun j => if j = j0 then ((m : ℝ) * ρ_lo) / α else 0
    let R_unif : Fin m → Bool := fun _ => false
    obtain ⟨R_het, hR_het⟩ := ebh_existence_and_optimality α ρ (fun _ => 1) E
    refine ⟨ρ, E, R_unif, R_het, ?_, ?_, ?_, hR_het, ?_, ?_⟩
    · intro j; dsimp only [ρ]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    · intro j; dsimp only [E]; split_ifs
      · exact div_nonneg (mul_nonneg (le_of_lt hm_pos) (le_of_lt hρlo)) (le_of_lt hα0)
      · exact le_rfl
    · refine ⟨(fun j hj => by cases hj), ?_⟩
      intro R' hR'
      -- Under uniform ρ_hi, no index j ≠ j0 can be rejected (since E j = 0 < m * ρ_hi), so |R'| ≤ 1;
      -- then j0 needs m * ρ_hi ≤ α * 1 * (m * ρ_lo / α) = m * ρ_lo, contradiction!
      have hother : ∀ j : Fin m, j ≠ j0 → R' j = false := by
        intro j hne
        cases hRj : R' j with
        | false => rfl
        | true =>
          have h1 := hR' j hRj
          dsimp only [E] at h1
          simp only [hne, ↓reduceIte, mul_one, mul_zero] at h1
          have hpos : 0 < (m : ℝ) * ρ_hi := mul_pos hm_pos (lt_trans hρlo hlt)
          linarith
      have hj0_false : R' j0 = false := by
        cases h0 : R' j0 with
        | false => rfl
        | true =>
          have hcnt : rejCount R' = 1 := by
            unfold rejCount
            rw [Finset.sum_eq_single j0]
            · simp [b2r, h0]
            · intro j _ hne; simp [b2r, hother j hne]
            · intro h; exact absurd (Finset.mem_univ j0) h
          have h1 := hR' j0 h0
          rw [hcnt] at h1
          dsimp only [E] at h1
          simp only [↓reduceIte, mul_one] at h1
          have heq : α * ((m : ℝ) * ρ_lo / α) = (m : ℝ) * ρ_lo := by field_simp [ne_of_gt hα0]
          have hstrict : (m : ℝ) * ρ_lo < (m : ℝ) * ρ_hi := mul_lt_mul_of_pos_left hlt hm_pos
          linarith
      have hzero : rejCount R' = 0 := by
        unfold rejCount
        apply Finset.sum_eq_zero
        intro j _
        by_cases hj : j = j0
        · subst hj; simp [b2r, hj0_false]
        · simp [b2r, hother j hj]
      have hz_u : rejCount R_unif = 0 := by unfold rejCount; dsimp only [R_unif]; simp [b2r]
      linarith
    · unfold rejCount; dsimp only [R_unif]; simp [b2r]
    · -- Witness R1 rejecting only j0 IS self-consistent under heterogeneous ρ!
      let R1 : Fin m → Bool := fun j => if j = j0 then true else false
      have hcnt1 : rejCount R1 = 1 := by
        unfold rejCount
        rw [Finset.sum_eq_single j0]
        · dsimp only [R1]; simp [b2r]
        · intro j _ hne; dsimp only [R1]; simp [b2r, hne]
        · intro h; exact absurd (Finset.mem_univ j0) h
      have hsc1 : IsShiftSafeSelfConsistent α ρ (fun _ => 1) E R1 := by
        intro j hj
        have hjj : j = j0 := by
          dsimp only [R1] at hj; by_contra hne; simp [hne] at hj
        subst hjj
        rw [hcnt1]
        dsimp only [ρ, E]
        simp only [↓reduceIte, mul_one]
        have heq : α * ((m : ℝ) * ρ_lo / α) = (m : ℝ) * ρ_lo := by field_simp [ne_of_gt hα0]
        linarith
      have hle := hR_het.2 R1 hsc1
      linarith

end ShiftSafeFDR
