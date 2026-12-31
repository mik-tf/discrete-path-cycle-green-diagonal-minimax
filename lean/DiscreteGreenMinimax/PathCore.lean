import DiscreteGreenMinimax.Defs

namespace DiscreteGreenMinimax

open Finset

noncomputable section

private lemma natAbs_sub_eq_left {a b : ℕ} (h : b ≤ a) :
    Int.natAbs ((a : ℤ) - (b : ℤ)) = a - b := by
  have h0 : (0 : ℤ) ≤ (a : ℤ) - (b : ℤ) := by omega
  have h1 : (Int.natAbs ((a : ℤ) - (b : ℤ)) : ℤ) = (a : ℤ) - (b : ℤ) :=
    Int.natAbs_of_nonneg h0
  omega

private lemma natAbs_sub_eq_right {a b : ℕ} (h : a ≤ b) :
    Int.natAbs ((a : ℤ) - (b : ℤ)) = b - a := by
  have h0 : (0 : ℤ) ≤ (b : ℤ) - (a : ℤ) := by omega
  have h1 : (Int.natAbs ((a : ℤ) - (b : ℤ)) : ℤ) = (b : ℤ) - (a : ℤ) := by
    rw [← Int.natAbs_neg, neg_sub]
    exact Int.natAbs_of_nonneg h0
  omega

theorem tridiagonal_core_inverse (n : ℕ) (hn : 2 ≤ n) (t a b : ℝ) (ht : 0 < t)
    (i k : ℕ) (hi : i < n) (hk : k < n) :
    core_row_mul n t a b i k = if i = k then 1 else 0 := by
  have h1t : 1 + t ≠ 0 := by linarith
  have ht0 : t ≠ 0 := by linarith
  have h2t : 2 + t ≠ 0 := by linarith
  unfold core_row_mul w_core G_core S_star
  by_cases hi0 : i = 0
  · subst hi0
    have h0n : (0 : ℕ) ≠ n - 1 := by omega
    have h0lt : 0 + 1 < n := by omega
    simp only [h0lt, ↓reduceIte, Nat.lt_irrefl]
    by_cases hk0 : 0 = k
    · subst hk0
      simp only [sub_self, Int.natAbs_zero, pow_zero, mul_one, ↓reduceIte]
      have hd : Int.natAbs (((0 + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) = 1 := by decide
      rw [hd, pow_one]
      field_simp
      ring
    · have hk_ge : 1 ≤ k := by omega
      simp only [hk0, ↓reduceIte]
      rw [natAbs_sub_eq_right (by omega : 0 ≤ k), natAbs_sub_eq_right (by omega : 0 + 1 ≤ k)]
      have hpow : (1 + t)⁻¹ ^ (k - 0) = (1 + t)⁻¹ ^ (k - (0 + 1)) * (1 + t)⁻¹ := by
        have hk_eq : k - 0 = (k - (0 + 1)) + 1 := by omega
        conv_lhs => rw [hk_eq, pow_succ]
      rw [hpow]
      field_simp
      ring
  · have hi_pos : 0 < i := by omega
    by_cases hin : i = n - 1
    · subst hin
      have hi_nlt : ¬((n - 1) + 1 < n) := by omega
      have h0n' : (n - 1) ≠ 0 := by omega
      simp only [h0n', hi_pos, hi_nlt, ↓reduceIte, add_zero]
      by_cases hik : n - 1 = k
      · subst hik
        simp only [sub_self, Int.natAbs_zero, pow_zero, mul_one, ↓reduceIte]
        rw [natAbs_sub_eq_right (by omega : n - 1 - 1 ≤ n - 1)]
        have h1 : (n - 1) - (n - 1 - 1) = 1 := by omega
        rw [h1, pow_one]
        field_simp
        ring
      · have hk_lt : k ≤ n - 1 - 1 := by omega
        simp only [hik, ↓reduceIte]
        rw [natAbs_sub_eq_left (by omega : k ≤ n - 1), natAbs_sub_eq_left hk_lt]
        have hpow : (1 + t)⁻¹ ^ (n - 1 - k) = (1 + t)⁻¹ ^ (n - 1 - 1 - k) * (1 + t)⁻¹ := by
          have heq : n - 1 - k = (n - 1 - 1 - k) + 1 := by omega
          conv_lhs => rw [heq, pow_succ]
        rw [hpow]
        field_simp
        ring
    · have hi_lt : i + 1 < n := by omega
      simp only [hi0, hin, hi_pos, hi_lt, ↓reduceIte]
      rcases lt_trichotomy i k with hik | rfl | hki
      · have hne : i ≠ k := hik.ne
        simp only [hne, ↓reduceIte]
        rw [natAbs_sub_eq_right (by omega : i ≤ k),
            natAbs_sub_eq_right (by omega : i - 1 ≤ k),
            natAbs_sub_eq_right (by omega : i + 1 ≤ k)]
        have h1 : (1 + t)⁻¹ ^ (k - (i - 1)) = (1 + t)⁻¹ ^ (k - (i + 1)) * (1 + t)⁻¹ ^ 2 := by
          have heq : k - (i - 1) = (k - (i + 1)) + 2 := by omega
          rw [heq, pow_add]
        have h2 : (1 + t)⁻¹ ^ (k - i) = (1 + t)⁻¹ ^ (k - (i + 1)) * (1 + t)⁻¹ := by
          have heq : k - i = (k - (i + 1)) + 1 := by omega
          rw [heq, pow_succ]
        rw [h1, h2]
        field_simp
        ring
      · simp only [sub_self, Int.natAbs_zero, pow_zero, mul_one, ↓reduceIte]
        rw [natAbs_sub_eq_right (by omega : i - 1 ≤ i),
            natAbs_sub_eq_left (by omega : i ≤ i + 1)]
        have h1 : i - (i - 1) = 1 := by omega
        have h2 : i + 1 - i = 1 := by omega
        rw [h1, h2, pow_one]
        field_simp
        ring
      · have hne : i ≠ k := hki.ne'
        simp only [hne, ↓reduceIte]
        rw [natAbs_sub_eq_left (by omega : k ≤ i),
            natAbs_sub_eq_left (by omega : k ≤ i - 1),
            natAbs_sub_eq_left (by omega : k ≤ i + 1)]
        have h1 : (1 + t)⁻¹ ^ (i - k) = (1 + t)⁻¹ ^ (i - 1 - k) * (1 + t)⁻¹ := by
          have heq : i - k = (i - 1 - k) + 1 := by omega
          rw [heq, pow_succ]
        have h2 : (1 + t)⁻¹ ^ (i + 1 - k) = (1 + t)⁻¹ ^ (i - 1 - k) * (1 + t)⁻¹ ^ 2 := by
          have heq : i + 1 - k = (i - 1 - k) + 2 := by omega
          rw [heq, pow_add]
        rw [h1, h2]
        field_simp
        ring

private lemma sum_Ico_const_mul_sub (q : ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (1 - q) * q ^ i = q ^ a - q ^ b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega)]
    rw [ih (by omega)]
    rw [pow_succ]
    ring

private lemma sum_Ico_rev_sub (q : ℝ) (k a b : ℕ) (ha : a ≤ b) (hbk : b ≤ k) :
    ∑ i ∈ Finset.Ico a b, (1 - q) * q ^ (k - i) = q ^ (k - b + 1) - q ^ (k - a + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega)]
    rw [ih (by omega) (by omega)]
    have h1 : k - (a + d) + 1 = (k - (a + d + 1) + 1) + 1 := by omega
    rw [h1, pow_succ]
    have h3 : k - (a + d + 1) + 1 = k - (a + d) := by omega
    rw [h3]
    ring

theorem dual_geometric_convolution (n : ℕ) (hn : 2 ≤ n) (t : ℝ) (_ht : 0 < t)
    (k : ℕ) (hk : k < n) :
    ∑ i ∈ Finset.range n,
      nu_unnorm n ((1 + t)⁻¹ ^ 2) i * ((1 + t)⁻¹ ^ 2) ^ (Int.natAbs ((i : ℤ) - (k : ℤ))) =
      1 + (1 + t)⁻¹ ^ 2 := by
  set q : ℝ := (1 + t)⁻¹ ^ 2
  have hsplit_top : ∑ i ∈ Finset.range n, nu_unnorm n q i * q ^ (Int.natAbs ((i : ℤ) - (k : ℤ))) =
      (∑ i ∈ Finset.range (n - 1), nu_unnorm n q i * q ^ (Int.natAbs ((i : ℤ) - (k : ℤ)))) +
        nu_unnorm n q (n - 1) * q ^ (Int.natAbs (((n - 1 : ℕ) : ℤ) - (k : ℤ))) := by
    have hn1 : n = (n - 1) + 1 := by omega
    conv_lhs => arg 1; rw [hn1]
    rw [Finset.sum_range_succ]
  have hsplit_bot : ∑ i ∈ Finset.range (n - 1), nu_unnorm n q i * q ^ (Int.natAbs ((i : ℤ) - (k : ℤ))) =
      nu_unnorm n q 0 * q ^ (Int.natAbs (((0 : ℕ) : ℤ) - (k : ℤ))) +
        ∑ i ∈ Finset.Ico 1 (n - 1), nu_unnorm n q i * q ^ (Int.natAbs ((i : ℤ) - (k : ℤ))) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  rw [hsplit_top, hsplit_bot]
  have hnu0 : nu_unnorm n q 0 = 1 := by simp [nu_unnorm]
  have hnun : nu_unnorm n q (n - 1) = 1 := by simp [nu_unnorm]
  rw [hnu0, hnun, one_mul, one_mul]
  have hmid : ∀ i ∈ Finset.Ico 1 (n - 1), nu_unnorm n q i = 1 - q := by
    intro i hi
    simp only [Finset.mem_Ico] at hi
    unfold nu_unnorm
    split_ifs with h
    · omega
    · rfl
  have hcongr_mid : ∑ i ∈ Finset.Ico 1 (n - 1), nu_unnorm n q i * q ^ (Int.natAbs ((i : ℤ) - (k : ℤ))) =
      ∑ i ∈ Finset.Ico 1 (n - 1), (1 - q) * q ^ (Int.natAbs ((i : ℤ) - (k : ℤ))) :=
    Finset.sum_congr rfl (fun i hi => by rw [hmid i hi])
  rw [hcongr_mid]
  by_cases hk0 : k = 0
  · subst hk0
    have hz : Int.natAbs (((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) = 0 := by decide
    have htop : Int.natAbs (((n - 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) = n - 1 :=
      natAbs_sub_eq_left (by omega : 0 ≤ n - 1)
    rw [hz, pow_zero, htop]
    have hc : ∑ i ∈ Finset.Ico 1 (n - 1), (1 - q) * q ^ (Int.natAbs ((i : ℤ) - ((0 : ℕ) : ℤ))) =
        ∑ i ∈ Finset.Ico 1 (n - 1), (1 - q) * q ^ i :=
      Finset.sum_congr rfl (fun i hi => by
        simp only [Finset.mem_Ico] at hi
        rw [natAbs_sub_eq_left (by omega : 0 ≤ i), Nat.sub_zero])
    rw [hc, sum_Ico_const_mul_sub q 1 (n - 1) (by omega), pow_one]
    ring
  · by_cases hkn : k = n - 1
    · subst hkn
      have hbot : Int.natAbs (((0 : ℕ) : ℤ) - ((n - 1 : ℕ) : ℤ)) = n - 1 := by
        simp only [Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast]
      have hz : Int.natAbs (((n - 1 : ℕ) : ℤ) - ((n - 1 : ℕ) : ℤ)) = 0 := by
        rw [sub_self, Int.natAbs_zero]
      rw [hbot, hz, pow_zero]
      have hc : ∑ i ∈ Finset.Ico 1 (n - 1), (1 - q) * q ^ (Int.natAbs ((i : ℤ) - ((n - 1 : ℕ) : ℤ))) =
          ∑ i ∈ Finset.Ico 1 (n - 1), (1 - q) * q ^ ((n - 1) - i) :=
        Finset.sum_congr rfl (fun i hi => by
          simp only [Finset.mem_Ico] at hi
          rw [natAbs_sub_eq_right (by omega : i ≤ n - 1)])
      rw [hc, sum_Ico_rev_sub q (n - 1) 1 (n - 1) (by omega) (by omega)]
      have h1 : n - 1 - (n - 1) + 1 = 1 := by omega
      have h2 : n - 1 - 1 + 1 = n - 1 := by omega
      rw [h1, h2, pow_one]
      ring
    · have hk1 : 1 ≤ k := by omega
      have hkn1 : k < n - 1 := by omega
      have hbot : Int.natAbs (((0 : ℕ) : ℤ) - (k : ℤ)) = k := by
        simp only [Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast]
      have htop : Int.natAbs (((n - 1 : ℕ) : ℤ) - (k : ℤ)) = n - 1 - k :=
        natAbs_sub_eq_left (by omega : k ≤ n - 1)
      rw [hbot, htop]
      have hsplit_mid : ∑ i ∈ Finset.Ico 1 (n - 1), (1 - q) * q ^ (Int.natAbs ((i : ℤ) - (k : ℤ))) =
          (∑ i ∈ Finset.Ico 1 k, (1 - q) * q ^ (Int.natAbs ((i : ℤ) - (k : ℤ)))) +
            (1 - q) * q ^ (Int.natAbs ((k : ℤ) - (k : ℤ))) +
            ∑ i ∈ Finset.Ico (k + 1) (n - 1), (1 - q) * q ^ (Int.natAbs ((i : ℤ) - (k : ℤ))) := by
        rw [← Finset.sum_Ico_consecutive _ hk1 (by omega : k ≤ n - 1)]
        rw [Finset.sum_eq_sum_Ico_succ_bot hkn1]
        ring
      rw [hsplit_mid, sub_self, Int.natAbs_zero, pow_zero, mul_one]
      have hc1 : ∑ i ∈ Finset.Ico 1 k, (1 - q) * q ^ (Int.natAbs ((i : ℤ) - (k : ℤ))) =
          ∑ i ∈ Finset.Ico 1 k, (1 - q) * q ^ (k - i) :=
        Finset.sum_congr rfl (fun i hi => by
          simp only [Finset.mem_Ico] at hi
          rw [natAbs_sub_eq_right (by omega : i ≤ k)])
      have hc2 : ∑ i ∈ Finset.Ico (k + 1) (n - 1), (1 - q) * q ^ (Int.natAbs ((i : ℤ) - (k : ℤ))) =
          ∑ i ∈ Finset.Ico (k + 1) (n - 1), (1 - q) * q ^ (i - k) :=
        Finset.sum_congr rfl (fun i hi => by
          simp only [Finset.mem_Ico] at hi
          rw [natAbs_sub_eq_left (by omega : k ≤ i)])
      rw [hc1, hc2, sum_Ico_rev_sub q k 1 k hk1 le_rfl]
      have hc2' : ∑ i ∈ Finset.Ico (k + 1) (n - 1), (1 - q) * q ^ (i - k) =
          ∑ j ∈ Finset.Ico 1 (n - 1 - k), (1 - q) * q ^ j := by
        refine Finset.sum_bij (fun i _ => i - k) ?_ ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_Ico] at hi ⊢
          omega
        · intro i₁ hi₁ i₂ hi₂ heq
          simp only [Finset.mem_Ico] at hi₁ hi₂
          omega
        · intro j hj
          simp only [Finset.mem_Ico] at hj
          refine ⟨j + k, ?_, by omega⟩
          simp only [Finset.mem_Ico]
          omega
        · intro i _
          rfl
      rw [hc2', sum_Ico_const_mul_sub q 1 (n - 1 - k) (by omega)]
      have he1 : k - k + 1 = 1 := by omega
      have he2 : k - 1 + 1 = k := by omega
      rw [he1, he2, pow_one]
      ring

theorem dual_variational_optimality (N : ℕ) (nu w w_star g_new F : Fin N → ℝ)
    (G_sq : Fin N → Fin N → ℝ) (S F_core : ℝ)
    (hnu_nonneg : ∀ i, 0 ≤ nu i)
    (hnu_sum : ∑ i, nu i = 1)
    (hg_conv : ∀ i, nu i ≠ 0 → S - ∑ k, G_sq i k * (w k - w_star k) ≤ g_new i)
    (hF_def : ∀ k, F k = ∑ i, nu i * G_sq i k)
    (hF_supp : ∀ k, w_star k ≠ 0 → F k = F_core)
    (hF_bound : ∀ k, F k ≤ F_core)
    (hw_nonneg : ∀ k, 0 ≤ w k)
    (hbudget : ∑ k, w k = ∑ k, w_star k) :
    S ≤ ∑ i, nu i * g_new i := by
  have h1 : ∑ i : Fin N, nu i * (S - ∑ k : Fin N, G_sq i k * (w k - w_star k)) ≤
      ∑ i : Fin N, nu i * g_new i := by
    apply Finset.sum_le_sum
    intro i _
    by_cases h0 : nu i = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left (hg_conv i h0) (hnu_nonneg i)
  have h2 : ∑ i : Fin N, nu i * (S - ∑ k : Fin N, G_sq i k * (w k - w_star k)) =
      S - ∑ k : Fin N, F k * (w k - w_star k) := by
    have hs1 : ∑ i : Fin N, nu i * (S - ∑ k : Fin N, G_sq i k * (w k - w_star k)) =
        (∑ i : Fin N, nu i) * S - ∑ i : Fin N, ∑ k : Fin N, nu i * (G_sq i k * (w k - w_star k)) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [hs1, hnu_sum, one_mul, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hF_def k, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  have h3 : ∑ k : Fin N, F k * (w k - w_star k) ≤ 0 := by
    have hdiff : ∑ k : Fin N, F k * (w k - w_star k) =
        ∑ k : Fin N, (F k - F_core) * (w k - w_star k) + F_core * ∑ k : Fin N, (w k - w_star k) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      ring
    have hsum0 : ∑ k : Fin N, (w k - w_star k) = 0 := by
      rw [Finset.sum_sub_distrib, hbudget, sub_self]
    rw [hdiff, hsum0, mul_zero, add_zero]
    refine Finset.sum_nonpos (fun k _ => ?_)
    by_cases hw0 : w_star k = 0
    · rw [hw0, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hF_bound k)) (hw_nonneg k)
    · rw [hF_supp k hw0, sub_self, zero_mul]
  linarith

end

end DiscreteGreenMinimax
