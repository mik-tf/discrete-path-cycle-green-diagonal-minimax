import DiscreteGreenMinimax.Defs

namespace DiscreteGreenMinimax

noncomputable section

theorem wing_cond_recurrence (c : ℝ) (hc : 0 < c) (k : ℕ) :
    wing_cond c (k + 1) = wing_cond c k / (1 + wing_cond c k) := by
  unfold wing_cond
  have hc0 : c ≠ 0 := hc.ne'
  have hk1 : c⁻¹ + (k : ℝ) ≠ 0 := by positivity
  have hk2 : c⁻¹ + ((k : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  have hden : 1 + (c⁻¹ + (k : ℝ))⁻¹ ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem wing_cond_strict_anti (c : ℝ) (hc : 0 < c) (k : ℕ) :
    wing_cond c (k + 1) < wing_cond c k := by
  unfold wing_cond
  have hpos : 0 < c⁻¹ + (k : ℝ) := by positivity
  have hlt : c⁻¹ + (k : ℝ) < c⁻¹ + ((k + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact inv_strictAnti₀ hpos hlt

theorem outer_diag_bound (d d' G_next S : ℝ) (hd : 0 < d) (hdd' : d < d')
    (hG0 : 0 ≤ G_next) (hGS : G_next ≤ S) (hS : 1 / (1 + d) + S / (1 + d) ^ 2 ≤ S) :
    1 / (1 + d') + G_next / (1 + d') ^ 2 < S := by
  have hd1 : 0 < 1 + d := by linarith
  have hd2 : 0 < 1 + d' := by linarith
  have hlt : 1 + d < 1 + d' := by linarith
  have hinv1 : 1 / (1 + d') < 1 / (1 + d) :=
    one_div_lt_one_div_of_lt hd1 hlt
  have hSpos : 0 < S := by
    have h1 : 0 < 1 / (1 + d) := by positivity
    have h2 : 0 ≤ S / (1 + d) ^ 2 := by
      have : 0 ≤ S := by
        nlinarith [sq_nonneg (1 + d)]
      positivity
    linarith
  have hinv2 : G_next / (1 + d') ^ 2 < S / (1 + d) ^ 2 := by
    have h1 : G_next / (1 + d') ^ 2 ≤ S / (1 + d') ^ 2 :=
      div_le_div_of_nonneg_right hGS (sq_nonneg (1 + d'))
    have hsq : (1 + d) ^ 2 < (1 + d') ^ 2 := by nlinarith
    have h2 : S / (1 + d') ^ 2 < S / (1 + d) ^ 2 :=
      div_lt_div_of_pos_left hSpos (sq_pos_of_pos hd1) hsq
    linarith
  linarith

theorem singleton_threshold_equiv (M a d : ℝ) (hd : 0 < d) :
    M + a + d / (1 + d) ≤ d * (2 + d) / (1 + d) ↔ M + a ≤ d := by
  have h1d : 0 < 1 + d := by linarith
  have heq : d * (2 + d) / (1 + d) = d + d / (1 + d) := by
    field_simp
    ring
  rw [heq]
  constructor <;> intro h <;> linarith

theorem core_append_transition (n : ℕ) (t a_new : ℝ) (ht : 0 < t) (ha : 0 < a_new)
    (heq : t = a_new) :
    (2 * t + ((n : ℝ) - 2) * (t ^ 2 / (1 + t)) - a_new / (1 + a_new) =
      2 * t + (((n + 1 : ℕ) : ℝ) - 2) * (t ^ 2 / (1 + t)) - a_new) ∧
      (t - a_new / (1 + a_new) = t ^ 2 / (1 + t)) := by
  subst heq
  have h1t : 1 + t ≠ 0 := by linarith
  push_cast
  constructor <;> { field_simp; ring }

theorem schur_loss_strict_mono (X₁ X₂ D M : ℝ) (hX1 : 0 < X₁) (h12 : X₁ < X₂)
    (hX2D : X₂ < D) (hM : 0 < M) :
    X₁ ^ 2 / (1 / M + X₁ * (D - X₁) / D) < X₂ ^ 2 / (1 / M + X₂ * (D - X₂) / D) := by
  have hD : 0 < D := by linarith
  have hX2 : 0 < X₂ := by linarith
  have hd1 : 0 < 1 / M + X₁ * (D - X₁) / D := by
    have : 0 < 1 / M := by positivity
    have : 0 ≤ X₁ * (D - X₁) / D := by
      have : 0 < D - X₁ := by linarith
      positivity
    linarith
  have hd2 : 0 < 1 / M + X₂ * (D - X₂) / D := by
    have : 0 < 1 / M := by positivity
    have : 0 ≤ X₂ * (D - X₂) / D := by
      have : 0 < D - X₂ := by linarith
      positivity
    linarith
  rw [div_lt_div_iff₀ hd1 hd2]
  have hdiff : X₂ ^ 2 * (1 / M + X₁ * (D - X₁) / D) - X₁ ^ 2 * (1 / M + X₂ * (D - X₂) / D) =
      (X₂ - X₁) * ((X₁ + X₂) / M + X₁ * X₂) := by
    field_simp
    ring
  have hpos : 0 < (X₂ - X₁) * ((X₁ + X₂) / M + X₁ * X₂) := by
    have : 0 < X₂ - X₁ := by linarith
    have : 0 < (X₁ + X₂) / M + X₁ * X₂ := by positivity
    positivity
  linarith

theorem cycle_spike_inverse (N : ℕ) (hN : 3 ≤ N) (M : ℝ) (hM : 0 < M)
    (j i : ℕ) (hj : j < N) (hi : i < N) :
    cyc_spike_row_mul N M j i = if i = j then 1 else 0 := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hM0 : M ≠ 0 := hM.ne'
  unfold cyc_spike_row_mul u_cyc_spike
  by_cases hi0 : i = 0
  · subst hi0
    have hm1 : (0 + N - 1) % N = N - 1 := by
      have heq : 0 + N - 1 = N - 1 := by omega
      rw [heq]
      exact Nat.mod_eq_of_lt (by omega)
    have hp1 : (0 + 1) % N = 1 := Nat.mod_eq_of_lt (by omega)
    rw [hm1, hp1]
    simp only [↓reduceIte, Nat.cast_zero, Nat.cast_one]
    have h0_min : ∀ x : ℝ, 0 ≤ x → min x 0 = 0 := fun x hx => min_eq_right hx
    have h0_max : ∀ x : ℝ, 0 ≤ x → max x 0 = x := fun x hx => max_eq_left hx
    have hmin0 : ∀ x : ℝ, 0 ≤ x → min 0 x = 0 := fun x hx => min_eq_left hx
    have hmax0 : ∀ x : ℝ, 0 ≤ x → max 0 x = x := fun x hx => max_eq_right hx
    rw [h0_min (j : ℝ) (Nat.cast_nonneg j), h0_max (j : ℝ) (Nat.cast_nonneg j)]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [Nat.cast_zero, ↓reduceIte]
      rw [hmin0 (1 : ℝ) (by norm_num), hmax0 (1 : ℝ) (by norm_num),
          hmin0 ((N - 1 : ℕ) : ℝ) (Nat.cast_nonneg _), hmax0 ((N - 1 : ℕ) : ℝ) (Nat.cast_nonneg _)]
      field_simp
      ring
    · have hj_pos : 1 ≤ j := by omega
      have hj_le : j ≤ N - 1 := by omega
      have h0j : (0 : ℕ) ≠ j := by omega
      simp only [h0j, ↓reduceIte]
      have h1 : (j : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hj_le
      have h2 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_pos
      rw [min_eq_left h1, max_eq_right h1, min_eq_right h2, max_eq_left h2]
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      field_simp
      ring
  · have hi_pos : 1 ≤ i := by omega
    by_cases hin : i = N - 1
    · subst hin
      have hm1 : (N - 1 + N - 1) % N = N - 2 := by
        have heq : N - 1 + N - 1 = N + (N - 2) := by omega
        rw [heq, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      have hp1 : (N - 1 + 1) % N = 0 := by
        have heq : N - 1 + 1 = N := by omega
        rw [heq, Nat.mod_self]
      rw [hm1, hp1]
      simp only [hi0, ↓reduceIte, Nat.cast_zero, add_zero]
      rw [min_eq_right (Nat.cast_nonneg (j : ℕ)), max_eq_left (Nat.cast_nonneg (j : ℕ))]
      by_cases hjn : j = N - 1
      · subst hjn
        simp only [↓reduceIte, min_self, max_self]
        have hle : ((N - 2 : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N - 2 ≤ N - 1)
        rw [min_eq_right hle, max_eq_left hle]
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : 2 ≤ N)]
        push_cast
        field_simp
        ring
      · have hj_le : j ≤ N - 2 := by omega
        have hne : N - 1 ≠ j := by omega
        simp only [hne, ↓reduceIte]
        have h1 : (j : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ N - 1)
        have h2 : (j : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast hj_le
        rw [min_eq_left h1, max_eq_right h1, min_eq_left h2, max_eq_right h2]
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : 2 ≤ N)]
        push_cast
        field_simp
        ring
    · have hi_lt : i + 1 < N := by omega
      have hm1 : (i + N - 1) % N = i - 1 := by
        have heq : i + N - 1 = (i - 1) + N := by omega
        rw [heq, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      have hp1 : (i + 1) % N = i + 1 := Nat.mod_eq_of_lt hi_lt
      rw [hm1, hp1]
      simp only [hi0, ↓reduceIte, add_zero]
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hne : i ≠ j := hij.ne
        simp only [hne, ↓reduceIte]
        have h1 : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij.le
        have h2 : ((i - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : i - 1 ≤ j)
        have h3 : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ j)
        rw [min_eq_right h1, max_eq_left h1, min_eq_right h2, max_eq_left h2,
            min_eq_right h3, max_eq_left h3]
        rw [Nat.cast_sub (by omega : 1 ≤ i)]
        push_cast
        field_simp
        ring
      · simp only [↓reduceIte, min_self, max_self]
        have h1 : ((i - 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : i - 1 ≤ i)
        have h2 : (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : i ≤ i + 1)
        rw [min_eq_right h1, max_eq_left h1, min_eq_left h2, max_eq_right h2]
        rw [Nat.cast_sub (by omega : 1 ≤ i)]
        push_cast
        field_simp
        ring
      · have hne : i ≠ j := hji.ne'
        simp only [hne, ↓reduceIte]
        have h1 : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast hji.le
        have h2 : (j : ℝ) ≤ ((i - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ i - 1)
        have h3 : (j : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ i + 1)
        rw [min_eq_left h1, max_eq_right h1, min_eq_left h2, max_eq_right h2,
            min_eq_left h3, max_eq_right h3]
        rw [Nat.cast_sub (by omega : 1 ≤ i)]
        push_cast
        field_simp
        ring

theorem cycle_spike_max (N : ℕ) (hN : 3 ≤ N) (M : ℝ) (j : ℕ) (hj : j < N) :
    1 / M + ((j : ℝ) * ((N : ℝ) - (j : ℝ))) / (N : ℝ) ≤
      1 / M + (((N * N / 4 : ℕ) : ℝ) / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hnat : 4 * (j * (N - j)) ≤ N * N := by
    zify [hj.le]
    nlinarith [sq_nonneg ((N : ℤ) - 2 * (j : ℤ))]
  have hdiv : j * (N - j) ≤ N * N / 4 :=
    (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
  have hreal : (j : ℝ) * ((N : ℝ) - (j : ℝ)) ≤ ((N * N / 4 : ℕ) : ℝ) := by
    have hcast : ((j * (N - j) : ℕ) : ℝ) ≤ ((N * N / 4 : ℕ) : ℝ) := Nat.cast_le.mpr hdiv
    rwa [Nat.cast_mul, Nat.cast_sub hj.le] at hcast
  have hq : ((j : ℝ) * ((N : ℝ) - (j : ℝ))) / (N : ℝ) ≤ ((N * N / 4 : ℕ) : ℝ) / (N : ℝ) :=
    div_le_div_of_nonneg_right hreal hNpos.le
  linarith

theorem cycle_uniform_inverse (N : ℕ) (hN : 3 ≤ N) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (k : ℕ) (hk : k < N) :
    (r + r⁻¹) * G_cyc_unif N r k - G_cyc_unif N r ((k + N - 1) % N) -
      G_cyc_unif N r ((k + 1) % N) = if k = 0 then 1 else 0 := by
  have hr_ne : r ≠ 0 := hr0.ne'
  have h1r2 : 1 - r ^ 2 ≠ 0 := by nlinarith
  have hrN_lt : r ^ N < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
  have h1rN : 1 - r ^ N ≠ 0 := by linarith
  unfold G_cyc_unif
  by_cases hk0 : k = 0
  · subst hk0
    have hm1 : (0 + N - 1) % N = N - 1 := by
      have heq : 0 + N - 1 = N - 1 := by omega
      rw [heq]
      exact Nat.mod_eq_of_lt (by omega)
    have hp1 : (0 + 1) % N = 1 := Nat.mod_eq_of_lt (by omega)
    rw [hm1, hp1]
    simp only [↓reduceIte, Nat.sub_zero, pow_zero, pow_one]
    have hsub : N - (N - 1) = 1 := by omega
    rw [hsub, pow_one]
    have hrN : r ^ N = r ^ (N - 1) * r := by
      have heq : N = (N - 1) + 1 := by omega
      conv_lhs => rw [heq, pow_succ]
    field_simp
    rw [hrN]
    ring
  · by_cases hkn : k = N - 1
    · subst hkn
      have hm1 : (N - 1 + N - 1) % N = N - 2 := by
        have heq : N - 1 + N - 1 = N + (N - 2) := by omega
        rw [heq, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      have hp1 : (N - 1 + 1) % N = 0 := by
        have heq : N - 1 + 1 = N := by omega
        rw [heq, Nat.mod_self]
      rw [hm1, hp1]
      simp only [hk0, ↓reduceIte, Nat.sub_zero, pow_zero]
      have h1 : N - (N - 1) = 1 := by omega
      have h2 : N - (N - 2) = 2 := by omega
      rw [h1, h2, pow_one, pow_two]
      have hrN1 : r ^ (N - 1) = r ^ (N - 2) * r := by
        have heq : N - 1 = (N - 2) + 1 := by omega
        conv_lhs => rw [heq, pow_succ]
      have hrN : r ^ N = r ^ (N - 2) * r * r := by
        have heq : N = (N - 1) + 1 := by omega
        conv_lhs => rw [heq, pow_succ, hrN1]
      field_simp
      rw [hrN, hrN1]
      ring
    · have hk_pos : 1 ≤ k := by omega
      have hk_lt : k + 1 < N := by omega
      have hm1 : (k + N - 1) % N = k - 1 := by
        have heq : k + N - 1 = (k - 1) + N := by omega
        rw [heq, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      have hp1 : (k + 1) % N = k + 1 := Nat.mod_eq_of_lt hk_lt
      rw [hm1, hp1]
      simp only [hk0, ↓reduceIte]
      have hpk : r ^ k = r ^ (k - 1) * r := by
        have heq : k = (k - 1) + 1 := by omega
        conv_lhs => rw [heq, pow_succ]
      have hpk1 : r ^ (k + 1) = r ^ (k - 1) * r * r := by
        rw [pow_succ, hpk]
      have hpNk : r ^ (N - k) = r ^ (N - (k + 1)) * r := by
        have heq : N - k = (N - (k + 1)) + 1 := by omega
        conv_lhs => rw [heq, pow_succ]
      have hpNk1 : r ^ (N - (k - 1)) = r ^ (N - (k + 1)) * r * r := by
        have heq : N - (k - 1) = (N - k) + 1 := by omega
        conv_lhs => rw [heq, pow_succ, hpNk]
      field_simp
      rw [hpk, hpk1, hpNk, hpNk1]
      ring

end

end DiscreteGreenMinimax
