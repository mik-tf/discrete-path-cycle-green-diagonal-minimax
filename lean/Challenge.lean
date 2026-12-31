import Mathlib

namespace DiscreteGreenMinimax

open Finset

noncomputable section

def S_star (t : ℝ) : ℝ := (1 + t) / (t * (2 + t))

def G_core (t : ℝ) (i j : ℕ) : ℝ :=
  S_star t * (1 + t)⁻¹ ^ (Int.natAbs ((i : ℤ) - (j : ℤ)))

def w_core (n : ℕ) (t a b : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then t - a else if i = n - 1 then t - b else t ^ 2 / (1 + t)

def core_row_mul (n : ℕ) (t a b : ℝ) (i k : ℕ) : ℝ :=
  ((if i = 0 then 1 + a else if i = n - 1 then 1 + b else 2) + w_core n t a b i) * G_core t i k +
    (if 0 < i then -G_core t (i - 1) k else 0) +
    (if i + 1 < n then -G_core t (i + 1) k else 0)

def nu_unnorm (n : ℕ) (q : ℝ) (i : ℕ) : ℝ :=
  if i = 0 ∨ i = n - 1 then 1 else 1 - q

def wing_cond (c : ℝ) (k : ℕ) : ℝ := (c⁻¹ + (k : ℝ))⁻¹

def u_cyc_spike (N : ℕ) (M : ℝ) (j k : ℕ) : ℝ :=
  1 / M + ((min j k : ℝ) * ((N : ℝ) - (max j k : ℝ))) / (N : ℝ)

def cyc_spike_row_mul (N : ℕ) (M : ℝ) (j i : ℕ) : ℝ :=
  (2 + (if i = 0 then M else 0)) * u_cyc_spike N M j i -
    u_cyc_spike N M j ((i + N - 1) % N) -
    u_cyc_spike N M j ((i + 1) % N)

def G_cyc_unif (N : ℕ) (r : ℝ) (d : ℕ) : ℝ :=
  (r / (1 - r ^ 2)) * (r ^ d + r ^ (N - d)) / (1 - r ^ N)

theorem tridiagonal_core_inverse (n : ℕ) (hn : 2 ≤ n) (t a b : ℝ) (ht : 0 < t)
    (i k : ℕ) (hi : i < n) (hk : k < n) :
    core_row_mul n t a b i k = if i = k then 1 else 0 := by
  sorry

theorem dual_geometric_convolution (n : ℕ) (hn : 2 ≤ n) (t : ℝ) (ht : 0 < t)
    (k : ℕ) (hk : k < n) :
    ∑ i ∈ Finset.range n,
      nu_unnorm n ((1 + t)⁻¹ ^ 2) i * ((1 + t)⁻¹ ^ 2) ^ (Int.natAbs ((i : ℤ) - (k : ℤ))) =
      1 + (1 + t)⁻¹ ^ 2 := by
  sorry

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
  sorry

theorem wing_cond_recurrence (c : ℝ) (hc : 0 < c) (k : ℕ) :
    wing_cond c (k + 1) = wing_cond c k / (1 + wing_cond c k) := by
  sorry

theorem wing_cond_strict_anti (c : ℝ) (hc : 0 < c) (k : ℕ) :
    wing_cond c (k + 1) < wing_cond c k := by
  sorry

theorem outer_diag_bound (d d' G_next S : ℝ) (hd : 0 < d) (hdd' : d < d')
    (hG0 : 0 ≤ G_next) (hGS : G_next ≤ S) (hS : 1 / (1 + d) + S / (1 + d) ^ 2 ≤ S) :
    1 / (1 + d') + G_next / (1 + d') ^ 2 < S := by
  sorry

theorem singleton_threshold_equiv (M a d : ℝ) (hd : 0 < d) :
    M + a + d / (1 + d) ≤ d * (2 + d) / (1 + d) ↔ M + a ≤ d := by
  sorry

theorem core_append_transition (n : ℕ) (t a_new : ℝ) (ht : 0 < t) (ha : 0 < a_new)
    (heq : t = a_new) :
    (2 * t + ((n : ℝ) - 2) * (t ^ 2 / (1 + t)) - a_new / (1 + a_new) =
      2 * t + (((n + 1 : ℕ) : ℝ) - 2) * (t ^ 2 / (1 + t)) - a_new) ∧
      (t - a_new / (1 + a_new) = t ^ 2 / (1 + t)) := by
  sorry

theorem schur_loss_strict_mono (X₁ X₂ D M : ℝ) (hX1 : 0 < X₁) (h12 : X₁ < X₂)
    (hX2D : X₂ < D) (hM : 0 < M) :
    X₁ ^ 2 / (1 / M + X₁ * (D - X₁) / D) < X₂ ^ 2 / (1 / M + X₂ * (D - X₂) / D) := by
  sorry

theorem cycle_spike_inverse (N : ℕ) (hN : 3 ≤ N) (M : ℝ) (hM : 0 < M)
    (j i : ℕ) (hj : j < N) (hi : i < N) :
    cyc_spike_row_mul N M j i = if i = j then 1 else 0 := by
  sorry

theorem cycle_spike_max (N : ℕ) (hN : 3 ≤ N) (M : ℝ) (j : ℕ) (hj : j < N) :
    1 / M + ((j : ℝ) * ((N : ℝ) - (j : ℝ))) / (N : ℝ) ≤
      1 / M + (((N * N / 4 : ℕ) : ℝ) / (N : ℝ)) := by
  sorry

theorem cycle_uniform_inverse (N : ℕ) (hN : 3 ≤ N) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (k : ℕ) (hk : k < N) :
    (r + r⁻¹) * G_cyc_unif N r k - G_cyc_unif N r ((k + N - 1) % N) -
      G_cyc_unif N r ((k + 1) % N) = if k = 0 then 1 else 0 := by
  sorry

end

end DiscreteGreenMinimax
