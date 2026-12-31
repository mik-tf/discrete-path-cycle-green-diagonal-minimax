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

end

end DiscreteGreenMinimax
