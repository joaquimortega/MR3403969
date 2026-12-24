/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BoundedPolynomials.Defs

/-!
# Unitary matrices with small entries

The matrix `(n^{-1/2} ζ^{jk})`, `ζ = e^{2πi/n}`, used by J. Marzo, J. Ortega-Cerdà in *Uniformly
bounded orthonormal polynomials on the sphere* (p. 890), and its real variant
`n^{-1/2} (cos(2πjk/n) + sin(2πjk/n))`, which gives real valued orthonormal functions. Unitarity
follows from the sums of the powers of the roots of unity.

## Implementation notes
SIMPLIFICATION/NOTEBOOK: with `hartleyMatrix` in the place of `(ζ^{jk})` the orthonormal functions
are real valued, that is, they lie in the real space; the complex statement of the paper follows.
-/

@[expose] public noncomputable section

open scoped Matrix

namespace UBP

/-- The matrix `n^{-1/2} ζ^{jk}` with `ζ = e^{2πi/n}`. -/
def fourierMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k ↦ Complex.exp (2 * Real.pi * Complex.I / n) ^ ((j : ℕ) * (k : ℕ)) / √n

/-- The matrix `n^{-1/2} (cos(2πjk/n) + sin(2πjk/n))`. -/
def hartleyMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦ (Real.cos (2 * Real.pi * j * k / n) + Real.sin (2 * Real.pi * j * k / n)) / √n

/-- The sum of the powers of an `n`-th root of unity. -/
private theorem sum_fin_pow_of_pow_eq_one {n : ℕ} {ω : ℂ} (h : ω ^ n = 1) :
    ∑ l : Fin n, ω ^ (l : ℕ) = if ω = 1 then (n : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ ω ^ l)]
  split_ifs with h1
  · simp [h1]
  · rw [geom_sum_eq h1, h, sub_self, zero_div]

private theorem norm_zeta (n : ℕ) : ‖Complex.exp (2 * Real.pi * Complex.I / n)‖ = 1 := by
  rw [show (2 * Real.pi * Complex.I / n : ℂ) = ((2 * Real.pi / n : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private theorem zeta_pow (n m : ℕ) : Complex.exp (2 * Real.pi * Complex.I / n) ^ m =
    Complex.exp (((2 * Real.pi * m / n : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- `ζ^j / ζ^k` is `1` only if `j = k`. -/
private theorem zeta_pow_div_eq_one_iff {n : ℕ} (j k : Fin n) :
    Complex.exp (2 * Real.pi * Complex.I / n) ^ (j : ℕ) /
      Complex.exp (2 * Real.pi * Complex.I / n) ^ (k : ℕ) = 1 ↔ j = k := by
  have hn : n ≠ 0 := by have := j.pos; lia
  have hζ := Complex.isPrimitiveRoot_exp n hn
  rw [div_eq_one_iff_eq (pow_ne_zero _ (Complex.exp_ne_zero _))]
  exact ⟨fun h ↦ Fin.ext (hζ.pow_inj j.isLt k.isLt h), fun h ↦ by rw [h]⟩

private theorem zeta_pow_pow (n m : ℕ) :
    (Complex.exp (2 * Real.pi * Complex.I / n) ^ m) ^ n = 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [pow_right_comm, (Complex.isPrimitiveRoot_exp n hn).pow_eq_one, one_pow]

private theorem sum_zeta_pow_div {n : ℕ} (j k : Fin n) :
    ∑ l : Fin n, (Complex.exp (2 * Real.pi * Complex.I / n) ^ (j : ℕ) /
      Complex.exp (2 * Real.pi * Complex.I / n) ^ (k : ℕ)) ^ (l : ℕ) =
      if j = k then (n : ℂ) else 0 := by
  rw [sum_fin_pow_of_pow_eq_one (by rw [div_pow, zeta_pow_pow, zeta_pow_pow, div_one])]
  simp only [zeta_pow_div_eq_one_iff]

/-- The matrix `fourierMatrix n` is unitary. -/
theorem fourierMatrix_mul_conjTranspose (n : ℕ) : fourierMatrix n * (fourierMatrix n)ᴴ = 1 := by
  ext j k
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast j.pos.ne'
  have hsq : ((√n : ℝ) : ℂ) * (√n : ℝ) = n := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
  have key : ∀ l : Fin n, fourierMatrix n j l * star (fourierMatrix n k l) =
      (Complex.exp (2 * Real.pi * Complex.I / n) ^ (j : ℕ) /
        Complex.exp (2 * Real.pi * Complex.I / n) ^ (k : ℕ)) ^ (l : ℕ) / n := by
    intro l
    simp only [fourierMatrix, Matrix.of_apply, Complex.star_def, map_div₀, map_pow,
      Complex.conj_ofReal]
    rw [← Complex.inv_eq_conj (norm_zeta n), div_mul_div_comm, hsq, div_pow, inv_pow,
      ← pow_mul, ← pow_mul, ← div_eq_mul_inv]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, key, ← Finset.sum_div, sum_zeta_pow_div,
    Matrix.one_apply]
  split_ifs <;> simp [hn]

/-- The entries of `fourierMatrix n` have modulus `n^{-1/2}`. -/
theorem norm_fourierMatrix (n : ℕ) (j k : Fin n) : ‖fourierMatrix n j k‖ = 1 / √n := by
  simp only [fourierMatrix, Matrix.of_apply, norm_div, norm_pow, norm_zeta, one_pow,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- The matrix `hartleyMatrix n` is orthogonal. -/
theorem hartleyMatrix_mul_conjTranspose (n : ℕ) : hartleyMatrix n * (hartleyMatrix n)ᴴ = 1 := by
  ext j k
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast j.pos.ne'
  set ζ := Complex.exp (2 * Real.pi * Complex.I / n) with hζ
  have key : ∀ l : Fin n, hartleyMatrix n j l * star (hartleyMatrix n k l) =
      (((ζ ^ (j : ℕ) / ζ ^ (k : ℕ)) ^ (l : ℕ)).re +
        ((ζ ^ ((j : ℕ) + k)) ^ (l : ℕ)).im) / n := by
    intro l
    have h1 : (ζ ^ (j : ℕ) / ζ ^ (k : ℕ)) ^ (l : ℕ) = Complex.exp
        (((2 * Real.pi * j * l / n - 2 * Real.pi * k * l / n : ℝ) : ℂ) * Complex.I) := by
      rw [hζ, zeta_pow, zeta_pow, ← Complex.exp_sub, ← Complex.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have h2 : (ζ ^ ((j : ℕ) + k)) ^ (l : ℕ) = Complex.exp
        (((2 * Real.pi * j * l / n + 2 * Real.pi * k * l / n : ℝ) : ℂ) * Complex.I) := by
      rw [hζ, zeta_pow, ← Complex.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [h1, h2, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    simp only [hartleyMatrix, Matrix.of_apply, star_trivial]
    rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg n), Real.cos_sub, Real.sin_add]
    ring
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, key, ← Finset.sum_div,
    Finset.sum_add_distrib, ← Complex.re_sum, ← Complex.im_sum]
  rw [hζ, sum_zeta_pow_div, sum_fin_pow_of_pow_eq_one (zeta_pow_pow n _), Matrix.one_apply]
  split_ifs <;> simp [hn]

/-- The entries of `hartleyMatrix n` are at most `2 n^{-1/2}`. -/
theorem norm_hartleyMatrix_le (n : ℕ) (j k : Fin n) : ‖hartleyMatrix n j k‖ ≤ 2 / √n := by
  simp only [hartleyMatrix, Matrix.of_apply, norm_div,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
  gcongr
  refine (abs_add_le _ _).trans ?_
  linarith [Real.abs_cos_le_one (2 * Real.pi * j * k / n),
    Real.abs_sin_le_one (2 * Real.pi * j * k / n)]

end UBP
