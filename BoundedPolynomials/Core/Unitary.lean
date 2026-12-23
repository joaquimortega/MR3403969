/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BoundedPolynomials.Defs

/-!
# Unitary matrices with small entries

The matrix `(n^{-1/2} ζ^{jk})`, `ζ = e^{2πi/n}`, of the paper, and its real variant
`n^{-1/2} (cos(2πjk/n) + sin(2πjk/n))`, which gives real valued orthonormal functions.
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

theorem fourierMatrix_mul_conjTranspose (n : ℕ) : fourierMatrix n * (fourierMatrix n)ᴴ = 1 := by
  sorry

theorem norm_fourierMatrix (n : ℕ) (j k : Fin n) : ‖fourierMatrix n j k‖ = 1 / √n := by
  sorry

theorem hartleyMatrix_mul_conjTranspose (n : ℕ) : hartleyMatrix n * (hartleyMatrix n)ᴴ = 1 := by
  sorry

theorem norm_hartleyMatrix_le (n : ℕ) (j k : Fin n) : ‖hartleyMatrix n j k‖ ≤ 2 / √n := by
  sorry

end UBP
