/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BoundedPolynomials.Matrix.Decay

/-!
# Jaffard's theorem (Theorem 2.12)

If a matrix with decay `(1 + d)^{-α}` is invertible in `ℓ²`, its inverse has the same decay, and so
has the inverse square root if the matrix is positive. The constants depend also on the norm of
the inverse; the printed statement omits this dependence (NOTEBOOK.md).
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ComplexConjugate lp ComplexOrder

namespace UBP

universe u

variable {𝕜 : Type*} [RCLike 𝕜]

/-- `∑_{i + j = n} C(2i, i) C(2j, j) = 4ⁿ`. -/
theorem sum_centralBinom_mul (n : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, p.1.centralBinom * p.2.centralBinom = 4 ^ n := by
  sorry

/-- A positive invertible operator has a unique positive inverse square root. -/
theorem existsUnique_invSqrt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {A A' : H →L[𝕜] H} (hA : A.IsPositive) (h1 : A * A' = 1) (h2 : A' * A = 1) :
    ∃! T : H →L[𝕜] H, T.IsPositive ∧ T * T * A = 1 := by
  sorry

/-- **Theorem 2.12**, the inverse square root of a positive matrix. -/
theorem exists_hasDecay_invSqrt {N α : ℝ} (hN : 0 < N) (hα : N < α) (B C κ : ℝ) :
    ∃ K : ℝ, ∀ (X : Type u) [PseudoMetricSpace X], DecaySummable X N B →
      ∀ A T : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜), A.IsPositive → HasDecay (entry A) α C →
        T.IsPositive → T * T * A = 1 → ‖T * T‖ ≤ κ → HasDecay (entry T) α K := by
  sorry

/-- **Theorem 2.12**, the inverse matrix. -/
theorem exists_hasDecay_inverse {N α : ℝ} (hN : 0 < N) (hα : N < α) (B C κ : ℝ) :
    ∃ K : ℝ, ∀ (X : Type u) [PseudoMetricSpace X], DecaySummable X N B →
      ∀ A A' : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜), HasDecay (entry A) α C →
        A * A' = 1 → A' * A = 1 → ‖A'‖ ≤ κ → HasDecay (entry A') α K := by
  sorry

/-- The inverse square root of a finite Gram matrix `G ≥ c`, with decay. -/
theorem exists_matrix_invSqrt {N α : ℝ} (hN : 0 < N) (hα : N < α) (B C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, ∀ (n : ℕ) [PseudoMetricSpace (Fin n)], DecaySummable (Fin n) N B →
      ∀ G : Matrix (Fin n) (Fin n) 𝕜, G.IsHermitian →
        (∀ a : Fin n → 𝕜, c * ∑ j, ‖a j‖ ^ 2 ≤ RCLike.re (star a ⬝ᵥ G.mulVec a)) →
        HasDecay (fun i j ↦ G i j) α C →
          ∃ T : Matrix (Fin n) (Fin n) 𝕜, T.IsHermitian ∧ T * G * T = 1 ∧
            HasDecay (fun i j ↦ T i j) α K := by
  sorry

end UBP
