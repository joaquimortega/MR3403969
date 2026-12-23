/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BoundedPolynomials.Matrix.Decay
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.RingTheory.Binomial
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RealAlgebra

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
  have h := TauCeti.Ring.add_multichoose_eq (R := ℚ) (r := 2⁻¹) (s := 2⁻¹) n (Commute.all _ _)
  rw [show (2⁻¹ : ℚ) + 2⁻¹ = 1 by norm_num, Ring.multichoose_one] at h
  simp only [TauCeti.Ring.multichoose_inv_two] at h
  have h2 : ((∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      p.1.centralBinom * p.2.centralBinom : ℕ) : ℚ) = 4 ^ n := by
    have : (4 : ℚ) ^ n * 1 = 4 ^ n * _ := congrArg (4 ^ n * ·) h
    rw [mul_one] at this
    rw [this, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, pow_add]
    field_simp
  exact_mod_cast h2

section SquareRoot

attribute [local instance] ContinuousLinearMap.realAlgebra ContinuousLinearMap.realIsScalarTower

/-- A positive invertible operator has a unique positive inverse square root. -/
theorem existsUnique_invSqrt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {A A' : H →L[𝕜] H} (hA : A.IsPositive) (h1 : A * A' = 1) (h2 : A' * A = 1) :
    ∃! T : H →L[𝕜] H, T.IsPositive ∧ T * T * A = 1 := by
  have hs : star A' = A' := by
    have h3 := congrArg star h1
    rw [star_mul, star_one, (show star A = A from hA.isSelfAdjoint)] at h3
    calc star A' = star A' * (A * A') := by rw [h1, mul_one]
      _ = A' := by rw [← mul_assoc, h3, one_mul]
  have hA' : 0 ≤ A' := by
    have := star_left_conjugate_nonneg ((ContinuousLinearMap.nonneg_iff_isPositive).2 hA) A'
    rwa [hs, h2, one_mul] at this
  refine ⟨CFC.sqrt A', ⟨(ContinuousLinearMap.nonneg_iff_isPositive).1 (CFC.sqrt_nonneg _), ?_⟩, ?_⟩
  · rw [CFC.sqrt_mul_sqrt_self A' hA', h2]
  · rintro T ⟨hT, h⟩
    have : T * T = A' := by
      calc T * T = T * T * (A * A') := by rw [h1, mul_one]
        _ = A' := by rw [← mul_assoc, h, one_mul]
    exact (CFC.sqrt_unique this ((ContinuousLinearMap.nonneg_iff_isPositive).2 hT)).symm

end SquareRoot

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

/-- **Theorem 2.12 (Jaffard).** The inverse of a matrix with decay, and its inverse square root if
it is positive definite, have the same decay and are bounded in `ℓᵖ` for `1 ≤ p ≤ ∞`. The constant
depends only on `N`, `α`, `B`, `C` and the norm `κ` of the inverse in `ℓ²`. -/
theorem theorem2_12 {N α : ℝ} (hN : 0 < N) (hα : N < α) (B C κ : ℝ) :
    ∃ K : ℝ, ∀ (X : Type u) [PseudoMetricSpace X], DecaySummable X N B →
      ∀ A A' : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜), HasDecay (entry A) α C →
        A * A' = 1 → A' * A = 1 → ‖A'‖ ≤ κ →
          HasDecay (entry A') α K ∧ IsLpBounded (entry A') K ∧
          (A.IsPositive → ∃ T : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜), T.IsPositive ∧ T * T = A' ∧
            HasDecay (entry T) α K ∧ IsLpBounded (entry T) K) := by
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
