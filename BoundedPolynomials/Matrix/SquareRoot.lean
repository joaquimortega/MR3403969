/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RealAlgebra

/-!
# The inverse square root of a positive invertible operator

With the continuous functional calculus of the operators of a real or complex Hilbert space.
-/

@[expose] public noncomputable section

namespace UBP

variable {𝕜 : Type*} [RCLike 𝕜]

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

/-- A positive invertible operator with `‖A⁻¹‖ ≤ κ` satisfies `⟪Ax, x⟫ ≥ κ⁻¹ ‖x‖²`. -/
theorem norm_sq_le_mul_re_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {A A' : H →L[𝕜] H} (hA : A.IsPositive) (h2 : A' * A = 1) {κ : ℝ}
    (hκ : ‖A'‖ ≤ κ) (x : H) : ‖x‖ ^ 2 ≤ κ * RCLike.re (inner 𝕜 (A x) x) := by
  have hA0 : 0 ≤ A := (ContinuousLinearMap.nonneg_iff_isPositive).2 hA
  set S := CFC.sqrt A
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA0
  have hS : star S = S := ((ContinuousLinearMap.nonneg_iff_isPositive).1
    (CFC.sqrt_nonneg _)).isSelfAdjoint
  have hSx : ‖S x‖ ^ 2 = RCLike.re (inner 𝕜 (A x) x) := by
    have h : inner 𝕜 (S x) (S x) = inner 𝕜 (S (S x)) x := by
      have := ContinuousLinearMap.adjoint_inner_left S x (S x)
      rw [← ContinuousLinearMap.star_eq_adjoint, hS] at this
      exact this.symm
    rw [← hSS, @norm_sq_eq_re_inner 𝕜, h]
    rfl
  have hA' : star A' = A' := by
    have h1 : A * star A' = 1 := by
      have := congrArg star h2
      rwa [star_mul, star_one, (show star A = A from hA.isSelfAdjoint)] at this
    exact (left_inv_eq_right_inv h2 h1).symm
  have hAA' : A * A' = 1 := by
    have := congrArg star h2
    rwa [star_mul, star_one, (show star A = A from hA.isSelfAdjoint), hA'] at this
  have hT : ‖A' * S‖ * ‖A' * S‖ = ‖A'‖ := by
    rw [← CStarRing.norm_self_mul_star, star_mul, hS, hA', mul_assoc, ← mul_assoc S, hSS,
      hAA', mul_one]
  have hx : x = (A' * S) (S x) := by
    change x = A' (S (S x))
    have : (A' * (S * S)) x = x := by rw [hSS, h2]; rfl
    exact this.symm
  have h : ‖x‖ ≤ ‖A' * S‖ * ‖S x‖ := by
    conv_lhs => rw [hx]
    exact (A' * S).le_opNorm _
  calc ‖x‖ ^ 2 ≤ (‖A' * S‖ * ‖S x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = ‖A'‖ * ‖S x‖ ^ 2 := by rw [mul_pow, sq ‖A' * S‖, hT]
    _ ≤ κ * RCLike.re (inner 𝕜 (A x) x) := by
      rw [← hSx]; exact mul_le_mul_of_nonneg_right hκ (sq_nonneg _)

end UBP
