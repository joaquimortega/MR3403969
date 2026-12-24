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

The facts on positive operators of a real or complex Hilbert space used for Theorem 2.12 of
J. Marzo, J. Ortega-Cerdà, *Uniformly bounded orthonormal polynomials on the sphere*: a coercive
self-adjoint operator is positive and invertible, a positive invertible operator `A` is coercive
with constant `‖A⁻¹‖⁻¹`, and it has a unique positive inverse square root (the continuous functional
calculus).
-/

@[expose] public noncomputable section

namespace UBP

variable {𝕜 : Type*} [RCLike 𝕜]

attribute [local instance] ContinuousLinearMap.realAlgebra ContinuousLinearMap.realIsScalarTower

/-- A left inverse of a self-adjoint element is self-adjoint. -/
theorem isSelfAdjoint_of_mul_eq_one {M : Type*} [Monoid M] [StarMul M] {a b : M}
    (ha : IsSelfAdjoint a) (h : b * a = 1) : IsSelfAdjoint b := by
  have h' : a * star b = 1 := by
    have := congrArg star h
    rwa [star_mul, star_one, ha.star_eq] at this
  exact (left_inv_eq_right_inv h h').symm

/-- A left inverse of a self-adjoint element is a right inverse. -/
theorem mul_eq_one_symm_of_isSelfAdjoint {M : Type*} [Monoid M] [StarMul M] {a b : M}
    (ha : IsSelfAdjoint a) (h : b * a = 1) : a * b = 1 := by
  have := congrArg star h
  rwa [star_mul, star_one, ha.star_eq, (isSelfAdjoint_of_mul_eq_one ha h).star_eq] at this

/-- A self-adjoint operator with `c ‖f‖² ≤ re ⟪A f, f⟫`, `c > 0`, is positive and invertible, and
`‖A⁻¹‖ ≤ c⁻¹`. -/
theorem isPositive_and_exists_inverse_of_coercive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {A : H →L[𝕜] H} (hA : IsSelfAdjoint A) {c : ℝ}
    (hc : 0 < c) (hco : ∀ f, c * ‖f‖ ^ 2 ≤ RCLike.re (inner 𝕜 (A f) f)) :
    A.IsPositive ∧ ∃ A' : H →L[𝕜] H, A * A' = 1 ∧ A' * A = 1 ∧ ‖A'‖ ≤ c⁻¹ := by
  have hpos : A.IsPositive := by
    rw [ContinuousLinearMap.isPositive_def]
    refine ⟨hA.isSymmetric, fun f ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply]
    exact (mul_nonneg hc.le (sq_nonneg _)).trans (hco f)
  obtain ⟨u, hu⟩ : IsUnit A := by
    refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map A (c := ⟨c, hc.le⟩) hc
      fun f ↦ ?_
    rw [mul_comm]
    exact (hco f).trans (RCLike.re_le_norm _)
  have h1 : A * (↑u⁻¹ : H →L[𝕜] H) = 1 := by rw [← hu, Units.mul_inv]
  have h2 : (↑u⁻¹ : H →L[𝕜] H) * A = 1 := by rw [← hu, Units.inv_mul]
  refine ⟨hpos, ↑u⁻¹, h1, h2, ?_⟩
  set A' : H →L[𝕜] H := ↑u⁻¹
  refine A'.opNorm_le_bound (inv_nonneg.2 hc.le) fun g ↦ ?_
  have hg : A (A' g) = g := by
    change (A * A') g = g
    rw [h1]; rfl
  have h := (hco (A' g)).trans ((RCLike.re_le_norm _).trans (norm_inner_le_norm _ _))
  rw [hg] at h
  rcases (norm_nonneg (A' g)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · rw [inv_mul_eq_div, le_div_iff₀ hc]
    refine le_of_mul_le_mul_right ?_ h0
    calc ‖A' g‖ * c * ‖A' g‖ = c * ‖A' g‖ ^ 2 := by ring
      _ ≤ ‖g‖ * ‖A' g‖ := h

/-- A positive invertible operator has a unique positive inverse square root. -/
theorem existsUnique_invSqrt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {A A' : H →L[𝕜] H} (hA : A.IsPositive) (h2 : A' * A = 1) :
    ∃! T : H →L[𝕜] H, T.IsPositive ∧ T * T * A = 1 := by
  have h1 : A * A' = 1 := mul_eq_one_symm_of_isSelfAdjoint hA.isSelfAdjoint h2
  have hA' : 0 ≤ A' := by
    have := star_left_conjugate_nonneg ((ContinuousLinearMap.nonneg_iff_isPositive).2 hA) A'
    rwa [(isSelfAdjoint_of_mul_eq_one hA.isSelfAdjoint h2).star_eq, h2, one_mul] at this
  refine ⟨CFC.sqrt A', ⟨(ContinuousLinearMap.nonneg_iff_isPositive).1 (CFC.sqrt_nonneg _), ?_⟩, ?_⟩
  · rw [CFC.sqrt_mul_sqrt_self A' hA', h2]
  · rintro T ⟨hT, h⟩
    have : T * T = A' := left_inv_eq_right_inv h h1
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
  have hA' : star A' = A' := (isSelfAdjoint_of_mul_eq_one hA.isSelfAdjoint h2).star_eq
  have hAA' : A * A' = 1 := mul_eq_one_symm_of_isSelfAdjoint hA.isSelfAdjoint h2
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
