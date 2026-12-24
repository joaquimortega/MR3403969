/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BoundedPolynomials.Projective.Space
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Geometry.Manifold.Riemannian.Induced
public import TauCeti.LinearAlgebra.Projectivization.HermitianProjector

/-!
# The embedding of `ℂℙⁿ` by hermitian projectors

The map `[v] ↦ v v* / ‖v‖²` from `ℂℙⁿ` to the matrices, read in the Euclidean space of their
entries, is a smooth injective immersion, and it is equivariant for the unitary group, which acts on
the matrices by linear isometries.

## Implementation notes

The isometry `A ↦ U A U*` is obtained as the action of the unitary matrix `U ⊗ₖ Ū`
(SIMPLIFICATION).
-/

@[expose] public noncomputable section

open Matrix FM
open scoped ContDiff Manifold LinearAlgebra.Projectivization Kronecker

namespace UBP

variable {n : ℕ}

/-- The action of a unitary matrix on the Euclidean space, in coordinates. -/
theorem toLinearIsometryEquiv_eq_toLp_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix.unitaryGroup ι ℂ) (v : EuclideanSpace ℂ ι) :
    Matrix.UnitaryGroup.toLinearIsometryEquiv A v =
      WithLp.toLp 2 ((A : Matrix ι ι ℂ).mulVec (WithLp.ofLp v)) := by
  rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]

/-- The entries of the hermitian projector on the line `x`. -/
def projectorEmbedding (n : ℕ) (x : CPn n) : EuclideanSpace ℂ (Fin (n + 1) × Fin (n + 1)) :=
  WithLp.toLp 2 fun p ↦ Projectivization.hermitianProjector x p.1 p.2

/-- The embedding by projectors is smooth. -/
theorem contMDiff_projectorEmbedding (n : ℕ) :
    ContMDiff 𝓘(ℝ, Cn n) 𝓘(ℝ, EuclideanSpace ℂ (Fin (n + 1) × Fin (n + 1))) ∞
      (projectorEmbedding n) := by
  intro x
  obtain ⟨i, hi⟩ := Projectivization.exists_mem_affineOpen x
  refine (contMDiffOn_of_mk (i := i) (g := fun v ↦ WithLp.toLp 2 fun p ↦
    TauCeti.rankOneHermitianProjector v p.1 p.2) ?_
    fun v hv _ ↦ by simp [projectorEmbedding]).contMDiffAt
      ((Projectivization.isOpen_affineOpen i).mem_nhds hi)
  have hc (k : Fin (n + 1)) : ContDiff ℝ ∞ fun v : Fin (n + 1) → ℂ ↦ v k :=
    (ContinuousLinearMap.proj k : (Fin (n + 1) → ℂ) →L[ℝ] ℂ).contDiff
  have hs (k : Fin (n + 1)) : ContDiff ℝ ∞ fun v : Fin (n + 1) → ℂ ↦ star (v k) :=
    Complex.conjCLE.contDiff.comp (hc k)
  refine (PiLp.contDiff_toLp (𝕜 := ℝ) (p := 2)
    (E := fun _ : Fin (n + 1) × Fin (n + 1) ↦ ℂ)).comp_contDiffOn (contDiffOn_pi.2 fun p ↦ ?_)
  simp only [TauCeti.rankOneHermitianProjector_apply, div_eq_mul_inv]
  refine ((hc _).mul (hs _)).contDiffOn.mul (ContDiffOn.inv
    (ContDiff.sum fun k _ ↦ (hs k).mul (hc k)).contDiffOn fun v hv h0 ↦ hv ?_)
  have h1 : ∑ k, (‖v k‖ ^ 2 : ℝ) = 0 := by
    have : ((∑ k, (‖v k‖ ^ 2 : ℝ) : ℝ) : ℂ) = 0 := by
      rw [← h0]
      simp [dotProduct, Complex.conj_mul']
    exact_mod_cast this
  simpa using (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg ‖v k‖).1 h1 i
    (Finset.mem_univ i)

/-- The embedding by projectors is injective. -/
theorem injective_projectorEmbedding (n : ℕ) : Function.Injective (projectorEmbedding n) :=
  fun _ _ h ↦ Projectivization.hermitianProjector_injective
    (Matrix.ext fun a b ↦ congrArg (fun w ↦ w (a, b)) h)

/-- The embedding by projectors is an immersion. -/
theorem injective_mvfderiv_projectorEmbedding (n : ℕ) (x : CPn n) :
    Function.Injective (mvfderiv 𝓘(ℝ, Cn n) (projectorEmbedding n) x) := by
  set i := (Projectivization.exists_mem_affineOpen x).choose
  have hxi : x ∈ Projectivization.affineOpen i :=
    (Projectivization.exists_mem_affineOpen x).choose_spec
  have hx : Projectivization.hermitianProjector x i i ≠ 0 :=
    mt Projectivization.hermitianProjector_apply_self_eq_zero_iff.1 (not_not.2 hxi)
  -- `ψ` recovers the chart `i` from the projector
  let ψ : EuclideanSpace ℂ (Fin (n + 1) × Fin (n + 1)) → Cn n := fun a ↦
    WithLp.toLp 2 fun k ↦ a (i.succAbove k, i) / a (i, i)
  have hψ : ContDiffAt ℝ 1 ψ (projectorEmbedding n x) := by
    refine (PiLp.contDiff_toLp (𝕜 := ℝ) (p := 2) (E := fun _ : Fin n ↦ ℂ)).contDiffAt.comp _
      (contDiffAt_pi.2 fun k ↦ ?_)
    have hc (q : Fin (n + 1) × Fin (n + 1)) :
        ContDiff ℝ 1 fun a : EuclideanSpace ℂ (Fin (n + 1) × Fin (n + 1)) ↦ a q :=
      ((EuclideanSpace.proj q : EuclideanSpace ℂ (Fin (n + 1) × Fin (n + 1)) →L[ℂ] ℂ)
        |>.restrictScalars ℝ).contDiff
    simp only [div_eq_mul_inv]
    exact (hc _).contDiffAt.mul ((hc _).contDiffAt.inv hx)
  have heq : ψ ∘ projectorEmbedding n = affineChartCn i := by
    funext p
    ext k
    simp [affineChartCn, Projectivization.affineChart_eq_hermitianProjector_div, ψ,
      projectorEmbedding]
  have h1 : MDifferentiableAt 𝓘(ℝ, Cn n) 𝓘(ℝ, EuclideanSpace ℂ (Fin (n + 1) × Fin (n + 1)))
      (projectorEmbedding n) x :=
    (contMDiff_projectorEmbedding n x).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℂ (Fin (n + 1) × Fin (n + 1))) 𝓘(ℝ, Cn n)
      ψ (projectorEmbedding n x) := (hψ.differentiableAt one_ne_zero).mdifferentiableAt
  have h3 := mfderiv_comp x h2 h1
  rw [heq] at h3
  have h4 : Function.Injective (mfderiv 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) (affineChartCn i) x) :=
    (mdifferentiable_chart (I := 𝓘(ℝ, Cn n)) x).mfderiv_injective (mem_chart_source _ x)
  rw [h3] at h4
  exact TauCeti.injective_mvfderiv_iff.2 (Function.Injective.of_comp h4)

/-- The action of a unitary matrix on `ℂℙⁿ` is induced by a linear isometry of the matrices. -/
theorem exists_linearIsometryEquiv_projectorEmbedding
    (B : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
    ∃ A : EuclideanSpace ℂ (Fin (n + 1) × Fin (n + 1)) ≃ₗᵢ[ℝ]
        EuclideanSpace ℂ (Fin (n + 1) × Fin (n + 1)),
      ∀ x, projectorEmbedding n (B • x) = A (projectorEmbedding n x) := by
  have hB : (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).map star ∈
      Matrix.unitaryGroup (Fin (n + 1)) ℂ := Matrix.map_star_mem_unitaryGroup_iff.2 B.property
  let K : Matrix.unitaryGroup (Fin (n + 1) × Fin (n + 1)) ℂ :=
    ⟨(B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ⊗ₖ
      (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).map star,
      Matrix.kronecker_mem_unitary B.property hB⟩
  let L := Matrix.UnitaryGroup.toLinearIsometryEquiv K
  refine ⟨⟨L.toLinearEquiv.restrictScalars ℝ, L.norm_map⟩, fun x ↦ ?_⟩
  change _ = L (projectorEmbedding n x)
  rw [toLinearIsometryEquiv_eq_toLp_mulVec]
  induction x using Projectivization.ind with
  | h v hv =>
    ext p
    have h : Projectivization.hermitianProjector (B • Projectivization.mk ℂ v hv) =
        (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *
          TauCeti.rankOneHermitianProjector v *
          star (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
      rw [Projectivization.smul_mk, Projectivization.hermitianProjector_mk]
      exact TauCeti.rankOneHermitianProjector_unitary_mulVec B.property v
    simp only [projectorEmbedding]
    rw [h, Projectivization.hermitianProjector_mk]
    simp only [K, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.map_apply, Matrix.star_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end UBP
