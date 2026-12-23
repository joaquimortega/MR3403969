/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BoundedPolynomials.Projective.Space
public import TauCeti.Geometry.Manifold.Riemannian.Induced
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Hausdorff
public import TauCeti.LinearAlgebra.Projectivization.HermitianProjector
public import TauCeti.Topology.ComplexProjectiveSpace.Homogeneous

/-!
# The Fubini–Study volume of `ℂℙⁿ`

The metric is induced by the embedding of `ℂℙⁿ` in the hermitian matrices by projectors. Its volume
is invariant under the unitary group, hence it is a multiple of the image of the surface measure of
the sphere by the Hopf map.
-/

@[expose] public noncomputable section

open Bundle FM MeasureTheory
open scoped ContDiff Manifold LinearAlgebra.Projectivization ENNReal

namespace UBP

/-- The unit sphere of `ℂᵐ`. -/
abbrev CSph (m : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1

/-- The surface measure of the unit sphere of `ℂᵐ`, with total mass `1`. -/
def sphereMeasure (m : ℕ) : Measure (CSph m) :=
  ((volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere Set.univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere

/-- The Hopf map `v ↦ [v]`. -/
def hopf (n : ℕ) (v : CSph (n + 1)) : CPn n :=
  .mk ℂ (WithLp.ofLp (v : EuclideanSpace ℂ (Fin (n + 1)))) (by
    sorry)

instance (n : ℕ) : MeasurableSpace (CPn n) := borel _

instance (n : ℕ) : BorelSpace (CPn n) := ⟨rfl⟩

/-- Two finite measures of the same mass on `ℂℙⁿ` that are invariant under the unitary group are
equal. -/
theorem eq_of_unitary_invariant {n : ℕ} {ν ν' : Measure (CPn n)} [IsFiniteMeasure ν]
    [IsFiniteMeasure ν'] (hmass : ν Set.univ = ν' Set.univ)
    (h : ∀ U : EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1)),
      ∃ T : CPn n → CPn n, Continuous T ∧ (∀ v, T (hopf n v) = hopf n ⟨U v, by simp⟩) ∧
        ν.map T = ν ∧ ν'.map T = ν') : ν = ν' := by
  sorry

/-- There is a smooth Riemannian metric on `ℂℙⁿ` whose volume is a multiple of the image of the
surface measure of the sphere. -/
theorem exists_metric (n : ℕ) :
    ∃ (g : ContMDiffRiemannianMetric 𝓘(ℝ, Cn n) ∞ (Cn n)
        (fun x : CPn n ↦ TangentSpace 𝓘(ℝ, Cn n) x)) (c : ℝ), 0 < c ∧
      letI : RiemannianBundle (fun x : CPn n ↦ TangentSpace 𝓘(ℝ, Cn n) x) :=
        ⟨g.toRiemannianMetric⟩
      FM.IsVolume n (ENNReal.ofReal c • (sphereMeasure (n + 1)).map (hopf n)) := by
  sorry

end UBP
