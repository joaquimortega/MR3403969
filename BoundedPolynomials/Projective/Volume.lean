/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BoundedPolynomials.Projective.Embedding
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Hausdorff
public import TauCeti.Topology.ComplexProjectiveSpace.Homogeneous
import all FeketeManifolds.Geometry.Volume

/-!
# The Fubini–Study volume of `ℂℙⁿ`

The metric is induced by the embedding of `ℂℙⁿ` in the hermitian matrices by projectors. Its volume
is invariant under the unitary group, hence it is a multiple of the image of the surface measure of
the sphere by the Hopf map.

## Implementation notes

* `eq_of_unitary_invariant` uses Fubini on `U(n+1) × ℂℙⁿ` and the Haar measure of `U(n+1)`,
  without integrals of continuous functions (SIMPLIFICATION).
* In `exists_metric` the identification of `FM.IsVolume` with the Riemannian volume is
  `FM.isVolume_iff`, which is private in the vendored file and is reached with `import all`.
  Invariance of the surface measure is `LinearIsometryEquiv.map_toSphere`.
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

/-- A point of the unit sphere has a nonzero vector of coordinates. -/
theorem ofLp_sphere_ne_zero {m : ℕ} (v : CSph m) :
    WithLp.ofLp (v : EuclideanSpace ℂ (Fin m)) ≠ 0 :=
  (WithLp.ofLp_eq_zero _).not.2 (ne_zero_of_mem_sphere one_ne_zero v)

/-- The surface measure of the sphere is a probability measure. -/
instance isProbabilityMeasure_sphereMeasure (n : ℕ) :
    IsProbabilityMeasure (sphereMeasure (n + 1)) := by
  refine ⟨?_⟩
  have h : (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere Set.univ ≠ 0 := by
    rw [Measure.toSphere_apply_univ]
    simp [Module.finrank_pos.ne',
      (Metric.measure_ball_pos volume (0 : EuclideanSpace ℂ (Fin (n + 1))) one_pos).ne']
  unfold sphereMeasure
  rw [smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h (measure_ne_top _ _)

/-- The surface measure of the sphere is invariant under the unitary group. -/
theorem map_sphereMeasure_linearIsometryEquiv {m : ℕ}
    (U : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m)) :
    (sphereMeasure m).map (fun v ↦ ⟨U v, by simp⟩) = sphereMeasure m := by
  have hm : Measurable (fun v : CSph m ↦ (⟨U v, by simp⟩ : CSph m)) :=
    (U.continuous.comp continuous_subtypeVal).measurable.subtype_mk
  unfold sphereMeasure
  rw [Measure.map_smul _ hm.aemeasurable]
  congr 1
  let W : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin m) :=
    ⟨U.toLinearEquiv.restrictScalars ℝ, U.norm_map⟩
  have h := LinearIsometryEquiv.map_toSphere W volume
  rwa [W.measurePreserving.map_eq] at h

/-- The Hopf map `v ↦ [v]`. -/
def hopf (n : ℕ) (v : CSph (n + 1)) : CPn n :=
  .mk ℂ (WithLp.ofLp (v : EuclideanSpace ℂ (Fin (n + 1)))) (ofLp_sphere_ne_zero v)

/-- The Hopf map is continuous. -/
theorem continuous_hopf (n : ℕ) : Continuous (hopf n) := by
  unfold hopf
  exact continuous_quotient_mk'.comp
    (((PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal).subtype_mk _)

/-- The Hopf map is surjective. -/
theorem surjective_hopf (n : ℕ) : Function.Surjective (hopf n) := by
  intro x
  induction x using Projectivization.ind with
  | h v hv =>
    have hv' : WithLp.toLp 2 v ≠ 0 := (WithLp.toLp_eq_zero 2).not.2 hv
    refine ⟨⟨(‖WithLp.toLp 2 v‖⁻¹ : ℂ) • WithLp.toLp 2 v,
      mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hv')⟩, ?_⟩
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨_, rfl⟩

/-- The Hopf map is a quotient map. -/
theorem isQuotientMap_hopf (n : ℕ) : Topology.IsQuotientMap (hopf n) :=
  (continuous_hopf n).isClosedMap.isQuotientMap (continuous_hopf n) (surjective_hopf n)

instance (n : ℕ) : MeasurableSpace (CPn n) := borel _

instance (n : ℕ) : BorelSpace (CPn n) := ⟨rfl⟩

/-- The action of a unitary matrix on the unit sphere. -/
private def unitaryActSphere {n : ℕ} (A : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (v : CSph (n + 1)) : CSph (n + 1) :=
  ⟨Matrix.UnitaryGroup.toLinearIsometryEquiv A v, by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, ← mem_sphere_zero_iff_norm]
    exact v.property⟩

private theorem unitary_smul_hopf {n : ℕ} (A : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (v : CSph (n + 1)) : A • hopf n v = hopf n (unitaryActSphere A v) := by
  unfold hopf
  rw [Projectivization.smul_mk]
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨1, ?_⟩
  rw [one_smul]
  exact congrArg WithLp.ofLp (toLinearIsometryEquiv_eq_toLp_mulVec A v)

private theorem continuous_unitaryActSphere (n : ℕ) :
    Continuous fun p : Matrix.unitaryGroup (Fin (n + 1)) ℂ × CSph (n + 1) ↦
      unitaryActSphere p.1 p.2 := by
  refine Continuous.subtype_mk ?_ _
  simp only [toLinearIsometryEquiv_eq_toLp_mulVec]
  exact (PiLp.continuous_toLp 2 _).comp
    ((continuous_subtypeVal.comp continuous_fst).matrix_mulVec
      ((PiLp.continuous_ofLp 2 _).comp (continuous_subtypeVal.comp continuous_snd)))

instance (n : ℕ) : ContinuousSMul (Matrix.unitaryGroup (Fin (n + 1)) ℂ) (CPn n) where
  continuous_smul := by
    have hc : Continuous (Prod.map id (hopf n) :
        Matrix.unitaryGroup (Fin (n + 1)) ℂ × CSph (n + 1) → _) :=
      continuous_id.prodMap (continuous_hopf n)
    refine (hc.isClosedMap.isQuotientMap hc
      (Function.surjective_id.prodMap (surjective_hopf n))).continuous_iff.2 ?_
    exact ((continuous_hopf n).comp (continuous_unitaryActSphere n)).congr
      fun p ↦ (unitary_smul_hopf p.1 p.2).symm

instance (n : ℕ) : MulAction.IsPretransitive (Matrix.unitaryGroup (Fin (n + 1)) ℂ) (CPn n) where
  exists_smul_eq x y := by
    obtain ⟨v, rfl⟩ := surjective_hopf n x
    obtain ⟨w, rfl⟩ := surjective_hopf n y
    obtain ⟨A, hA⟩ := MulAction.exists_smul_eq (Matrix.unitaryGroup (Fin (n + 1)) ℂ)
      (TauCeti.ComplexProjectiveSpace.mk n v) (TauCeti.ComplexProjectiveSpace.mk n w)
    refine ⟨A, ?_⟩
    rw [TauCeti.ComplexProjectiveSpace.smul_mk,
      TauCeti.ComplexProjectiveSpace.mk_eq_mk_iff] at hA
    obtain ⟨c, hc⟩ := hA
    rw [unitary_smul_hopf]
    refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨c, ?_⟩
    have h := congrArg
      (fun z : CSph (n + 1) ↦ WithLp.ofLp (z : EuclideanSpace ℂ (Fin (n + 1)))) hc
    simpa [unitaryActSphere] using h

/-- A finite measure invariant under a transitive action is its mass times the image of a right
invariant probability measure of the group by an orbit map. -/
private theorem eq_measure_univ_smul_map {G X : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] [MulAction G X] [MeasurableSpace X] [MeasurableSMul₂ G X]
    [MulAction.IsPretransitive G X] (γ : Measure G) [IsProbabilityMeasure γ]
    [γ.IsMulRightInvariant] (ν : Measure X) [IsFiniteMeasure ν]
    (hν : ∀ g : G, ν.map (g • ·) = ν) (x : X) : ν = ν Set.univ • γ.map (· • x) := by
  have hmap : ∀ y : X, γ.map (· • y) = γ.map (· • x) := fun y ↦ by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
    have h : (fun h : G ↦ h • g • x) = (· • x) ∘ (· * g) :=
      funext fun h ↦ (mul_smul h g x).symm
    rw [h, ← Measure.map_map (measurable_smul_const x) (measurable_mul_const g),
      map_mul_right_eq_self]
  ext s hs
  set t := (fun p : G × X ↦ p.1 • p.2) ⁻¹' s
  have hm : MeasurableSet t := measurable_smul hs
  have h1 : ∀ g : G, ν (Prod.mk g ⁻¹' t) = ν s := fun g ↦ by
    conv_rhs => rw [← hν g, Measure.map_apply (measurable_const_smul g) hs]
    rfl
  have h2 : ∀ y : X, γ ((fun g ↦ (g, y)) ⁻¹' t) = γ.map (· • x) s := fun y ↦ by
    rw [← hmap y, Measure.map_apply (measurable_smul_const y) hs]
    rfl
  have h3 := (Measure.prod_apply (μ := γ) (ν := ν) hm).symm.trans
    (Measure.prod_apply_symm (μ := γ) (ν := ν) hm)
  simp only [h1, h2, lintegral_const, measure_univ, mul_one] at h3
  rw [h3, smul_apply, smul_eq_mul, mul_comm]

/-- Two finite measures of the same mass on `ℂℙⁿ` that are invariant under the unitary group are
equal. -/
theorem eq_of_unitary_invariant {n : ℕ} {ν ν' : Measure (CPn n)} [IsFiniteMeasure ν]
    [IsFiniteMeasure ν'] (hmass : ν Set.univ = ν' Set.univ)
    (h : ∀ U : EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1)),
      ∃ T : CPn n → CPn n, Continuous T ∧ (∀ v, T (hopf n v) = hopf n ⟨U v, by simp⟩) ∧
        ν.map T = ν ∧ ν'.map T = ν') : ν = ν' := by
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin (n + 1)) ℂ) := borel _
  have : BorelSpace (Matrix.unitaryGroup (Fin (n + 1)) ℂ) := ⟨rfl⟩
  have hinv : ∀ A : Matrix.unitaryGroup (Fin (n + 1)) ℂ,
      ν.map (A • ·) = ν ∧ ν'.map (A • ·) = ν' := fun A ↦ by
    obtain ⟨T, -, hT, h1, h2⟩ := h (Matrix.UnitaryGroup.toLinearIsometryEquiv A)
    have : T = (A • ·) := funext fun x ↦ by
      obtain ⟨v, rfl⟩ := surjective_hopf n x
      rw [hT, unitary_smul_hopf]
      rfl
    exact this ▸ ⟨h1, h2⟩
  let γ : Measure (Matrix.unitaryGroup (Fin (n + 1)) ℂ) := Measure.haarMeasure ⊤
  have hγ : IsProbabilityMeasure γ := ⟨by
    simpa using Measure.haarMeasure_self
      (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (Fin (n + 1)) ℂ)))⟩
  have hr : γ.IsMulRightInvariant := ⟨fun g ↦ by
    have : IsProbabilityMeasure (γ.map (· * g)) := ⟨by
      rw [Measure.map_apply (by fun_prop) .univ]
      simp⟩
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩
  let x : CPn n := hopf n ⟨EuclideanSpace.single 0 1, by simp⟩
  rw [eq_measure_univ_smul_map γ ν (fun A ↦ (hinv A).1) x,
    eq_measure_univ_smul_map γ ν' (fun A ↦ (hinv A).2) x, hmass]



/-- A measure whose image by an embedding is the restriction of a Hausdorff measure to the range is
invariant under the homeomorphisms induced by isometries of the ambient space. -/
private theorem map_eq_self_of_isometry_equivariant {X E : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Φ : X → E} (hΦ : MeasurableEmbedding Φ) {μ : Measure X}
    {d : ℕ} (hμ : μ.map Φ = (Measure.euclideanHausdorffMeasure d).restrict (Set.range Φ))
    (A : E ≃ₗᵢ[ℝ] E) (T : X ≃ₜ X) (hT : ∀ x, Φ (T x) = A (Φ x)) : μ.map T = μ := by
  have hc : Φ ∘ T = A ∘ Φ := funext hT
  have hr : A '' Set.range Φ = Set.range Φ := by
    rw [← Set.range_comp, ← hc, Set.range_comp, T.surjective.range_eq, Set.image_univ]
  have h : (μ.map T).map Φ = μ.map Φ := by
    rw [Measure.map_map hΦ.measurable T.continuous.measurable, hc,
      ← Measure.map_map A.continuous.measurable hΦ.measurable, hμ]
    ext s hs
    rw [Measure.map_apply A.continuous.measurable hs,
      Measure.restrict_apply (A.continuous.measurable hs), Measure.restrict_apply hs]
    conv_rhs => rw [← hr, ← Set.image_preimage_inter, A.isometry.euclideanHausdorffMeasure_image]
  rw [← hΦ.comap_map (μ.map T), h, hΦ.comap_map]

/-- There is a smooth Riemannian metric on `ℂℙⁿ` whose volume is a multiple of the image of the
surface measure of the sphere. -/
theorem exists_metric (n : ℕ) :
    ∃ (g : ContMDiffRiemannianMetric 𝓘(ℝ, Cn n) ∞ (Cn n)
        (fun x : CPn n ↦ TangentSpace 𝓘(ℝ, Cn n) x)) (c : ℝ), 0 < c ∧
      letI : RiemannianBundle (fun x : CPn n ↦ TangentSpace 𝓘(ℝ, Cn n) x) :=
        ⟨g.toRiemannianMetric⟩
      FM.IsVolume n (ENNReal.ofReal c • (sphereMeasure (n + 1)).map (hopf n)) := by
  have hsm := contMDiff_projectorEmbedding n
  have himm := injective_mvfderiv_projectorEmbedding n
  let g : ContMDiffRiemannianMetric 𝓘(ℝ, Cn n) ∞ (Cn n)
      (fun x : CPn n ↦ TangentSpace 𝓘(ℝ, Cn n) x) :=
    TauCeti.inducedRiemannianMetric (projectorEmbedding n) (by simpa using hsm) himm
  let _ : RiemannianBundle (fun x : CPn n ↦ TangentSpace 𝓘(ℝ, Cn n) x) :=
    ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle (Cn n) (fun x : CPn n ↦ TangentSpace 𝓘(ℝ, Cn n) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  have : IsManifold 𝓘(ℝ, Cn n) 1 (CPn n) := .of_le (n := ∞) (by simp)
  set ν := TauCeti.riemannianVolume 𝓘(ℝ, Cn n) (CPn n) with hν
  have hmap := TauCeti.map_riemannianVolume_eq_restrict_euclideanHausdorffMeasure_of_inner_mfderiv
    (I := 𝓘(ℝ, Cn n)) (injective_projectorEmbedding n) fun x v w ↦
      (TauCeti.inducedRiemannianMetric_inner (projectorEmbedding n) (by simpa using hsm)
        himm x v w).symm
  have hV : FM.IsVolume n ν := by
    let _ : MetricSpace (CPn n) := TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, Cn n) (CPn n)
    exact FM.isVolume_iff.2 hν
  have hemb : MeasurableEmbedding (projectorEmbedding n) :=
    (hsm.continuous.isClosedEmbedding (injective_projectorEmbedding n)).measurableEmbedding
  have hinv : ∀ B : Matrix.unitaryGroup (Fin (n + 1)) ℂ, ν.map (B • ·) = ν := fun B ↦ by
    obtain ⟨A, hA⟩ := exists_linearIsometryEquiv_projectorEmbedding B
    exact map_eq_self_of_isometry_equivariant hemb hmap A (Homeomorph.smul B) hA
  have hne : ν Set.univ ≠ 0 := (isOpen_univ.measure_pos ν Set.univ_nonempty).ne'
  have htop : ν Set.univ ≠ ⊤ := measure_ne_top _ _
  refine ⟨g, (ν Set.univ).toReal, ENNReal.toReal_pos hne htop, ?_⟩
  rw [ENNReal.ofReal_toReal htop]
  have : IsProbabilityMeasure ((sphereMeasure (n + 1)).map (hopf n)) := ⟨by
    rw [Measure.map_apply (continuous_hopf n).measurable .univ, Set.preimage_univ, measure_univ]⟩
  have : IsFiniteMeasure (ν Set.univ • (sphereMeasure (n + 1)).map (hopf n)) :=
    Measure.smul_finite _ htop
  rw [← eq_of_unitary_invariant (ν := ν)
    (ν' := ν Set.univ • (sphereMeasure (n + 1)).map (hopf n)) (by simp) fun U ↦ ?_]
  · exact hV
  set B := Matrix.UnitaryGroup.ofLinearIsometryEquiv U with hB
  have hcomm : (B • ·) ∘ hopf n =
      hopf n ∘ fun v : CSph (n + 1) ↦ (⟨U v, by simp⟩ : CSph (n + 1)) := funext fun v ↦ by
    change B • hopf n v = _
    rw [unitary_smul_hopf]
    exact congrArg (hopf n) (Subtype.ext (by simp [unitaryActSphere, hB]))
  refine ⟨(B • ·), continuous_const_smul _, congrFun hcomm, hinv _, ?_⟩
  have hm : Measurable (fun v : CSph (n + 1) ↦ (⟨U v, by simp⟩ : CSph (n + 1))) :=
    (U.continuous.comp continuous_subtypeVal).measurable.subtype_mk
  rw [Measure.map_smul _ (continuous_const_smul _).measurable.aemeasurable,
    Measure.map_map (continuous_const_smul _).measurable (continuous_hopf n).measurable, hcomm,
    ← Measure.map_map (continuous_hopf n).measurable hm, map_sphereMeasure_linearIsometryEquiv]

end UBP
