/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Coordinates
public import BeurlingLandau.Manifold.Setup

/-!
# The definitions in coordinates agree with those of Tau Ceti

The Laplacian, the volume and the space `E_L` of `BeurlingLandau.Coordinates` are the Laplacian
`div grad`, the Riemannian volume and `BL.bandlimited`.

## Implementation notes

The proof of `laplacian_eq` uses the divergence form of the Laplacian in a chart,
`BL.sum_fderiv_chartVolumeDensity_mul_chartInvGramMatrix`.
-/

@[expose] public section

open MeasureTheory Module Filter Bundle TauCeti TauCeti.Manifold Riemannian.Tensor
open scoped ContDiff ENNReal Topology Manifold InnerProductSpace

namespace BL

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The matrix of the metric is the Gram matrix of the chart. -/
theorem metricMatrix_eq (α : M) {y : E} (hy : y ∈ (extChartAt I α).target) :
    metricMatrix I α y = chartGramMatrix (I := I) α ((extChartAt I α).symm y) := by
  ext i j
  have h (k) : coordVector I α k y =
      chartLocalFrame (I := I) α k ((extChartAt I α).symm y) := by
    have := mfderivWithin_extChartAt_symm_finBasis_reindex_eq_chartLocalFrame (I := I)
      (Equiv.refl _) α hy k
    rw [I.range_eq_univ, mfderivWithin_univ, Basis.reindex_apply] at this
    exact this
  rw [chartGramMatrix_apply]
  simp only [metricMatrix, Matrix.of_apply, h]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The density in coordinates is the density of the Riemannian volume. -/
theorem density_eq (α : M) {y : E} (hy : y ∈ (extChartAt I α).target) :
    density I α y = chartVolumeDensity (I := I) α ((extChartAt I α).symm y) := by
  rw [density, metricMatrix_eq α hy, chartVolumeDensity_def]

/-- The Laplacian in coordinates is `div grad` on smooth functions. -/
theorem laplacian_eq {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    laplacian I f x = laplaceBeltrami I f x := by
  have h2 : (2 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.2 le_top
  have hz : extChartAt I x x ∈ (extChartAt I x).target := mem_extChartAt_target x
  have hterm (i j) : (fun w ↦ density I x w * (metricMatrix I x w)⁻¹ i j *
      fderiv ℝ (f ∘ (extChartAt I x).symm) w (finBasis ℝ E j)) =ᶠ[𝓝 (extChartAt I x x)]
      fun w ↦ chartVolumeDensity (I := I) x ((extChartAt I x).symm w) *
        chartInvGramMatrix (I := I) x ((extChartAt I x).symm w) i j *
        fderiv ℝ (f ∘ (extChartAt I x).symm) w (finBasis ℝ E j) := by
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds hz] with w hw
    rw [density_eq x hw, metricMatrix_eq x hw, ← chartInvGramMatrix_def]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦
    Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ ↦
      congrArg (fun T : E →L[ℝ] ℝ ↦ T (finBasis ℝ E i)) (hterm i j).fderiv_eq
  have hρ0 : chartVolumeDensity (I := I) x ((extChartAt I x).symm (extChartAt I x x)) ≠ 0 :=
    (chartVolumeDensity_pos (I := I) x (extChartAt_symm_mem_baseSet x hz)).ne'
  rw [laplacian, density_eq x hz, hsum,
    sum_fderiv_chartVolumeDensity_mul_chartInvGramMatrix x hz (hf.of_le h2 _),
    inv_mul_cancel_left₀ hρ0, extChartAt_to_inv x]

variable (I M) in
/-- The space `E_L` defined in coordinates is `bandlimited I M L`. -/
theorem eigenspaces_eq : eigenspaces I M = bandlimited I M := by
  funext L
  unfold eigenspaces bandlimited
  congr 1
  ext u
  refine and_congr_right fun hu ↦ ?_
  simp only [laplacian_eq hu]

/-- The Riemannian volume is the only measure with `dV = |g|^{1/2} dx` in each chart. -/
theorem isVolume_iff [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} : IsVolume I μ ↔ μ = riemannianVolume I M := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hdens (α : M) (s : Set M) (hs : MeasurableSet s) (hsub : s ⊆ (chartAt H α).source) :
      ∫⁻ y in extChartAt I α '' s, ENNReal.ofReal (density I α y) ∂(finBasis ℝ E).addHaar =
        riemannianVolume I M s := by
    rw [riemannianVolume_apply_eq_setLIntegral_of_subset hsub hs]
    rw [← extChartAt_source (I := I)] at hsub
    have himage : extChartAt I α '' s =
        (extChartAt I α).target ∩ (extChartAt I α).symm ⁻¹' s := by
      rw [(extChartAt I α).image_eq_target_inter_inv_preimage hsub]
    have hmeas : MeasurableSet (extChartAt I α '' s) := by
      have : (extChartAt I α).source.domRestrict (extChartAt I α) '' (Subtype.val ⁻¹' s) =
          extChartAt I α '' s := by
        rw [Set.domRestrict_eq, Set.image_comp, Subtype.image_preimage_coe,
          Set.inter_eq_right.2 hsub]
      rw [← this]
      exact (measurableEmbedding_extChartAt_restrict α).measurableSet_image.2
        (measurable_subtypeVal hs)
    refine setLIntegral_congr_fun hmeas fun y hy ↦ ?_
    rw [himage] at hy
    rw [density_eq α hy.1]
  constructor
  · intro h
    rw [eq_riemannianVolume_iff]
    intro α
    ext s hs
    have hs' : MeasurableSet (s ∩ (chartAt H α).source) :=
      hs.inter (chartAt H α).open_source.measurableSet
    rw [Measure.restrict_apply hs, ← riemannianVolume_restrict_source, Measure.restrict_apply hs,
      h α _ hs' Set.inter_subset_right, hdens α _ hs' Set.inter_subset_right]
  · rintro rfl α s hs hsub
    exact (hdens α s hs hsub).symm

end BL
