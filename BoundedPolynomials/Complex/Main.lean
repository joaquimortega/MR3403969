/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BoundedPolynomials.Complex.Abstract
public import FeketeManifolds.Geometry.Positive
public import FeketeManifolds.Geometry.Regular
public import FeketeManifolds.Geometry.Volume
public import FeketeManifolds.Model.Bergman
public import TauCeti.Geometry.Manifold.Riemannian.Distance

/-!
# Theorem 2.1

Theorem 2.1 of J. Marzo, J. Ortega-Cerdà, *Uniformly bounded orthonormal polynomials on the
sphere*. `X` is a compact connected complex manifold of dimension `n ≥ 1` with a smooth Riemannian
metric, `V` its volume, and `L` a positive holomorphic line bundle. It is not needed that the
metric is Kähler, nor that it is related to the curvature of `L`. The sections of the powers of `L`
form a system with the estimates of the Bergman kernel (Berndtsson), to which
`exists_bounded_orthonormal_sections` applies.

## Implementation notes

There is no distance in the statement: the proof uses the Riemannian distance
(`TauCeti.MetricSpace.ofRiemannianMetric`). NOTEBOOK: in Theorem 2.1 of the paper the metric need
not be Kähler nor related to the curvature of the bundle, `X` is taken connected and `n ≥ 1`, and
`k = 0` is allowed.
-/

@[expose] public noncomputable section

open MeasureTheory Module Bundle FM
open scoped ContDiff Manifold

namespace UBP

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace (Cn n) X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [MeasurableSpace X] [BorelSpace X] {V : Measure X}

/-- **Theorem 2.1.** A positive line bundle over a compact connected complex manifold has, for every
`k`, uniformly bounded orthonormal sections of `L ^ k` spanning a proportion `1 - ε` of them. -/
theorem theorem2_1 (hn : 1 ≤ n) (hV : FM.IsVolume n V) {L : HermitianLineBundle n X}
    (hL : L.IsPositive) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ k : ℕ, ∃ (r : ℕ) (s : Fin r → (L.pow k).ι → X → ℂ),
      (∀ i, s i ∈ (L.pow k).sections) ∧ IsOrthonormal V (fun i ↦ (L.pow k).val (s i)) ∧
      (1 - ε) * finrank ℂ (L.pow k).sections ≤ r ∧ ∀ i x, ‖(L.pow k).val (s i) x‖ ≤ C := by
  have : IsContinuousRiemannianBundle (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  have : IsManifold 𝓘(ℝ, Cn n) 1 X := .of_le (n := ∞) (by simp)
  let _ : MetricSpace X :=
    TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, Cn n) X
  have := hV.isFiniteMeasure
  have := hV.isOpenPosMeasure
  have hVB := hV.volumeBounds hn
  have hS := L.isRegular hV
  obtain ⟨𝓜, -, hPk, -, -⟩ := hL.exists_localModel hV
  have hP := 𝓜.isPositive hPk (hL.kernel_decay hV)
  obtain ⟨C, h⟩ := exists_bounded_orthonormal_sections hVB hS hP hε
  refine ⟨C, fun k ↦ ?_⟩
  obtain ⟨r, s, hs, ho, hr, hb⟩ := h k
  choose t ht hts using hs
  have hts' : ∀ i, (L.pow k).val (t i) = s i := hts
  have hinj : Function.Injective ((L.pow k).valₗ.domRestrict (L.pow k).sections) := fun s t h ↦
    Subtype.ext ((L.pow k).injOn_val s.property t.property h)
  have hf : finrank ℂ (L.system.H k) = finrank ℂ (L.pow k).sections :=
    ((LinearEquiv.ofInjective _ hinj).trans
    (LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict _ _))).finrank_eq.symm
  refine ⟨r, t, ht, ?_, hf ▸ hr, fun i x ↦ by rw [hts']; exact hb i x⟩
  simp only [hts']; exact ho

end UBP
