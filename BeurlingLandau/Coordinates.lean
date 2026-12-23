/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Defs

/-!
# The Laplacian and the volume of a Riemannian manifold in coordinates

The definitions of the introduction of the paper, with Mathlib only: the matrix `g_ij` of the metric
in a chart, the Laplacian `Δ f = |g|^{-1/2} ∑ ∂_i (|g|^{1/2} g^{ij} ∂_j f)`, the volume
`dV = |g|^{1/2} dx`, and the space `E_L`. In `BeurlingLandau.Manifold.Bridge` they are compared with
those of Tau Ceti, which are used in the proofs. The main theorems are stated with these definitions
in `BeurlingLandau.Final`.
-/

@[expose] public section

open MeasureTheory Module Bundle
open scoped ContDiff ENNReal Manifold

namespace BL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The coordinate vector `∂/∂x_i` of the chart at `α`, at the point with coordinates `y`. The
coordinates of `E` are those of the basis `Module.finBasis ℝ E`. -/
noncomputable def coordVector (α : M) (i : Fin (finrank ℝ E)) (y : E) :
    TangentSpace I ((extChartAt I α).symm y) :=
  mfderiv 𝓘(ℝ, E) I (extChartAt I α).symm y (finBasis ℝ E i)

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The matrix `(g_ij)` of the metric in the chart at `α`, at the point with coordinates `y`. -/
noncomputable def metricMatrix (α : M) (y : E) :
    Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ :=
  Matrix.of fun i j ↦ inner ℝ (coordVector I α i y) (coordVector I α j y)

/-- The density `|g|^{1/2}` in the chart at `α`. -/
noncomputable def density (α : M) (y : E) : ℝ := √(metricMatrix I α y).det

/-- `μ` is the Riemannian volume: `dV = |g|^{1/2} dx` in each chart. -/
def IsVolume [MeasurableSpace M] (μ : Measure M) : Prop :=
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  ∀ (α : M) (s : Set M), MeasurableSet s → s ⊆ (chartAt H α).source →
    μ s = ∫⁻ y in extChartAt I α '' s, ENNReal.ofReal (density I α y) ∂(finBasis ℝ E).addHaar

/-- The Laplacian `Δ f (x) = |g|^{-1/2} ∑_{i,j} ∂_i (|g|^{1/2} g^{ij} ∂_j f)`, computed in the chart
at `x`. -/
noncomputable def laplacian (f : M → ℝ) (x : M) : ℝ :=
  (density I x (extChartAt I x x))⁻¹ * ∑ i, ∑ j,
    fderiv ℝ (fun y ↦ density I x y * (metricMatrix I x y)⁻¹ i j *
      fderiv ℝ (f ∘ (extChartAt I x).symm) y (finBasis ℝ E j)) (extChartAt I x x) (finBasis ℝ E i)

variable (M)

/-- The space `E_L`: the span of the smooth functions `u` with `Δ u = -l² u`, `0 ≤ l ≤ L`. -/
def eigenspaces (L : ℝ) : Submodule ℝ (M → ℝ) :=
  Submodule.span ℝ {u | ContMDiff I 𝓘(ℝ) ∞ u ∧ ∃ l : ℝ, 0 ≤ l ∧ l ≤ L ∧
    ∀ x, laplacian I u x = -l ^ 2 * u x}

end BL
