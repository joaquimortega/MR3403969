/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BoundedPolynomials.Defs
public import FeketeManifolds.Defs
public import TauCeti.Geometry.Manifold.Instances.Projectivization

/-!
# Complex projective space as a manifold modelled on `Cn n`

Tau Ceti gives `ℙ ℂ (Fin (n + 1) → ℂ)` charts with values in `Fin n → ℂ`. The line bundles of
`FeketeManifolds` are on manifolds with charts in the Euclidean space `Cn n`, so the charts are
composed here with the linear isomorphism between the two spaces.
-/

@[expose] public noncomputable section

open Bundle FM
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace UBP

/-- The complex projective space of dimension `n`. -/
abbrev CPn (n : ℕ) : Type := ℙ ℂ (Fin (n + 1) → ℂ)

variable {n : ℕ}

/-- The affine chart `[v] ↦ (v_j / v_i)_{j ≠ i}`, with values in `Cn n`. -/
def affineChartCn (i : Fin (n + 1)) : OpenPartialHomeomorph (CPn n) (Cn n) :=
  (Projectivization.affineOpenPartialHomeomorph i).trans
    (EuclideanSpace.equiv (Fin n) ℂ).symm.toHomeomorph.toOpenPartialHomeomorph

instance : ChartedSpace (Cn n) (CPn n) where
  atlas := Set.range affineChartCn
  chartAt x := affineChartCn (Projectivization.exists_mem_affineOpen x).choose
  mem_chart_source x := by
    sorry
  chart_mem_atlas x := ⟨_, rfl⟩

instance : IsManifold 𝓘(ℂ, Cn n) ∞ (CPn n) := by
  sorry

instance : IsManifold 𝓘(ℝ, Cn n) ∞ (CPn n) := by
  sorry

instance : ConnectedSpace (CPn n) := by
  sorry

/-- Holomorphic functions on open sets are the same for the two charted structures. -/
theorem mdifferentiableOn_iff {f : CPn n → ℂ} {U : Set (CPn n)} (hU : IsOpen U) :
    MDifferentiableOn 𝓘(ℂ, Cn n) 𝓘(ℂ) f U ↔ MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) f U := by
  sorry

/-- A map that is given by a real smooth function of homogeneous coordinates is smooth. -/
theorem contMDiffOn_of_mk {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : CPn n → F} {g : (Fin (n + 1) → ℂ) → F} {i : Fin (n + 1)}
    (hg : ContDiffOn ℝ ∞ g {v | v i ≠ 0})
    (hf : ∀ (v : Fin (n + 1) → ℂ) (hv : v ≠ 0), v i ≠ 0 → f (.mk ℂ v hv) = g v) :
    ContMDiffOn 𝓘(ℝ, Cn n) 𝓘(ℝ, F) ∞ f (Projectivization.affineOpen i) := by
  sorry

end UBP
