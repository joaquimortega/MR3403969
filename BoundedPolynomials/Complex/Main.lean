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

/-!
# Theorem 2.1

`X` is a compact connected complex manifold of dimension `n ≥ 1` with a smooth Riemannian metric,
`V` its volume, and `L` a positive holomorphic line bundle. It is not needed that the metric is
Kähler, nor that it is related to the curvature of `L`.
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

/-- **Theorem 2.1.** -/
theorem theorem2_1 (hn : 1 ≤ n) (hV : FM.IsVolume n V) {L : HermitianLineBundle n X}
    (hL : L.IsPositive) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ k : ℕ, ∃ (r : ℕ) (s : Fin r → (L.pow k).ι → X → ℂ),
      (∀ i, s i ∈ (L.pow k).sections) ∧ IsOrthonormal V (fun i ↦ (L.pow k).val (s i)) ∧
      (1 - ε) * finrank ℂ (L.pow k).sections ≤ r ∧ ∀ i x, ‖(L.pow k).val (s i) x‖ ≤ C := by
  sorry

end UBP
