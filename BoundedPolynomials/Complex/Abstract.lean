/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BoundedPolynomials.Core.Basic
public import FeketeManifolds.Abstract.Fekete

/-!
# Theorem 2.1 for systems of sections

`S` is a system of spaces of sections with the estimates of the Bergman kernel of a positive line
bundle. The kernels themselves have fast decay, so the points are Fekete points of level `k - d`,
`d ≈ δ k`, and no cut-off is needed.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Module FM

namespace UBP

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure] {S : SectionSystem X} {n : ℕ}
  {β : X → ℝ}

/-- Proposition 2.13 for sets separated at level `k`. -/
theorem exists_sum_decay_le (hV : VolumeBounds V (2 * n)) {N : ℕ} (hN : 2 * n < N) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ B : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ Λ : Finset X, IsSeparatedAt δ k Λ → ∀ x : X,
      ∑ y ∈ Λ, 1 / (1 + √k * dist x y) ^ N ≤ B := by
  sorry

/-- The dimension of `H (k - d)` is at least `(1 - η) dim H k` if `d ≤ δ k` and `k` is large. -/
theorem exists_finrank_level_ratio [Nonempty X] (hP : S.IsPositive V n β) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ d : ℕ, (d : ℝ) ≤ δ * k →
      (1 - η) * finrank ℂ (S.H k) ≤ finrank ℂ (S.H (k - d)) := by
  sorry

/-- Each space of sections has an orthonormal basis of bounded functions. -/
theorem exists_bounded_basis (S : SectionSystem X) (V : Measure X) [IsFiniteMeasure V]
    [V.IsOpenPosMeasure] (k : ℕ) :
    ∃ (C : ℝ) (s : Fin (finrank ℂ (S.H k)) → X → ℂ), (∀ i, s i ∈ S.H k) ∧ IsOrthonormal V s ∧
      ∀ i x, ‖s i x‖ ≤ C := by
  sorry

/-- **Theorem 2.1** for a system of sections. -/
theorem exists_bounded_orthonormal_sections [Nonempty X] (hV : VolumeBounds V (2 * n))
    (hS : S.IsRegular V n) (hP : S.IsPositive V n β) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, ∀ k : ℕ, ∃ (r : ℕ) (s : Fin r → X → ℂ), (∀ i, s i ∈ S.H k) ∧ IsOrthonormal V s ∧
      (1 - η) * finrank ℂ (S.H k) ≤ r ∧ ∀ i x, ‖s i x‖ ≤ C := by
  sorry

end UBP
