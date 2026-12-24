/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BoundedPolynomials.Core.Basic
public import BoundedPolynomials.Riemannian.Riesz

/-!
# Theorem 2.4 for a localized spectral system
-/

@[expose] public noncomputable section

open MeasureTheory Module BL

namespace UBP

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ] {S : SpectralSystem M μ} {m : ℕ}

/-- For bounded `L` the functions `φ_i` are uniformly bounded. -/
theorem exists_bounded_of_le (S : SpectralSystem M μ) (L₀ : ℝ) :
    ∃ C : ℝ, ∀ L : ℝ, L ≤ L₀ → ∃ s : Fin (finrank ℝ (S.E L)) → M → ℝ,
      (∀ i, s i ∈ S.E L) ∧ IsOrthonormal μ s ∧ ∀ i x, |s i x| ≤ C := by
  sorry

/-- **Theorem 2.4** for a localized spectral system, with real valued functions. -/
theorem exists_bounded_orthonormal_E [Nonempty M] (h : S.IsLocalized m)
    (hS : IsAdmissible S.E) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, ∀ L : ℝ, ∃ (n : ℕ) (s : Fin n → M → ℝ), (∀ i, s i ∈ S.E L) ∧ IsOrthonormal μ s ∧
      (1 - η) * finrank ℝ (S.E L) ≤ n ∧ ∀ i x, |s i x| ≤ C := by
  sorry

end UBP
