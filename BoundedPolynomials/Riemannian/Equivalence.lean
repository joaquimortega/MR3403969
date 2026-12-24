/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BoundedPolynomials.Core.Basic
public import BoundedPolynomials.Riemannian.Kernels
public import BeurlingLandau.Interpolation
public import BeurlingLandau.Fekete

/-!
# Interpolating arrays and Riesz sequences

The equivalences after Definition 2.6, and Remark 2.9.
-/

@[expose] public noncomputable section

open MeasureTheory Module BL

namespace UBP

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ] {S : SpectralSystem M μ} {m : ℕ}

/-- `S.K L` is the only reproducing kernel of `E_L`. -/
theorem isReproducingKernel_iff {L : ℝ} {B : M → M → ℝ} :
    IsReproducingKernel μ (S.E L) B ↔ B = S.K L := by
  sorry

/-- The right hand inequality of (2.2) characterizes the finite unions of separated arrays. (The
paper says separated arrays: NOTEBOOK.md.) -/
theorem riesz_upper_iff [Nonempty M] (h : S.IsLocalized m) (Z : TriangularFamily M) :
    (∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ a : Fin (Z.card L) → ℝ,
      ∫ z, (∑ j, a j * normalizedKernel μ (S.K L) z (Z.pt L j)) ^ 2 ∂μ ≤ C * ∑ j, a j ^ 2) ↔
      Z.FiniteUnionSeparated := by
  sorry

/-- An array is interpolating if and only if the normalized reproducing kernels at its points are
Riesz sequences, with a uniform constant: (2.2). -/
theorem isInterpolating_iff_isRiesz [Nonempty M] (h : S.IsLocalized m) (Z : TriangularFamily M) :
    IsInterpolating μ S.E Z ↔ ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L →
      IsRiesz μ (fun j z ↦ normalizedKernel μ (S.K L) z (Z.pt L j)) C := by
  sorry

/-- **Remark 2.9.** Fekete points of degree `L` are interpolating for the spaces `E_{(1+ε)L}`. -/
theorem isInterpolating_enlarged [Nonempty M] (h : S.IsLocalized m) (hS : IsAdmissible S.E)
    {Z : TriangularFamily M} (hZ : IsFeketeFamily S.E Z) {ε : ℝ} (hε : 0 < ε) :
    IsInterpolating μ (fun L ↦ S.E ((1 + ε) * L)) Z := by
  sorry

end UBP
