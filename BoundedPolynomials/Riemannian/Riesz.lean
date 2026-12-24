/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BoundedPolynomials.Riemannian.Kernels
public import BeurlingLandau.Fekete

/-!
# Riesz sequences of kernels at Fekete points (Lemma 2.11)

The points are Fekete points of degree `(1 - ε)² L`, which are interpolating for `E_{(1-ε)L}`.
-/

@[expose] public noncomputable section

open MeasureTheory Module BL

namespace UBP

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ] {S : SpectralSystem M μ} {m : ℕ}

/-- The right hand inequality of (2.4): it holds for separated points. -/
theorem exists_riesz_upper [Nonempty M] (h : S.IsLocalized m) {ε : ℝ} (hε : ε ≤ 1) {β : ℝ → ℝ}
    (hβ : IsCutoff ε β) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ (n : ℕ) (z : Fin n → M),
      (∀ i j, i ≠ j → s / L ≤ dist (z i) (z j)) → ∀ a : Fin n → ℝ,
        ∫ x, (∑ j, a j * rieszKernel S β L x (z j)) ^ 2 ∂μ ≤ C * ∑ j, a j ^ 2 := by
  sorry

/-- Lemma 2.11 for a given array of Fekete points. -/
theorem exists_isRiesz_fekete [Nonempty M] (h : S.IsLocalized m) (hS : IsAdmissible S.E)
    {ε : ℝ} (hε1 : ε < 1) {β : ℝ → ℝ} (hβ : IsCutoff ε β) {Z : TriangularFamily M}
    (hZ : ∀ L : ℝ, 1 - ε ≤ L → IsFekete (S.E L) (Z.pt L)) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ (1 - ε) * L →
      IsRiesz μ (fun j z ↦ rieszKernel S β L z (Z.pt ((1 - ε) * ((1 - ε) * L)) j)) C := by
  sorry

/-- The dimension of `E_{(1-ε)²L}` is at least `(1 - η) dim E_L` if `ε` is small and `L` large. -/
theorem exists_finrank_ratio [Nonempty M] (h : S.IsLocalized m) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L →
      (1 - η) * finrank ℝ (S.E L) ≤ finrank ℝ (S.E ((1 - ε) * ((1 - ε) * L))) := by
  sorry

/-- **Lemma 2.11.** The number `ε` of the cut-off is small, depending on the proportion `1 - η`, and
`L` has to be large (NOTEBOOK.md). The points are separated. -/
theorem exists_riesz_sequence [Nonempty M] (h : S.IsLocalized m) (hS : IsAdmissible S.E) {η : ℝ}
    (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧ ∀ ε ≤ ε₀, ∀ β : ℝ → ℝ, IsCutoff ε β →
      ∃ C s L₀ : ℝ, 0 < C ∧ 0 < s ∧ 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∃ (n : ℕ) (z : Fin n → M),
        (1 - η) * finrank ℝ (S.E L) ≤ n ∧ n ≤ finrank ℝ (S.E L) ∧
        (∀ i j, i ≠ j → s / L ≤ dist (z i) (z j)) ∧
        IsRiesz μ (fun j x ↦ rieszKernel S β L x (z j)) C := by
  sorry

end UBP
