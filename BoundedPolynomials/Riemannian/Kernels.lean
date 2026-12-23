/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BoundedPolynomials.Defs
public import BeurlingLandau.Estimates
public import BeurlingLandau.PlancherelPolya

/-!
# The Bochner–Riesz type kernels (Definition 2.10)

For a cut-off `β` with `β = 1` on `[0, 1 - ε]` the kernels are
`B_L^ε(z, w) = ∑ β(λ_i / L) φ_i(z) φ_i(w)`, `BL.SpectralSystem.kernel` in Lean; `rieszKernel` is the
normalized kernel `b_L^ε`.
-/

@[expose] public noncomputable section

open MeasureTheory Module BL

namespace UBP

variable {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ] {S : SpectralSystem M μ} {m : ℕ}

/-- The normalized kernel `b_L^ε(z, w) = B_L^ε(z, w) / ‖B_L^ε(·, w)‖₂`. -/
def rieszKernel (S : SpectralSystem M μ) (β : ℝ → ℝ) (L : ℝ) : M → M → ℝ :=
  normalizedKernel μ (S.kernel β L)

/-- `‖B_L^ε(·, w)‖₂² ≃ L^m`. -/
theorem exists_integral_kernel_sq_bounds (h : S.IsLocalized m) {ε : ℝ} (hε : ε < 1) {β : ℝ → ℝ}
    (hβ : IsCutoff ε β) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ w : M,
      c * L ^ m ≤ ∫ z, S.kernel β L z w ^ 2 ∂μ ∧ ∫ z, S.kernel β L z w ^ 2 ∂μ ≤ C * L ^ m := by
  sorry

/-- The kernels reproduce `E_{(1-ε)L}`. -/
theorem integral_mul_kernel {ε L : ℝ} (hL : 0 < L) {β : ℝ → ℝ} (hβ : IsCutoff ε β) {f : M → ℝ}
    (hf : f ∈ S.E ((1 - ε) * L)) (w : M) : ∫ z, f z * S.kernel β L z w ∂μ = f w := by
  sorry

/-- (2.3) for the normalized kernels. -/
theorem exists_abs_rieszKernel_le (h : S.IsLocalized m) {ε : ℝ} (hε : ε < 1) {β : ℝ → ℝ}
    (hβ : IsCutoff ε β) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ z w : M,
      |rieszKernel S β L z w| ≤ C * √(L ^ m) / (1 + L * dist z w) ^ N := by
  sorry

/-- The estimate of the integral on p. 888, with the partition `M = A ∪ B`:
`∫ L^m (1 + L d(z, w))^{-N} (1 + L d(z, w'))^{-N} dμ(z) ≤ C (1 + L d(w, w'))^{-N}` for `N > m`. -/
theorem exists_integral_decay_mul_decay_le (h : S.IsLocalized m) {N : ℕ} (hN : m < N) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ w w' : M,
      ∫ z, L ^ m / ((1 + L * dist z w) ^ N * (1 + L * dist z w') ^ N) ∂μ ≤
        C / (1 + L * dist w w') ^ N := by
  sorry

/-- (2.6): the decay of the Gram matrix of the normalized kernels. -/
theorem exists_abs_gram_le (h : S.IsLocalized m) {ε : ℝ} (hε : ε < 1) {β : ℝ → ℝ}
    (hβ : IsCutoff ε β) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ w w' : M,
      |∫ z, rieszKernel S β L z w * rieszKernel S β L z w' ∂μ| ≤
        C / (1 + L * dist w w') ^ N := by
  sorry

end UBP
