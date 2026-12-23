/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BoundedPolynomials.Core.Unitary
public import BoundedPolynomials.Matrix.Jaffard

/-!
# From localized Riesz sequences to bounded orthonormal systems

The last step of the paper (pp. 890–891): if the normalized kernels `b_j` are a Riesz sequence with
a localized Gram matrix `Δ`, then the functions `s_i = ∑_j U_ij ∑_l (Δ^{-1/2})_jl b_l` are
orthonormal and uniformly bounded.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ComplexConjugate Matrix

namespace UBP

universe v

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The quadratic form of the Gram matrix. -/
theorem integral_norm_sum_sq {X ι : Type*} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
    {b : ι → X → 𝕜} (hb : ∀ i j, Integrable (fun x ↦ b i x * conj (b j x)) μ) (a : ι → 𝕜) :
    ((∫ x, ‖∑ j, a j * b j x‖ ^ 2 ∂μ : ℝ) : 𝕜) = a ⬝ᵥ (gramMatrix μ b).mulVec (star a) := by
  sorry

/-- The Riesz inequalities say that the Gram matrix is bounded and bounded below in `ℓ²`
(the remark after (2.2)). -/
theorem isRiesz_iff_gramMatrix {X ι : Type*} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
    {b : ι → X → 𝕜} (hb : ∀ i j, Integrable (fun x ↦ b i x * conj (b j x)) μ) {C : ℝ}
    (hC : 0 < C) :
    IsRiesz μ b C ↔ ∀ a : ι → 𝕜,
      C⁻¹ * √(∑ i, ‖a i‖ ^ 2) ≤ √(∑ i, ‖(gramMatrix μ b).mulVec a i‖ ^ 2) ∧
        √(∑ i, ‖(gramMatrix μ b).mulVec a i‖ ^ 2) ≤ C * √(∑ i, ‖a i‖ ^ 2) := by
  sorry

/-- The bounded orthonormal system, with a constant that depends only on those of the
hypotheses. The matrix `U` is unitary with entries at most `u / √n`. -/
theorem exists_bounded_orthonormal {N α : ℝ} (hN : 0 < N) (hα : N < α) (A B u : ℝ) {c : ℝ}
    (hc : 0 < c) :
    ∃ K : ℝ, ∀ (X : Type v) [PseudoMetricSpace X] [MeasurableSpace X] (μ : Measure X) (ρ : ℝ),
      0 ≤ ρ → ∀ (n : ℕ) (z : Fin n → X) (b : Fin n → X → 𝕜) (U : Matrix (Fin n) (Fin n) 𝕜),
      U * Uᴴ = 1 → (∀ i j, ‖U i j‖ ≤ u / √n) →
      (∀ i j, Integrable (fun x ↦ b i x * conj (b j x)) μ) →
      (∀ a : Fin n → 𝕜, c * ∑ j, ‖a j‖ ^ 2 ≤ ∫ x, ‖∑ j, a j * b j x‖ ^ 2 ∂μ) →
      (∀ i j, ‖gramMatrix μ b i j‖ ≤ A / (1 + ρ * dist (z i) (z j)) ^ α) →
      (∀ x, ∑ j, 1 / (1 + ρ * dist x (z j)) ^ N ≤ B) →
      (∀ j x, ‖b j x‖ ≤ A * √n / (1 + ρ * dist x (z j)) ^ N) →
      ∃ s : Fin n → X → 𝕜, (∀ i, s i ∈ Submodule.span 𝕜 (Set.range b)) ∧ IsOrthonormal μ s ∧
        ∀ i x, ‖s i x‖ ≤ K := by
  sorry

end UBP
