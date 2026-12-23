/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BoundedPolynomials.Defs

/-!
# Matrices with polynomial off-diagonal decay

The weighted estimates behind Jaffard's theorem: the product of two matrices with decay
`(1 + d)^{-α}`, the Schur bounds, and the improved bound for the square of a matrix. See
`blueprint/M01_Jaffard.md`.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ComplexConjugate lp

namespace UBP

universe u

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type u}

/-- The entries of a product. -/
theorem hasSum_entry_mul (A B : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜)) (s t : X) :
    HasSum (fun u ↦ entry A s u * entry B u t) (entry (A * B) s t) := by
  sorry

/-- An operator is determined by its entries. -/
theorem ext_entry {A B : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜)} (h : ∀ s t, entry A s t = entry B s t) :
    A = B := by
  sorry

/-- The rows and the columns of a bounded operator are in `ℓ²`. -/
theorem sum_norm_entry_sq_le (A : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜)) (s : X) (F : Finset X) :
    ∑ t ∈ F, ‖entry A s t‖ ^ 2 ≤ ‖A‖ ^ 2 ∧ ∑ t ∈ F, ‖entry A t s‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  sorry

variable [PseudoMetricSpace X]

/-- A matrix with decay defines a bounded operator of `ℓ²`. -/
theorem HasDecay.exists_clm {N α B C : ℝ} (hα : N ≤ α) (hC : 0 ≤ C) (hX : DecaySummable X N B)
    {k : X → X → 𝕜} (hk : HasDecay k α C) :
    ∃ A : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜), ‖A‖ ≤ B * C ∧ ∀ s t, entry A s t = k s t := by
  sorry

/-- A matrix with decay is bounded in `ℓᵖ`, `1 ≤ p ≤ ∞`. -/
theorem HasDecay.exists_lp {N α B C : ℝ} (hα : N ≤ α) (hX : DecaySummable X N B)
    {k : X → X → 𝕜} (hk : HasDecay k α C) {p : ENNReal} [Fact (1 ≤ p)]
    (f : lp (fun _ : X ↦ 𝕜) p) :
    ∃ g : lp (fun _ : X ↦ 𝕜) p, (∀ s, HasSum (fun t ↦ k s t * f t) (g s)) ∧
      ‖g‖ ≤ B * C * ‖f‖ := by
  sorry

/-- The product of two matrices with decay. -/
theorem hasDecay_mul {N α B C C' : ℝ} (hN : 0 < N) (hα : N ≤ α) (hX : DecaySummable X N B)
    {A A' : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜)} (hA : HasDecay (entry A) α C)
    (hA' : HasDecay (entry A') α C') :
    HasDecay (entry (A * A')) α (2 ^ (α + 1) * B * C * C') := by
  sorry

/-- The improved bound for a square, `‖A²‖_α ≤ K ‖A‖_α^{1+γ} ‖A‖^{1-γ}` with
`γ = N / (2 α - N) < 1`. -/
theorem exists_hasDecay_sq {N α : ℝ} (hN : 0 < N) (hα : N < α) (B : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (X : Type u) [PseudoMetricSpace X], DecaySummable X N B →
      ∀ (A : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜)) (C ν : ℝ), 0 < C → 0 < ν → ‖A‖ ≤ ν →
        HasDecay (entry A) α C →
          HasDecay (entry (A * A)) α
            (K * C ^ (1 + N / (2 * α - N)) * ν ^ (1 - N / (2 * α - N))) := by
  sorry

/-- The powers of a matrix with decay and norm at most `r < 1` decay geometrically, with constants
that depend only on `N, α, B, C, r`. -/
theorem exists_hasDecay_pow {N α : ℝ} (hN : 0 < N) (hα : N < α) (B C : ℝ) {r : ℝ} (hr : r < 1) :
    ∃ K q : ℝ, 0 < K ∧ 0 < q ∧ q < 1 ∧ ∀ (X : Type u) [PseudoMetricSpace X],
      DecaySummable X N B → ∀ A : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜), ‖A‖ ≤ r →
        HasDecay (entry A) α C → ∀ n : ℕ, HasDecay (entry (A ^ n)) α (K * q ^ n) := by
  sorry

end UBP
