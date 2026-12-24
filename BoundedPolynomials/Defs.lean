/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Definitions

J. Marzo, J. Ortega-Cerdà, *Uniformly bounded orthonormal polynomials on the sphere*,
Bull. London Math. Soc. 47 (2015), 883–891 (MR3403969). This file imports only Mathlib. The
geometric definitions (the spaces `E_L`, admissible manifolds, Fekete points, interpolating arrays,
hermitian line bundles) are in `BeurlingLandau.Defs`, `BeurlingLandau.Coordinates` and
`FeketeManifolds.Defs`.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ComplexConjugate lp

namespace UBP

/-! ## Orthonormal systems, Riesz sequences and Gram matrices -/

section Systems

variable {𝕜 X ι : Type*} [RCLike 𝕜] [MeasurableSpace X] (μ : Measure X)

/-- The functions `s i` are orthonormal in `L²(μ)`: `∫ s_i conj(s_j) dμ = δ_ij`. -/
def IsOrthonormal (s : ι → X → 𝕜) : Prop :=
  ∀ i j, ∫ x, s i x * conj (s j x) ∂μ = open Classical in if i = j then 1 else 0

/-- The Gram matrix `(⟨b_i, b_j⟩)_{i,j}`, with `⟨f, g⟩ = ∫ f conj(g) dμ`. -/
def gramMatrix (b : ι → X → 𝕜) : Matrix ι ι 𝕜 :=
  Matrix.of fun i j ↦ ∫ x, b i x * conj (b j x) ∂μ

/-- The finite family `b` satisfies the inequalities (2.2) of a Riesz sequence with constant
`C > 0`:
`C⁻¹ ∑ |a_j|² ≤ ∫ |∑ a_j b_j|² dμ ≤ C ∑ |a_j|²`. -/
def IsRiesz [Fintype ι] (b : ι → X → 𝕜) (C : ℝ) : Prop :=
  ∀ a : ι → 𝕜, C⁻¹ * ∑ j, ‖a j‖ ^ 2 ≤ ∫ x, ‖∑ j, a j * b j x‖ ^ 2 ∂μ ∧
    ∫ x, ‖∑ j, a j * b j x‖ ^ 2 ∂μ ≤ C * ∑ j, ‖a j‖ ^ 2

/-- The matrix `G` is bounded and bounded below in `ℓ²`, with constant `C > 0`:
`C⁻¹ ‖a‖ ≤ ‖G a‖ ≤ C ‖a‖`. -/
def HasTwoSidedBound {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] (G : Matrix ι ι 𝕜) (C : ℝ) : Prop :=
  ∀ a : ι → 𝕜, C⁻¹ * √(∑ i, ‖a i‖ ^ 2) ≤ √(∑ i, ‖G.mulVec a i‖ ^ 2) ∧
    √(∑ i, ‖G.mulVec a i‖ ^ 2) ≤ C * √(∑ i, ‖a i‖ ^ 2)

end Systems

/-! ## Reproducing kernels -/

section Kernels

variable {M : Type*} [MeasurableSpace M]

/-- `B` is the reproducing kernel of the space `V` of real functions: `B(·, w) ∈ V` and
`⟨f, B(·, w)⟩ = f(w)` for `f ∈ V`. -/
def IsReproducingKernel (μ : Measure M) (V : Submodule ℝ (M → ℝ)) (B : M → M → ℝ) : Prop :=
  ∀ w, (fun z ↦ B z w) ∈ V ∧ ∀ f ∈ V, ∫ z, f z * B z w ∂μ = f w

/-- The kernel normalized in `L²(μ)`: `b(z, w) = B(z, w) / ‖B(·, w)‖₂`. -/
def normalizedKernel (μ : Measure M) (B : M → M → ℝ) (z w : M) : ℝ :=
  B z w / √(∫ x, B x w ^ 2 ∂μ)

/-- The complex space spanned by a space of real functions. -/
def complexSpan (V : Submodule ℝ (M → ℝ)) : Submodule ℂ (M → ℂ) :=
  Submodule.span ℂ ((fun f x ↦ (f x : ℂ)) '' (V : Set (M → ℝ)))

end Kernels

/-! ## Matrices indexed by a metric space -/

section Matrices

variable {𝕜 X : Type*} [RCLike 𝕜]

open Classical in
/-- The entry `A(s, t)` of the matrix of a bounded operator of `ℓ²(X)`. -/
def entry (A : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜)) (s t : X) : 𝕜 :=
  (A (lp.single 2 t (1 : 𝕜)) : X → 𝕜) s

/-- The matrix `k` defines operators of `ℓᵖ(X)` of norm at most `K`, for all `1 ≤ p ≤ ∞`. -/
def IsLpBounded (k : X → X → 𝕜) (K : ℝ) : Prop :=
  ∀ (p : ENNReal) [Fact (1 ≤ p)] (f : lp (fun _ : X ↦ 𝕜) p), ∃ g : lp (fun _ : X ↦ 𝕜) p,
    (∀ s, HasSum (fun t ↦ k s t * f t) (g s)) ∧ ‖g‖ ≤ K * ‖f‖

variable [PseudoMetricSpace X]

variable (X) in
/-- `sup_s ∑_t (1 + d(s, t))^{-N} ≤ B`. -/
def DecaySummable (N B : ℝ) : Prop :=
  ∀ (s : X) (F : Finset X), ∑ t ∈ F, 1 / (1 + dist s t) ^ N ≤ B

/-- The off-diagonal decay `|k(s, t)| ≤ C (1 + d(s, t))^{-α}`. -/
def HasDecay (k : X → X → 𝕜) (α C : ℝ) : Prop :=
  ∀ s t, ‖k s t‖ ≤ C / (1 + dist s t) ^ α

end Matrices

end UBP
