/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BoundedPolynomials.Riemannian.Bounded
public import BoundedPolynomials.Riemannian.Equivalence
public import BeurlingLandau.Manifold.Bridge
public import BeurlingLandau.Manifold.Localized

/-!
# The theorems for compact Riemannian manifolds

`M` is a compact connected Riemannian manifold without boundary, of dimension `m ≥ 1`; the paper
takes `m ≥ 2`. The spaces `E_L` and the volume are defined in coordinates, as in
`BeurlingLandau.Coordinates`.

The definitions of arrays (`BL.IsInterpolating`, `BL.TriangularFamily.UniformlySeparated`, …) refer
to the real numbers `L ≥ 1`; the paper takes `L ≥ 0` and distances `≥ ε / (L + 1)`.
-/

@[expose] public noncomputable section

open MeasureTheory Module Bundle BL
open scoped ContDiff Manifold ComplexConjugate

namespace UBP

section WithoutDistance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **Theorem 2.4** with real valued functions, for all real `L`. -/
theorem theorem2_4_real (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ)
    (hM : IsAdmissible (eigenspaces I M)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ L : ℝ, ∃ (n : ℕ) (s : Fin n → M → ℝ), (∀ i, s i ∈ eigenspaces I M L) ∧
      IsOrthonormal μ s ∧ (1 - ε) * finrank ℝ (eigenspaces I M L) ≤ n ∧ ∀ i x, |s i x| ≤ C := by
  sorry

/-- **Theorem 2.4** as in the paper, with complex valued functions. -/
theorem theorem2_4 (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ)
    (hM : IsAdmissible (eigenspaces I M)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ L : ℝ, ∃ (n : ℕ) (s : Fin n → M → ℂ),
      (∀ i, s i ∈ complexSpan (eigenspaces I M L)) ∧ IsOrthonormal μ s ∧
      (1 - ε) * finrank ℂ (complexSpan (eigenspaces I M L)) ≤ n ∧ ∀ i x, ‖s i x‖ ≤ C := by
  sorry

end WithoutDistance

section Eigenbasis

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {M : Type u} [MetricSpace M] [ChartedSpace H M]
  [MeasurableSpace M] {μ : Measure M}

/-- `S` is an orthonormal basis of eigenfunctions of the Laplacian: `Δ φ_i = -λ_i² φ_i`, and the
functions `φ_i` with `λ_i ≤ L` span `E_L`. -/
structure IsEigenbasis (I : ModelWithCorners ℝ E H)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (S : SpectralSystem M μ) : Prop where
  contMDiff : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (S.φ i)
  laplacian_eq : ∀ i x, laplacian I (S.φ i) x = -S.lam i ^ 2 * S.φ i x
  span_eq : ∀ L, S.E L = eigenspaces I M L

variable (I : ModelWithCorners ℝ E H) [I.Boundaryless] [CompactSpace M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [BorelSpace M]

/-- There are orthonormal bases of eigenfunctions. -/
theorem exists_isEigenbasis (hμ : IsVolume I μ) :
    ∃ S : SpectralSystem.{u, u} M μ, IsEigenbasis I S := by
  sorry

end Eigenbasis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **Theorem 2.8.** Fekete points of degree `(1 - ε) L` are interpolating for `E_L`. -/
theorem theorem2_8 (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ)
    (hM : IsAdmissible (eigenspaces I M)) {Z : TriangularFamily M} {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1) (hZ : ∀ L : ℝ, 1 - ε ≤ L → IsFekete (eigenspaces I M L) (Z.pt L)) :
    IsInterpolating μ (eigenspaces I M)
      ⟨fun L ↦ Z.card ((1 - ε) * L), fun L ↦ Z.pt ((1 - ε) * L)⟩ := by
  sorry

/-- **Remark 2.9.** Fekete points of degree `L` are interpolating for `E_{(1+ε)L}`. -/
theorem remark2_9 (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ)
    (hM : IsAdmissible (eigenspaces I M)) {Z : TriangularFamily M}
    (hZ : IsFeketeFamily (eigenspaces I M) Z) {ε : ℝ} (hε : 0 < ε) :
    IsInterpolating μ (fun L ↦ eigenspaces I M ((1 + ε) * L)) Z := by
  sorry

/-- The equivalent definition (2.2) of the interpolating arrays: `B L` is the reproducing kernel
of `E_L`. -/
theorem isInterpolating_iff (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ) {B : ℝ → M → M → ℝ}
    (hB : ∀ L, IsReproducingKernel μ (eigenspaces I M L) (B L)) (Z : TriangularFamily M) :
    IsInterpolating μ (eigenspaces I M) Z ↔ ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L →
      IsRiesz μ (fun j z ↦ normalizedKernel μ (B L) z (Z.pt L j)) C := by
  sorry

/-- The equivalent definition with the Gram matrices, which are uniformly bounded and uniformly
bounded below in `ℓ²`. -/
theorem isInterpolating_iff_gramMatrix (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ)
    {B : ℝ → M → M → ℝ} (hB : ∀ L, IsReproducingKernel μ (eigenspaces I M L) (B L))
    (Z : TriangularFamily M) :
    IsInterpolating μ (eigenspaces I M) Z ↔ ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L →
      ∀ a : Fin (Z.card L) → ℝ,
        letI G := gramMatrix μ fun j z ↦ normalizedKernel μ (B L) z (Z.pt L j)
        C⁻¹ * √(∑ i, ‖a i‖ ^ 2) ≤ √(∑ i, ‖G.mulVec a i‖ ^ 2) ∧
          √(∑ i, ‖G.mulVec a i‖ ^ 2) ≤ C * √(∑ i, ‖a i‖ ^ 2) := by
  sorry

/-- The right hand inequality of (2.2) holds exactly for the finite unions of uniformly separated
arrays. -/
theorem riesz_upper_iff_finiteUnionSeparated (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ)
    {B : ℝ → M → M → ℝ} (hB : ∀ L, IsReproducingKernel μ (eigenspaces I M L) (B L))
    (Z : TriangularFamily M) :
    (∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ a : Fin (Z.card L) → ℝ,
      ∫ z, (∑ j, a j * normalizedKernel μ (B L) z (Z.pt L j)) ^ 2 ∂μ ≤ C * ∑ j, a j ^ 2) ↔
      Z.FiniteUnionSeparated := by
  sorry

/-- Interpolating arrays are uniformly separated. -/
theorem uniformlySeparated_of_isInterpolating (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ)
    {Z : TriangularFamily M} (hZ : IsInterpolating μ (eigenspaces I M) Z) :
    Z.UniformlySeparated := by
  sorry

/-- **Proposition 2.13.** The points `z_j` are separated by `s / L`. The exponent is a natural
number; the paper does not say it. -/
theorem proposition2_13 (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ) {N : ℕ} (hN : finrank ℝ E < N)
    {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, ∀ L : ℝ, 1 ≤ L → ∀ (n : ℕ) (z : Fin n → M),
      (∀ i j, i ≠ j → s / L ≤ dist (z i) (z j)) → ∀ x : M,
        ∑ j, 1 / (1 + L * dist x (z j)) ^ N ≤ C := by
  sorry

section Kernels

variable {S : SpectralSystem M μ}

/-- The estimates of spectral geometry hold for every orthonormal basis of eigenfunctions. -/
theorem IsEigenbasis.isLocalized (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ)
    (hS : IsEigenbasis I S) : S.IsLocalized (finrank ℝ E) := by
  sorry

/-- **The estimate (2.3)** of the Bochner–Riesz type kernels. The exponent `N` is arbitrary. -/
theorem estimate2_3 (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ) (hS : IsEigenbasis I S) {ε : ℝ}
    {β : ℝ → ℝ} (hβ : IsCutoff ε β) (N : ℕ) :
    ∃ C : ℝ, ∀ L : ℝ, 1 ≤ L → ∀ z w : M,
      |S.kernel β L z w| ≤ C * L ^ finrank ℝ E / (1 + L * dist z w) ^ N := by
  sorry

/-- **The estimate (2.6)** of the Gram matrix of the normalized kernels. -/
theorem estimate2_6 (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ) (hS : IsEigenbasis I S) {ε : ℝ}
    (hε : ε ≤ 1) {β : ℝ → ℝ} (hβ : IsCutoff ε β) (N : ℕ) :
    ∃ C : ℝ, ∀ L : ℝ, 1 ≤ L → ∀ w w' : M,
      |∫ z, normalizedKernel μ (S.kernel β L) z w * normalizedKernel μ (S.kernel β L) z w' ∂μ| ≤
        C / (1 + L * dist w w') ^ N := by
  sorry

/-- **Lemma 2.11.** For a proportion `1 - η` of points and a cut-off parameter `ε ≤ ε₀(η)`, for `L`
large, there are at least `(1 - η) dim E_L` points whose normalized kernels are a Riesz
sequence, with uniform constants. -/
theorem lemma2_11 (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ)
    (hM : IsAdmissible (eigenspaces I M)) (hS : IsEigenbasis I S) {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧ ∀ ε ≤ ε₀, ∀ β : ℝ → ℝ, IsCutoff ε β →
      ∃ C L₀ : ℝ, 0 < C ∧ ∀ L : ℝ, L₀ ≤ L → ∃ (n : ℕ) (z : Fin n → M),
        (1 - η) * finrank ℝ (eigenspaces I M L) ≤ n ∧
        IsRiesz μ (fun j x ↦ normalizedKernel μ (S.kernel β L) x (z j)) C := by
  sorry

end Kernels

end UBP
