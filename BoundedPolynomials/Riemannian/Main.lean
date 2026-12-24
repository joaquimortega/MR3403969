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
public import TauCeti.Geometry.Manifold.Riemannian.Distance

/-!
# The theorems for compact Riemannian manifolds

`M` is a compact connected Riemannian manifold without boundary, of dimension `m ≥ 1`; the paper
takes `m ≥ 2`. The spaces `E_L` and the volume are defined in coordinates, as in
`BeurlingLandau.Coordinates`.

The definitions of arrays (`BL.IsInterpolating`, `BL.TriangularFamily.UniformlySeparated`, …) refer
to the real numbers `L ≥ 1`; the paper takes `L ≥ 0` and distances `≥ ε / (L + 1)`.

## Implementation notes

* SIMPLIFICATION: `IsEigenbasis.isLocalized` is not proved by comparing the kernels of two bases of
  eigenfunctions. Completeness of `S` follows from that of the system of `exists_isLaplace`, as the
  projection on `E_L` is the same for both; then `SpectralSystem.IsLaplace.isLocalized` applies.
* `theorem2_4` only needs that the complex dimension of the span is at most the real dimension
  of `E_L`.
-/

@[expose] public noncomputable section

open MeasureTheory Module Bundle BL
open scoped ContDiff Manifold ComplexConjugate

namespace UBP

/-- The complex span of a space of real functions has at most the same dimension. -/
private theorem finrank_complexSpan_le {X : Type*} (V : Submodule ℝ (X → ℝ))
    [FiniteDimensional ℝ V] : finrank ℂ (complexSpan V) ≤ finrank ℝ V := by
  let b := finBasis ℝ V
  let c : Fin (finrank ℝ V) → X → ℂ := fun i x ↦ ((b i : X → ℝ) x : ℂ)
  have hle : complexSpan V ≤ Submodule.span ℂ (Set.range c) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨f, hf, rfl⟩
    have e : (fun x ↦ (f x : ℂ)) = ∑ i, (b.repr ⟨f, hf⟩ i : ℂ) • c i := by
      funext x
      have h := congrArg (fun g : V ↦ (g : X → ℝ) x) (b.sum_repr ⟨f, hf⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at h
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c]
      exact_mod_cast h.symm
    change (fun x ↦ (f x : ℂ)) ∈ Submodule.span ℂ (Set.range c)
    rw [e]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_range c)
  refine (Submodule.finrank_mono hle).trans ((finrank_range_le_card c).trans ?_)
  simp

section WithoutDistance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- The spaces `E_L` are finite dimensional. -/
private theorem finiteDimensional_eigenspaces (L : ℝ) :
    FiniteDimensional ℝ (eigenspaces I M L) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  obtain ⟨S, hS⟩ := exists_isLaplace I M
  rw [eigenspaces_eq, ← hS.E_eq]
  exact FiniteDimensional.span_of_finite ℝ ((S.finite_le L).image _)

/-- **Theorem 2.4** with real valued functions, for all real `L`. -/
theorem theorem2_4_real (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ)
    (hM : IsAdmissible (eigenspaces I M)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ L : ℝ, ∃ (n : ℕ) (s : Fin n → M → ℝ), (∀ i, s i ∈ eigenspaces I M L) ∧
      IsOrthonormal μ s ∧ (1 - ε) * finrank ℝ (eigenspaces I M L) ≤ n ∧ ∀ i x, |s i x| ≤ C := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  obtain rfl := isVolume_iff.1 hμ
  obtain ⟨S, hS⟩ := exists_isLaplace I M
  have h := hS.isLocalized hm
  have hE : S.E = eigenspaces I M := (funext hS.E_eq).trans (eigenspaces_eq I M).symm
  have := exists_bounded_orthonormal_E h (by rw [hE]; exact hM) hε
  rwa [hE] at this

/-- **Theorem 2.4** as in the paper, with complex valued functions. -/
theorem theorem2_4 (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ)
    (hM : IsAdmissible (eigenspaces I M)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ L : ℝ, ∃ (n : ℕ) (s : Fin n → M → ℂ),
      (∀ i, s i ∈ complexSpan (eigenspaces I M L)) ∧ IsOrthonormal μ s ∧
      (1 - ε) * finrank ℂ (complexSpan (eigenspaces I M L)) ≤ n ∧ ∀ i x, ‖s i x‖ ≤ C := by
  obtain ⟨C, hC⟩ := theorem2_4_real hm hμ hM hε
  refine ⟨C, fun L ↦ ?_⟩
  obtain ⟨n, s, hs, hon, hn, hb⟩ := hC L
  have := finiteDimensional_eigenspaces (I := I) (M := M) L
  refine ⟨n, fun i x ↦ (s i x : ℂ), fun i ↦ Submodule.subset_span ⟨s i, hs i, rfl⟩,
    fun i j ↦ ?_, ?_, fun i x ↦ by simpa using hb i x⟩
  · have h := hon i j
    simp only [conj_trivial] at h
    simp only [Complex.conj_ofReal, ← Complex.ofReal_mul]
    rw [integral_complex_ofReal, h]
    split <;> simp
  · rcases le_total 0 (1 - ε) with h0 | h0
    · refine (mul_le_mul_of_nonneg_left ?_ h0).trans hn
      exact_mod_cast finrank_complexSpan_le (eigenspaces I M L)
    · exact (mul_nonpos_of_nonpos_of_nonneg h0 (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)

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
  obtain rfl := isVolume_iff.1 hμ
  obtain ⟨S, hS⟩ := exists_isLaplace I M
  exact ⟨S, hS.contMDiff,
    fun i x ↦ by rw [laplacian_eq (hS.contMDiff i)]; exact hS.laplaceBeltrami_eq i x,
    fun L ↦ by rw [hS.E_eq, eigenspaces_eq]⟩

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
  obtain rfl := isVolume_iff.1 hμ
  obtain ⟨S, hS⟩ := exists_isLaplace I M
  have h := hS.isLocalized hm
  have hE : S.E = eigenspaces I M := (funext hS.E_eq).trans (eigenspaces_eq I M).symm
  rw [← hE]
  exact h.theorem10 (by rw [hE]; exact hM) hε hε1 (by rw [hE]; exact hZ)

/-- **Remark 2.9.** Fekete points of degree `L` are interpolating for `E_{(1+ε)L}`. -/
theorem remark2_9 (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ)
    (hM : IsAdmissible (eigenspaces I M)) {Z : TriangularFamily M}
    (hZ : IsFeketeFamily (eigenspaces I M) Z) {ε : ℝ} (hε : 0 < ε) :
    IsInterpolating μ (fun L ↦ eigenspaces I M ((1 + ε) * L)) Z := by
  obtain rfl := isVolume_iff.1 hμ
  obtain ⟨S, hS⟩ := exists_isLaplace I M
  have h := hS.isLocalized hm
  have hE : S.E = eigenspaces I M := (funext hS.E_eq).trans (eigenspaces_eq I M).symm
  rw [← hE]
  exact isInterpolating_enlarged h (by rw [hE]; exact hM) (by rw [hE]; exact hZ) hε

/-- The equivalent definition (2.2) of the interpolating arrays: `B L` is the reproducing kernel
of `E_L`. -/
theorem isInterpolating_iff (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ) {B : ℝ → M → M → ℝ}
    (hB : ∀ L, IsReproducingKernel μ (eigenspaces I M L) (B L)) (Z : TriangularFamily M) :
    IsInterpolating μ (eigenspaces I M) Z ↔ ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L →
      IsRiesz μ (fun j z ↦ normalizedKernel μ (B L) z (Z.pt L j)) C := by
  obtain rfl := isVolume_iff.1 hμ
  obtain ⟨S, hS⟩ := exists_isLaplace I M
  have h := hS.isLocalized hm
  have hE : S.E = eigenspaces I M := (funext hS.E_eq).trans (eigenspaces_eq I M).symm
  have hB' : B = S.K := funext fun L ↦
    isReproducingKernel_iff.1 (by rw [hE]; exact hB L)
  subst hB'
  rw [← hE]
  exact isInterpolating_iff_isRiesz h Z

/-- The equivalent definition with the Gram matrices, which are uniformly bounded and uniformly
bounded below in `ℓ²`. -/
theorem isInterpolating_iff_gramMatrix (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ)
    {B : ℝ → M → M → ℝ} (hB : ∀ L, IsReproducingKernel μ (eigenspaces I M L) (B L))
    (Z : TriangularFamily M) :
    IsInterpolating μ (eigenspaces I M) Z ↔ ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L →
      HasTwoSidedBound (gramMatrix μ fun j z ↦ normalizedKernel μ (B L) z (Z.pt L j)) C := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  obtain rfl := isVolume_iff.1 hμ
  obtain ⟨S, hS⟩ := exists_isLaplace I M
  have h := hS.isLocalized hm
  have hE : S.E = eigenspaces I M := (funext hS.E_eq).trans (eigenspaces_eq I M).symm
  have hB' : B = S.K := funext fun L ↦
    isReproducingKernel_iff.1 (by rw [hE]; exact hB L)
  subst hB'
  rw [← hE]
  rw [isInterpolating_iff_isRiesz h Z]
  refine exists_congr fun C ↦ and_congr_right fun hC ↦ forall₂_congr fun L _ ↦ ?_
  refine isRiesz_iff_gramMatrix (fun i j ↦ ?_) hC
  have hc : ∀ w, Continuous fun z ↦
      normalizedKernel (TauCeti.riemannianVolume I M) (S.K L) z w := fun w ↦
    (continuous_finsetSum _ fun k _ ↦ (S.continuous_φ k).mul continuous_const).div_const _
  exact ((hc _).mul (continuous_star.comp (hc _))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The right hand inequality of (2.2) holds exactly for the finite unions of uniformly separated
arrays. -/
theorem riesz_upper_iff_finiteUnionSeparated (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ)
    {B : ℝ → M → M → ℝ} (hB : ∀ L, IsReproducingKernel μ (eigenspaces I M L) (B L))
    (Z : TriangularFamily M) :
    (∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ a : Fin (Z.card L) → ℝ,
      ∫ z, (∑ j, a j * normalizedKernel μ (B L) z (Z.pt L j)) ^ 2 ∂μ ≤ C * ∑ j, a j ^ 2) ↔
      Z.FiniteUnionSeparated := by
  obtain rfl := isVolume_iff.1 hμ
  obtain ⟨S, hS⟩ := exists_isLaplace I M
  have h := hS.isLocalized hm
  have hE : S.E = eigenspaces I M := (funext hS.E_eq).trans (eigenspaces_eq I M).symm
  have hB' : B = S.K := funext fun L ↦
    isReproducingKernel_iff.1 (by rw [hE]; exact hB L)
  subst hB'
  exact riesz_upper_iff h Z

/-- Interpolating arrays are uniformly separated. -/
theorem uniformlySeparated_of_isInterpolating (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ)
    {Z : TriangularFamily M} (hZ : IsInterpolating μ (eigenspaces I M) Z) :
    Z.UniformlySeparated := by
  obtain rfl := isVolume_iff.1 hμ
  obtain ⟨S, hS⟩ := exists_isLaplace I M
  have h := hS.isLocalized hm
  have hE : S.E = eigenspaces I M := (funext hS.E_eq).trans (eigenspaces_eq I M).symm
  exact h.proposition1 (by rw [hE]; exact hZ)

/-- **Proposition 2.13.** The points `z_j` are separated by `s / L`. The exponent is a natural
number; the paper does not say it. -/
theorem proposition2_13 (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ) {N : ℕ} (hN : finrank ℝ E < N)
    {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, ∀ L : ℝ, 1 ≤ L → ∀ (n : ℕ) (z : Fin n → M),
      (∀ i j, i ≠ j → s / L ≤ dist (z i) (z j)) → ∀ x : M,
        ∑ j, 1 / (1 + L * dist x (z j)) ^ N ≤ C := by
  obtain rfl := isVolume_iff.1 hμ
  obtain ⟨S, hS⟩ := exists_isLaplace I M
  obtain ⟨C, _, hC⟩ := (hS.isLocalized hm).exists_sum_decay_le hN hs
  refine ⟨C, fun L hL n z hz x ↦ ?_⟩
  simpa [dist_comm x, dist_nonneg] using hC L hL n z hz 0 le_rfl x

section Kernels

variable {S : SpectralSystem M μ}

variable (I) in
omit [Nonempty M] [IsRiemannianManifold I M] in
/-- The Riemannian volume of a compact manifold is finite. -/
private theorem isFiniteMeasure_of_isVolume (hμ : IsVolume I μ) :
    IsFiniteMeasure μ := by
  obtain rfl := isVolume_iff.1 hμ
  infer_instance

omit [Nonempty M] in
/-- The orthogonal projection of `f` on `E_L`. -/
private theorem exists_projection [IsFiniteMeasure μ] (T : SpectralSystem M μ) (f : M → ℝ)
    (hf : MemLp f 2 μ) (L : ℝ) : ∃ g ∈ T.E L,
      ∫ x, g x ^ 2 ∂μ = ∑ i ∈ T.idx L, T.coef f i ^ 2 ∧
      ∀ h ∈ T.E L, ∫ x, g x * h x ∂μ = ∫ x, f x * h x ∂μ := by
  set g : M → ℝ := fun z ↦ ∑ i ∈ T.idx L, T.coef f i * T.φ i z with hg
  have hgm : g ∈ T.E L := T.sum_mem_E _
  have hgc : ∀ i ∈ T.idx L, T.coef g i = T.coef f i := fun i hi ↦ by
    rw [hg, T.coef_sum, ite_eq_left (T.mem_idx.1 hi)]
  have hpair : ∀ h ∈ T.E L, ∀ u : M → ℝ, MemLp u 2 μ →
      ∫ x, u x * h x ∂μ = ∑ i ∈ T.idx L, T.coef h i * T.coef u i := by
    intro h hh u hu
    have e : (fun x ↦ u x * h x) =
        fun x ↦ ∑ i ∈ T.idx L, T.coef h i * (u x * T.φ i x) := by
      funext x
      rw [T.eq_sum_coef hh x, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hint : ∀ i, Integrable (fun x ↦ u x * T.φ i x) μ := fun i ↦
      MemLp.integrable_mul (p := 2) (q := 2) hu
        ((T.continuous_φ i).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    rw [e, integral_finsetSum _ fun i _ ↦ (hint i).const_mul _]
    simp only [integral_const_mul, SpectralSystem.coef]
  have hgL : MemLp g 2 μ := (T.continuous_of_mem_E hgm).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  refine ⟨g, hgm, ?_, fun h hh ↦ ?_⟩
  · rw [T.integral_sq_eq_sum hgm]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hgc i hi]
  · rw [hpair h hh g hgL, hpair h hh f hf]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hgc i hi]

omit [CompactSpace M] [Nonempty M] [BorelSpace M] in
/-- Every finite set of indices is in some `T.idx L`. -/
private theorem exists_subset_idx (T : SpectralSystem M μ) (F : Finset T.ι) :
    ∃ L₀, ∀ L, L₀ ≤ L → F ⊆ T.idx L := by
  obtain ⟨L₀, hL₀⟩ := (F.image T.lam).bddAbove
  exact ⟨L₀, fun L hL i hi ↦ T.mem_idx.2 ((hL₀ (Finset.mem_image_of_mem _ hi)).trans hL)⟩

omit [Nonempty M] in
/-- Completeness of an orthonormal system only depends on the spaces `E_L`. -/
private theorem isComplete_of_E_eq [IsFiniteMeasure μ] {S' : SpectralSystem M μ}
    (hE : ∀ L, S.E L = S'.E L) (hc : S'.IsComplete) : S.IsComplete := by
  intro f hf
  -- the sum of the squares of the coefficients up to `L` is the same for both systems
  have key : ∀ L, ∑ i ∈ S.idx L, S.coef f i ^ 2 = ∑ i ∈ S'.idx L, S'.coef f i ^ 2 := by
    intro L
    obtain ⟨g, hg, hg2, hgp⟩ := exists_projection S f hf L
    obtain ⟨g', hg', hg'2, hg'p⟩ := exists_projection S' f hf L
    rw [← hE] at hg' hg'p
    suffices g = g' by rw [← hg2, ← hg'2, this]
    have hd := Submodule.sub_mem _ hg hg'
    have h0 : ∫ x, (g - g') x ^ 2 ∂μ = 0 := by
      have i1 := S.integrable_mul_of_mem_E L _ hg _ hd
      have i2 := S.integrable_mul_of_mem_E L _ hg' _ hd
      have e : (fun x ↦ (g - g') x ^ 2) = fun x ↦ g x * (g - g') x - g' x * (g - g') x := by
        funext x
        simp only [Pi.sub_apply]
        ring
      rw [e, integral_sub i1 i2, hgp _ hd, hg'p _ hd, sub_self]
    exact sub_eq_zero.1 (S.eq_zero_of_integral_sq_nonpos hd h0.le)
  have hS' := hc f hf
  refine hasSum_of_isLUB_of_nonneg _ (fun i ↦ sq_nonneg _) ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨F, rfl⟩
    obtain ⟨L, hL⟩ := exists_subset_idx S F
    refine (Finset.sum_le_sum_of_subset_of_nonneg (hL L le_rfl) fun i _ _ ↦ sq_nonneg _).trans ?_
    rw [key]
    exact sum_le_hasSum _ (fun i _ ↦ sq_nonneg _) hS'
  · refine le_of_tendsto' hS' fun F ↦ ?_
    obtain ⟨L, hL⟩ := exists_subset_idx S' F
    refine (Finset.sum_le_sum_of_subset_of_nonneg (hL L le_rfl) fun i _ _ ↦ sq_nonneg _).trans ?_
    rw [← key]
    exact hb ⟨S.idx L, rfl⟩

/-- The estimates of spectral geometry hold for every orthonormal basis of eigenfunctions. -/
theorem IsEigenbasis.isLocalized (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ)
    (hS : IsEigenbasis I S) : S.IsLocalized (finrank ℝ E) := by
  obtain rfl := isVolume_iff.1 hμ
  obtain ⟨S', hS'⟩ := exists_isLaplace I M
  have hE : ∀ L, S.E L = S'.E L := fun L ↦ by rw [hS.span_eq, hS'.E_eq, eigenspaces_eq]
  exact SpectralSystem.IsLaplace.isLocalized (I := I)
    ⟨hS.contMDiff,
      fun i x ↦ by rw [← BL.laplacian_eq (hS.contMDiff i)]; exact hS.laplacian_eq i x,
      isComplete_of_E_eq hE hS'.complete⟩ hm

/-- **The estimate (2.3)** of the Bochner–Riesz type kernels. The exponent `N` is arbitrary. -/
theorem estimate2_3 (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ) (hS : IsEigenbasis I S) {ε : ℝ}
    {β : ℝ → ℝ} (hβ : IsCutoff ε β) (N : ℕ) :
    ∃ C : ℝ, ∀ L : ℝ, 1 ≤ L → ∀ z w : M,
      |S.kernel β L z w| ≤ C * L ^ finrank ℝ E / (1 + L * dist z w) ^ N := by
  obtain ⟨C, _, hC⟩ := (hS.isLocalized hm hμ).kernel_decay β hβ.toIsMultiplier N
  exact ⟨C, hC⟩

/-- **The estimate (2.6)** of the Gram matrix of the normalized kernels. -/
theorem estimate2_6 (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ) (hS : IsEigenbasis I S) {ε : ℝ}
    (hε : ε ≤ 1) {β : ℝ → ℝ} (hβ : IsCutoff ε β) (N : ℕ) :
    ∃ C : ℝ, ∀ L : ℝ, 1 ≤ L → ∀ w w' : M,
      |∫ z, normalizedKernel μ (S.kernel β L) z w * normalizedKernel μ (S.kernel β L) z w' ∂μ| ≤
        C / (1 + L * dist w w') ^ N := by
  have := isFiniteMeasure_of_isVolume I hμ
  obtain ⟨C, _, hC⟩ := exists_abs_gram_le (hS.isLocalized hm hμ) hε hβ N
  exact ⟨C, hC⟩

/-- **Lemma 2.11.** For a proportion `1 - η` of points and a cut-off parameter `ε ≤ ε₀(η)`, for `L`
large, there are at least `(1 - η) dim E_L` points whose normalized kernels are a Riesz
sequence, with uniform constants. -/
theorem lemma2_11 (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ)
    (hM : IsAdmissible (eigenspaces I M)) (hS : IsEigenbasis I S) {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧ ∀ ε ≤ ε₀, ∀ β : ℝ → ℝ, IsCutoff ε β →
      ∃ C L₀ : ℝ, 0 < C ∧ ∀ L : ℝ, L₀ ≤ L → ∃ (n : ℕ) (z : Fin n → M),
        (1 - η) * finrank ℝ (eigenspaces I M L) ≤ n ∧
        IsRiesz μ (fun j x ↦ normalizedKernel μ (S.kernel β L) x (z j)) C := by
  have := isFiniteMeasure_of_isVolume I hμ
  have hE : S.E = eigenspaces I M := funext hS.span_eq
  obtain ⟨ε₀, h0, h1, H⟩ := exists_riesz_sequence (hS.isLocalized hm hμ) (by rw [hE]; exact hM) hη
  refine ⟨ε₀, h0, h1, fun ε hε β hβ ↦ ?_⟩
  obtain ⟨C, _, L₀, hC, _, _, H'⟩ := H ε hε β hβ
  refine ⟨C, L₀, hC, fun L hL ↦ ?_⟩
  obtain ⟨n, z, hn, _, _, hr⟩ := H' L hL
  exact ⟨n, z, hE ▸ hn, hr⟩

end Kernels

end UBP
