/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Manifold.Setup
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Eigenbasis
public import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Admissible manifolds

General facts on the product property (20) of Definition 7: an equivalent form for all pairs of
frequencies, products of admissible manifolds, and quotients of admissible manifolds.

## Implementation notes

* The quotient argument (`mem_bandlimited_of_comp`) applies a polynomial in the Laplacian to smooth
  functions and uses Lagrange interpolation; it needs no compactness of `M`.
* NOTEBOOK: the paper takes `C = 2 max (C₁, C₂)` for a product. The factors can have frequencies
  `p < 1`, or `p' > p`, where (20) says nothing; the constant obtained here depends also on the
  first positive eigenvalues of the factors.
-/

@[expose] public section

open MeasureTheory Module Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold InnerProductSpace

namespace BL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace G N]
    [IsManifold J ∞ N]
  [RiemannianBundle (fun x : N ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ F (fun x : N ↦ TangentSpace J x)]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

omit [T2Space M] [CompactSpace M] [I.Boundaryless] in
/-- The spaces `E_L` increase with `L`. -/
theorem bandlimited_mono {L L' : ℝ} (h : L ≤ L') : bandlimited I M L ≤ bandlimited I M L' :=
  Submodule.span_mono fun _ ⟨hu, l, hl, hlL, heq⟩ ↦ ⟨hu, l, hl, hlL.trans h, heq⟩

omit [T2Space M] [CompactSpace M] [I.Boundaryless] in
/-- A smooth eigenfunction of frequency `l ≤ L` belongs to `E_L`. -/
theorem mem_bandlimited_of_eigen {u : M → ℝ} {l L : ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hl : 0 ≤ l) (hlL : l ≤ L) (heq : ∀ x, laplaceBeltrami I u x = -l ^ 2 * u x) :
    u ∈ bandlimited I M L :=
  Submodule.subset_span ⟨hu, l, hl, hlL, heq⟩

/-- The smooth functions on `M`, as a subspace of all functions. -/
private def smoothFns (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] : Submodule ℝ (M → ℝ) where
  carrier := {u : M → ℝ | ContMDiff I 𝓘(ℝ) ∞ u}
  zero_mem' := contMDiff_const
  add_mem' hu hv := hu.add hv
  smul_mem' c _ hu := (contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := c)).smul hu

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Membership in `smoothFns` is smoothness. -/
private theorem mem_smoothFns {u : M → ℝ} : u ∈ smoothFns I M ↔ ContMDiff I 𝓘(ℝ) ∞ u :=
  Iff.rfl

/-- The Laplacian as an endomorphism of the smooth functions (no compactness assumed). -/
private noncomputable def lapEnd (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    Module.End ℝ (smoothFns I M) where
  toFun u := ⟨laplaceBeltrami I (u.val : M → ℝ),
    contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) (I := I) (by simp) (by simp)
      (mem_smoothFns.1 u.property)⟩
  map_add' u v := Subtype.ext <| funext fun x ↦
    laplaceBeltrami_add I ((mem_smoothFns.1 u.property).of_le (by simp))
      ((mem_smoothFns.1 v.property).of_le (by simp)) x
  map_smul' c u := Subtype.ext <| funext fun x ↦
    laplaceBeltrami_smul I c ((mem_smoothFns.1 u.property).of_le (by simp)) x

/-- A harmonic function on a compact manifold has zero gradient. -/
private theorem mgradient_eq_zero_of_harmonic [MeasurableSpace M] [BorelSpace M] {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 2 u) (hΔ : ∀ x, laplaceBeltrami I u x = 0) (x : M) :
    mgradient I u x = 0 := by
  -- Provenance: `TauCeti.Geometry.Manifold.Riemannian.Harmonic` (Apache-2.0), which is not
  -- among the compiled modules.
  have hcont : Continuous fun y ↦ ‖mgradient I u y‖ ^ 2 :=
    continuous_norm_sq_mgradient (hu.of_le one_le_two)
  have hint := integral_mul_laplaceBeltrami (hu.of_le one_le_two)
    (HasCompactSupport.of_compactSpace u) hu
  simp only [hΔ, mul_zero, integral_zero, real_inner_self_eq_norm_sq, zero_eq_neg] at hint
  have hae := (integral_eq_zero_iff_of_nonneg (fun y ↦ sq_nonneg ‖mgradient I u y‖)
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hint
  have hzero := congrFun ((hcont.ae_eq_iff_eq _ continuous_zero).mp hae) x
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)

/-- The product property holds for all the pairs of frequencies: `E_a · E_b ⊆ E_{a + C b}`. In the
passage from (20) the constant depends on the first positive eigenvalue. -/
theorem isAdmissible_iff_forall_add :
    IsAdmissible (bandlimited I M) ↔ ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      ∀ f ∈ bandlimited I M a, ∀ g ∈ bandlimited I M b, f * g ∈ bandlimited I M (a + C * b) := by
  constructor
  swap
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, fun ε hε _ L hL f hf g hg ↦ ?_⟩
    have := h L (ε * L) (by linarith) (by positivity) f hf g hg
    rwa [show L + C * (ε * L) = L * (1 + C * ε) by ring] at this
  rintro ⟨C₀, hC₀, h20⟩
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨S, hS⟩ := exists_isLaplace I M
  -- the smallest positive frequency
  let T : Finset ℝ := insert 1 (((S.idx 1).image S.lam).filter (0 < ·))
  have hT : T.Nonempty := Finset.insert_nonempty _ _
  set l₁ := T.min' hT with hl₁def
  have hl₁ : 0 < l₁ := by
    rw [hl₁def, Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact one_pos
    · exact (Finset.mem_filter.1 hy).2
  have hgap : ∀ i, S.lam i < l₁ → S.lam i ≤ 0 := by
    intro i hi
    by_contra hpos
    have h1 : l₁ ≤ 1 := T.min'_le _ (Finset.mem_insert_self _ _)
    have hmem : S.lam i ∈ T := by
      refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨?_, not_le.1 hpos⟩)
      refine Finset.mem_image_of_mem _ ?_
      rw [SpectralSystem.idx, Set.Finite.mem_toFinset]
      exact (hi.trans_le h1).le
    exact absurd (T.min'_le _ hmem) (not_le.2 hi)
  refine ⟨C₀ + 4 + 2 / l₁, by positivity, fun a b ha hb f hf g hg ↦ ?_⟩
  have hC : 0 ≤ C₀ + 4 + 2 / l₁ := by positivity
  rcases lt_or_ge b l₁ with hbl | hbl
  · have hg0 : g ∈ bandlimited I M 0 := by
      rw [← hS.E_eq] at hg ⊢
      refine Submodule.span_mono (Set.image_mono fun i hi ↦ ?_) hg
      exact hgap i (lt_of_le_of_lt hi hbl)
    have hgs := contMDiff_of_mem_bandlimited hg0
    have hΔg : ∀ x, laplaceBeltrami I g x = 0 := by
      clear hgs hg
      suffices ContMDiff I 𝓘(ℝ) ∞ g ∧ ∀ x, laplaceBeltrami I g x = 0 from this.2
      induction hg0 using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨hu, l, hl, hl0, heq⟩ := hu
        obtain rfl : l = 0 := le_antisymm hl0 hl
        exact ⟨hu, fun x ↦ by simp [heq x]⟩
      | zero => exact ⟨contMDiff_const, fun x ↦ laplaceBeltrami_zero I x⟩
      | add u v _ _ hu hv =>
        refine ⟨hu.1.add hv.1, fun x ↦ ?_⟩
        rw [laplaceBeltrami_add I (hu.1.of_le (by simp)) (hv.1.of_le (by simp)), hu.2, hv.2,
          add_zero]
      | smul c u _ hu =>
        refine ⟨(contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := c)).smul hu.1, fun x ↦ ?_⟩
        rw [laplaceBeltrami_smul I c (hu.1.of_le (by simp)), hu.2, mul_zero]
    have hgrad : ∀ x, mgradient I g x = 0 :=
      mgradient_eq_zero_of_harmonic (hgs.of_le (by simp)) hΔg
    have key : bandlimited I M a ≤
        (bandlimited I M a).comap (LinearMap.mulRight ℝ g) := by
      refine Submodule.span_le.2 fun u ⟨hu, l, hl, hla, heq⟩ ↦ ?_
      refine mem_bandlimited_of_eigen (hu.mul hgs) hl hla fun x ↦ ?_
      change laplaceBeltrami I (u * g) x = -l ^ 2 * (u x * g x)
      rw [laplaceBeltrami_mul I (hu.of_le (by simp)) (hgs.of_le (by simp)), hΔg, hgrad, heq,
        inner_zero_right]
      ring
    exact bandlimited_mono (le_add_of_nonneg_right (mul_nonneg hC hb)) (key hf)
  have hb0 : 0 < b := hl₁.trans_le hbl
  have main : ∀ L : ℝ, 1 ≤ L → 2 * b ≤ L → a ≤ L → f * g ∈ bandlimited I M (L + C₀ * b) := by
    intro L hL hbL haL
    have hL0 : 0 < L := by linarith
    have hε : b / L < 1 := by rw [div_lt_one hL0]; linarith
    have := h20 (b / L) (div_pos hb0 hL0) hε L hL f (bandlimited_mono haL hf) g
      (by rwa [div_mul_cancel₀ b hL0.ne'])
    rwa [show L * (1 + C₀ * (b / L)) = L + C₀ * b by field_simp] at this
  by_cases hcase : max (2 * b) 1 ≤ a
  · have h1 := le_of_max_le_left hcase
    have h2 := le_of_max_le_right hcase
    refine bandlimited_mono ?_ (main a h2 h1 le_rfl)
    have : C₀ * b ≤ (C₀ + 4 + 2 / l₁) * b := by
      refine mul_le_mul_of_nonneg_right ?_ hb
      have : 0 ≤ 2 / l₁ := by positivity
      linarith
    linarith
  · push Not at hcase
    have hm1 := le_max_left (2 * b) 1
    have hm2 := le_max_right (2 * b) 1
    refine bandlimited_mono ?_ (main (2 * max (2 * b) 1) (by linarith) (by linarith)
      (by linarith))
    have h2 : 2 ≤ 2 / l₁ * b := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl₁]
      linarith
    have h3 : max (2 * b) 1 ≤ 2 * b + 1 := max_le (by linarith) (by linarith)
    have : (C₀ + 4 + 2 / l₁) * b = C₀ * b + 4 * b + 2 / l₁ * b := by ring
    linarith

omit [T2Space M] [CompactSpace M] [I.Boundaryless] [J.Boundaryless] [T2Space N]
  [CompactSpace N] in
/-- A tensor product of band-limited functions is band-limited on the product. -/
private theorem tensor_mem_bandlimited {r r' R : ℝ} (hR : 0 ≤ R) (hsum : r ^ 2 + r' ^ 2 ≤ R ^ 2)
    {f : M → ℝ} (hf : f ∈ bandlimited I M r) {g : N → ℝ} (hg : g ∈ bandlimited J N r') :
    (fun z : M × N ↦ f z.1 * g z.2) ∈ bandlimited (I.prod J) (M × N) R := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨hf, l, hl, hlr, hfe⟩ := hf
      obtain ⟨hg, l', hl', hlr', hge⟩ := hg
      have hle : l ^ 2 + l' ^ 2 ≤ R ^ 2 := by
        have h1 := pow_le_pow_left₀ hl hlr 2
        have h2 := pow_le_pow_left₀ hl' hlr' 2
        linarith
      refine mem_bandlimited_of_eigen (l := Real.sqrt (l ^ 2 + l' ^ 2))
        ((hf.comp contMDiff_fst).mul (hg.comp contMDiff_snd)) (Real.sqrt_nonneg _)
        (Real.sqrt_le_iff.2 ⟨hR, hle⟩) fun z ↦ ?_
      rw [Real.sq_sqrt (by positivity),
        laplaceBeltrami_prod_mul (hf.of_le (by simp)).contMDiffAt
          (hg.of_le (by simp)).contMDiffAt, hfe, hge]
      ring
    | zero =>
      simp only [Pi.zero_apply, mul_zero]
      exact zero_mem _
    | add g g' _ _ ih ih' =>
      simp only [Pi.add_apply, mul_add]
      exact add_mem ih ih'
    | smul c g _ ih =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
      exact Submodule.smul_mem _ c ih
  | zero =>
    simp only [Pi.zero_apply, zero_mul]
    exact zero_mem _
  | add f f' _ _ ih ih' =>
    simp only [Pi.add_apply, add_mul]
    exact add_mem ih ih'
  | smul c f _ ih =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact Submodule.smul_mem _ c ih

/-- A product of admissible manifolds is admissible. -/
theorem IsAdmissible.prod (hM : IsAdmissible (bandlimited I M))
    (hN : IsAdmissible (bandlimited J N)) :
    IsAdmissible (bandlimited (I.prod J) (M × N)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := isAdmissible_iff_forall_add.1 hM
  obtain ⟨C₂, -, h₂⟩ := isAdmissible_iff_forall_add.1 hN
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : SecondCountableTopology G := J.secondCountableTopology
  have : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact G N
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let _ : MeasurableSpace N := borel N
  have : BorelSpace N := ⟨rfl⟩
  set C := max C₁ C₂
  have hC : 0 < C := lt_max_of_lt_left hC₁
  obtain ⟨s, b, μ, u, hb, hu, hμ, hμ0, -⟩ :=
    SobolevH1.exists_hilbertBasis_smoothLaplaceBeltrami_eq_neg_smul (I := I) (M := M)
  obtain ⟨t, b', ν, v, hb', hv, hν, hν0, -⟩ :=
    SobolevH1.exists_hilbertBasis_smoothLaplaceBeltrami_eq_neg_smul (I := J) (M := N)
  replace hu (i : s) : SobolevH1.toLp (SobolevH1.ofSmooth (u i)) = b i := by rw [hb, hu]
  replace hv (j : t) : SobolevH1.toLp (SobolevH1.ofSmooth (v j)) = b' j := by rw [hb', hv]
  -- the products of eigenfunctions span the spaces of the product
  let gens : ℝ → Set (M × N → ℝ) := fun L ↦ {w | ∃ (i : s) (j : t),
    μ i + ν j ≤ L ^ 2 ∧ w = fun z ↦ u i z.1 * v j z.2}
  have span_gens : ∀ L, bandlimited (I.prod J) (M × N) L ≤ Submodule.span ℝ (gens L) := by
    intro L
    refine Submodule.span_le.2 fun w ⟨hw, l, hl, hlL, heq⟩ ↦ ?_
    let w' : C^∞⟮I.prod J, M × N; ℝ⟯ := ⟨w, hw⟩
    have hmem : w' ∈ Module.End.eigenspace (smoothLaplaceBeltrami (I.prod J) (M × N))
        (-(l ^ 2)) := by
      exact mem_eigenspace_smoothLaplaceBeltrami_iff.2 heq
    rw [SobolevH1.eigenspace_smoothLaplaceBeltrami_prod_eq_span hu hv hμ hν] at hmem
    let ev : C^∞⟮I.prod J, M × N; ℝ⟯ →ₗ[ℝ] (M × N → ℝ) :=
      { toFun := fun f ↦ f
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have := Submodule.mem_map_of_mem (f := ev) hmem
    rw [Submodule.map_span] at this
    refine Submodule.span_le.2 ?_ this
    rintro _ ⟨_, ⟨ij, hij, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨ij.1, ij.2, ?_, rfl⟩
    rw [show μ ij.1 + ν ij.2 = l ^ 2 from hij]
    exact pow_le_pow_left₀ hl hlL 2
  refine ⟨C, hC, fun ε hε _ L hL f hf g hg ↦ ?_⟩
  have key : Submodule.span ℝ (gens L) * Submodule.span ℝ (gens (ε * L)) ≤
      bandlimited (I.prod J) (M × N) (L * (1 + C * ε)) := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, j, hij, rfl⟩, _, ⟨i', j', hij', rfl⟩, rfl⟩
    have eig : ∀ i, (u i : M → ℝ) ∈ bandlimited I M (Real.sqrt (μ i)) := fun i ↦
      mem_bandlimited_of_eigen (u i).contMDiff (Real.sqrt_nonneg _) le_rfl fun x ↦ by
        rw [Real.sq_sqrt (hμ0 i)]
        simpa [smoothLaplaceBeltrami_apply] using DFunLike.congr_fun (hμ i) x
    have eig' : ∀ j, (v j : N → ℝ) ∈ bandlimited J N (Real.sqrt (ν j)) := fun j ↦
      mem_bandlimited_of_eigen (v j).contMDiff (Real.sqrt_nonneg _) le_rfl fun x ↦ by
        rw [Real.sq_sqrt (hν0 j)]
        simpa [smoothLaplaceBeltrami_apply] using DFunLike.congr_fun (hν j) x
    set p := Real.sqrt (μ i) with hp
    set p' := Real.sqrt (μ i') with hp'
    set q := Real.sqrt (ν j) with hq
    set q' := Real.sqrt (ν j') with hq'
    have hp0 : 0 ≤ p := Real.sqrt_nonneg _
    have hp'0 : 0 ≤ p' := Real.sqrt_nonneg _
    have hq0 : 0 ≤ q := Real.sqrt_nonneg _
    have hq'0 : 0 ≤ q' := Real.sqrt_nonneg _
    have hM' : (u i : M → ℝ) * u i' ∈ bandlimited I M (p + C * p') :=
      bandlimited_mono (by have := le_max_left C₁ C₂; gcongr)
        (h₁ p p' hp0 hp'0 _ (eig i) _ (eig i'))
    have hN' : (v j : N → ℝ) * v j' ∈ bandlimited J N (q + C * q') :=
      bandlimited_mono (by have := le_max_right C₁ C₂; gcongr)
        (h₂ q q' hq0 hq'0 _ (eig' j) _ (eig' j'))
    have s1 : p ^ 2 + q ^ 2 ≤ L ^ 2 := by
      rwa [hp, hq, Real.sq_sqrt (hμ0 i), Real.sq_sqrt (hν0 j)]
    have s2 : p' ^ 2 + q' ^ 2 ≤ (ε * L) ^ 2 := by
      rwa [hp', hq', Real.sq_sqrt (hμ0 i'), Real.sq_sqrt (hν0 j')]
    have cs : p * p' + q * q' ≤ L * (ε * L) := by
      refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
      calc (p * p' + q * q') ^ 2 ≤ (p ^ 2 + q ^ 2) * (p' ^ 2 + q' ^ 2) := by
            nlinarith [sq_nonneg (p * q' - q * p')]
        _ ≤ L ^ 2 * (ε * L) ^ 2 := by gcongr
        _ = (L * (ε * L)) ^ 2 := by ring
    have mink : (p + C * p') ^ 2 + (q + C * q') ^ 2 ≤ (L * (1 + C * ε)) ^ 2 := by
      have e1 := mul_le_mul_of_nonneg_left cs (by positivity : 0 ≤ 2 * C)
      have e2 := mul_le_mul_of_nonneg_left s2 (sq_nonneg C)
      nlinarith only [s1, e1, e2]
    have := tensor_mem_bandlimited (R := L * (1 + C * ε)) (by positivity) mink hM' hN'
    have e : ((fun z : M × N ↦ u i z.1 * v j z.2) * fun z ↦ u i' z.1 * v j' z.2) =
        fun z ↦ (⇑(u i) * ⇑(u i')) z.1 * (⇑(v j) * ⇑(v j')) z.2 := by
      funext z
      simp only [Pi.mul_apply]
      ring
    change (fun z : M × N ↦ u i z.1 * v j z.2) * (fun z ↦ u i' z.1 * v j' z.2) ∈ _
    rwa [e]
  exact key (Submodule.mul_mem_mul (span_gens L hf) (span_gens (ε * L) hg))

omit [T2Space N] [CompactSpace N] [J.Boundaryless] in
/-- A function of `E_L` is killed by a polynomial in the Laplacian whose roots are among the `-l²`,
`0 ≤ l ≤ L`. -/
private theorem exists_aeval_lapEnd_eq_zero {L : ℝ} {v : N → ℝ} (hv : v ∈ bandlimited J N L) :
    ∃ (w : smoothFns J N) (Λ : Finset ℝ), w.val = v ∧
      (∀ a ∈ Λ, ∃ l : ℝ, 0 ≤ l ∧ l ≤ L ∧ l ^ 2 = a) ∧
      Polynomial.aeval (lapEnd J N) (∏ a ∈ Λ, (Polynomial.X + Polynomial.C a)) w = 0 := by
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨hw, l, hl, hlL, heq⟩ := hw
    refine ⟨⟨w, mem_smoothFns.2 hw⟩, {l ^ 2}, rfl, fun a ha ↦ ?_, ?_⟩
    · rw [Finset.mem_singleton] at ha
      exact ⟨l, hl, hlL, ha.symm⟩
    · rw [Finset.prod_singleton, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
        LinearMap.add_apply, Module.algebraMap_end_apply]
      refine Subtype.ext <| funext fun x ↦ ?_
      change laplaceBeltrami J w x + l ^ 2 * w x = 0
      rw [heq]
      ring
  | zero => exact ⟨0, ∅, rfl, by simp, map_zero _⟩
  | add w₁ w₂ _ _ ih₁ ih₂ =>
    obtain ⟨z₁, Λ₁, e₁, f₁, k₁⟩ := ih₁
    obtain ⟨z₂, Λ₂, e₂, f₂, k₂⟩ := ih₂
    refine ⟨z₁ + z₂, Λ₁ ∪ Λ₂, by rw [Submodule.coe_add, e₁, e₂], fun a ha ↦ ?_, ?_⟩
    · rcases Finset.mem_union.1 ha with ha | ha
      exacts [f₁ a ha, f₂ a ha]
    have up : ∀ (Λ : Finset ℝ) (z : smoothFns J N), Λ ⊆ Λ₁ ∪ Λ₂ →
        Polynomial.aeval (lapEnd J N) (∏ a ∈ Λ, (Polynomial.X + Polynomial.C a)) z = 0 →
        Polynomial.aeval (lapEnd J N)
          (∏ a ∈ Λ₁ ∪ Λ₂, (Polynomial.X + Polynomial.C a)) z = 0 := by
      intro Λ z hsub hz
      rw [← Finset.prod_sdiff hsub, map_mul, mul_apply_eq_comp, hz, map_zero]
    rw [map_add, up Λ₁ z₁ Finset.subset_union_left k₁,
      up Λ₂ z₂ Finset.subset_union_right k₂, add_zero]
  | smul c w _ ih =>
    obtain ⟨z, Λ, e, fr, k⟩ := ih
    exact ⟨c • z, Λ, by rw [Submodule.coe_smul, e], fr, by rw [map_smul, k, smul_zero]⟩

omit [T2Space M] [CompactSpace M] [I.Boundaryless] [J.Boundaryless] [T2Space N]
  [CompactSpace N] in
/-- A smooth function is in `E_L` if its composition with a map `p` onto `M` that commutes with the
Laplacians is in the space `E_L` of `N`. -/
theorem mem_bandlimited_of_comp {p : N → M} (hp : ContMDiff J I ∞ p) (hsurj : Function.Surjective p)
    (hΔ : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f →
      ∀ x, laplaceBeltrami J (f ∘ p) x = laplaceBeltrami I f (p x)) {L : ℝ}
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
      (h : f ∘ p ∈ bandlimited J N L) : f ∈ bandlimited I M L := by
  let pb : smoothFns I M →ₗ[ℝ] smoothFns J N :=
    { toFun := fun g ↦ ⟨(g.val : M → ℝ) ∘ p,
      (mem_smoothFns.1 g.property).comp hp⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have pb_inj : Function.Injective pb := fun g g' hgg ↦
    Subtype.ext <| hsurj.injective_comp_right <| congrArg Subtype.val hgg
  have inter : ∀ (P : Polynomial ℝ) g,
      Polynomial.aeval (lapEnd J N) P (pb g) = pb (Polynomial.aeval (lapEnd I M) P g) := by
    have base : ∀ g, lapEnd J N (pb g) = pb (lapEnd I M g) := fun g ↦
      Subtype.ext <| funext fun x ↦ hΔ g.val (mem_smoothFns.1 g.property) x
    have pow : ∀ (k : ℕ) g, (lapEnd J N ^ k) (pb g) = pb ((lapEnd I M ^ k) g) := by
      intro k
      induction k with
      | zero => intro g; rfl
      | succ k ih =>
        intro g
        rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, base, ih]
    intro P g
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => simp only [map_add, LinearMap.add_apply, hP, hQ]
    | monomial k c =>
      simp only [Polynomial.aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply,
        pow, map_smul]
  -- a polynomial in the Laplacian, with roots among the `-l²`, kills `f ∘ p`
  obtain ⟨w, Λ, hw, hfreq, hk⟩ := exists_aeval_lapEnd_eq_zero h
  set P : Polynomial ℝ := ∏ a ∈ Λ, (Polynomial.X + Polynomial.C a) with hPdef
  let F : smoothFns I M := ⟨f, mem_smoothFns.2 hf⟩
  have hwF : w = pb F := Subtype.ext hw
  have hF : Polynomial.aeval (lapEnd I M) P F = 0 := by
    refine pb_inj ?_
    rw [← inter, ← hwF, hk, map_zero]
  rcases Λ.eq_empty_or_nonempty with hΛ | hΛ
  · rw [hPdef, hΛ, Finset.prod_empty, map_one, one_apply_eq_self] at hF
    have : f = 0 := congrArg Subtype.val hF
    rw [this]
    exact zero_mem _
  have hinj : Set.InjOn (fun a : ℝ ↦ -a) Λ := neg_injective.injOn
  have hsum : F = ∑ a ∈ Λ, Polynomial.aeval (lapEnd I M) (Lagrange.basis Λ (fun a ↦ -a) a) F := by
    rw [← LinearMap.sum_apply, ← map_sum, Lagrange.sum_basis hinj hΛ, map_one,
      one_apply_eq_self]
  have hf' : f = ∑ a ∈ Λ,
      (Polynomial.aeval (lapEnd I M) (Lagrange.basis Λ (fun a ↦ -a) a) F).val := by
    have := congrArg (smoothFns I M).subtype hsum
    rwa [map_sum] at this
  rw [hf']
  refine sum_mem fun a ha ↦ ?_
  set z := Polynomial.aeval (lapEnd I M) (Lagrange.basis Λ (fun a ↦ -a) a) F with hz
  obtain ⟨l, hl, hlL, hla⟩ := hfreq a ha
  have hfac : ∃ c : ℝ, (Polynomial.X + Polynomial.C a) * Lagrange.basis Λ (fun a ↦ -a) a =
      Polynomial.C c * P := by
    refine ⟨∏ x ∈ Λ.erase a, (-a - -x)⁻¹, ?_⟩
    simp only [Lagrange.basis, Lagrange.basisDivisor, Finset.prod_mul_distrib, map_prod,
      map_neg, sub_neg_eq_add]
    rw [hPdef, ← Finset.mul_prod_erase Λ _ ha]
    ring
  obtain ⟨c, hc⟩ := hfac
  have hzero : lapEnd I M z + a • z = 0 := by
    have := congrArg (fun Q ↦ Polynomial.aeval (lapEnd I M) Q F) hc
    simpa only [map_mul, map_add, Polynomial.aeval_X, Polynomial.aeval_C, mul_apply_eq_comp,
      LinearMap.add_apply, Module.algebraMap_end_apply, ← hz, hF, smul_zero] using this
  refine mem_bandlimited_of_eigen (mem_smoothFns.1 z.property) hl hlL fun x ↦ ?_
  have := congrFun (congrArg Subtype.val hzero) x
  change laplaceBeltrami I z.val x + a * z.val x = 0 at this
  rw [hla]
  linarith

omit [T2Space M] [CompactSpace M] [I.Boundaryless] [J.Boundaryless] [T2Space N]
  [CompactSpace N] in
/-- Quotients of admissible manifolds. It applies to coverings by local isometries (real projective
spaces, the Klein bottle) and to Riemannian submersions with minimal fibres (the other projective
spaces). -/
theorem IsAdmissible.of_surjective {p : N → M}
    (hp : ContMDiff J I ∞ p) (hsurj : Function.Surjective p)
    (hΔ : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f →
      ∀ x, laplaceBeltrami J (f ∘ p) x = laplaceBeltrami I f (p x))
    (hN : IsAdmissible (bandlimited J N)) : IsAdmissible (bandlimited I M) := by
  obtain ⟨C, hC, h⟩ := hN
  have pull : ∀ L, ∀ f ∈ bandlimited I M L, f ∘ p ∈ bandlimited J N L := by
    intro L
    change bandlimited I M L ≤ (bandlimited J N L).comap (LinearMap.funLeft ℝ ℝ p)
    refine Submodule.span_le.2 fun u ⟨hu, l, hl, hlL, heq⟩ ↦ ?_
    refine mem_bandlimited_of_eigen (hu.comp hp) hl hlL fun x ↦ ?_
    change laplaceBeltrami J (u ∘ p) x = -l ^ 2 * u (p x)
    rw [hΔ u hu, heq]
  refine ⟨C, hC, fun ε hε hε1 L hL f hf g hg ↦ ?_⟩
  refine mem_bandlimited_of_comp hp hsurj hΔ
    ((contMDiff_of_mem_bandlimited hf).mul (contMDiff_of_mem_bandlimited hg)) ?_
  exact h ε hε hε1 L hL _ (pull _ f hf) _ (pull _ g hg)

end BL
