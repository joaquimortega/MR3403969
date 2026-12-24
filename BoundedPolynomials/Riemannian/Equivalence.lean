/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BoundedPolynomials.Riemannian.Kernels
public import BeurlingLandau.Interpolation
public import BeurlingLandau.Fekete

/-!
# Interpolating arrays and Riesz sequences

The equivalent definition (2.2) of the interpolating arrays by the normalized reproducing kernels,
the arrays that satisfy its right hand inequality, and Remark 2.9. Reference: J. Marzo,
J. Ortega-Cerdà, *Uniformly bounded orthonormal polynomials on the sphere*, Bull. London Math.
Soc. 47 (2015), 883–891.

Both directions of (2.2) use `‖K_L(·, w)‖₂² ≃ L^m ≃ dim E_L` and duality. From interpolation to
the Riesz sequence one pairs the interpolant with `∑ a_j k(·, z_j)`; conversely the interpolant is
obtained by inverting the Gram matrix.

## Implementation notes

* NOTEBOOK: the paper says that the right hand inequality of (2.2) holds if and only if the array
  is uniformly separated; it holds for finite unions of separated arrays (for instance, each point
  repeated twice).
-/

@[expose] public noncomputable section

open MeasureTheory Module BL

namespace UBP

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ] {S : SpectralSystem M μ} {m : ℕ}

omit [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ] in
/-- `S.K L` is symmetric. -/
private theorem K_comm (L : ℝ) (z w : M) : S.K L z w = S.K L w z :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- `‖K_L(·, w)‖₂² = K_L(w, w)`. -/
private theorem integral_K_left_sq (L : ℝ) (w : M) : ∫ x, S.K L x w ^ 2 ∂μ = S.K L w w := by
  rw [← S.integral_K_sq]
  simp only [K_comm L _ w]

/-- The norms `‖K_L(·, w)‖₂²` are comparable to `L^m` and to `dim E_L`. -/
private theorem exists_norm_bounds [Nonempty M] (h : S.IsLocalized m) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ L : ℝ, 1 ≤ L →
      (∀ w : M, 0 < ∫ x, S.K L x w ^ 2 ∂μ ∧
        c * finrank ℝ (S.E L) ≤ ∫ x, S.K L x w ^ 2 ∂μ ∧
        ∫ x, S.K L x w ^ 2 ∂μ ≤ C * finrank ℝ (S.E L)) := by
  obtain ⟨c, C, hc, hC, hd⟩ := h.exists_diag_bounds
  obtain ⟨ck, Ck, hck, hCk, hk⟩ := h.exists_finrank_bounds
  refine ⟨c / Ck, C / ck, div_pos hc hCk, div_pos hC hck, fun L hL w ↦ ?_⟩
  have hLm : 0 < L ^ m := pow_pos (one_pos.trans_le hL) m
  rw [integral_K_left_sq]
  refine ⟨(mul_pos hc hLm).trans_le (hd L hL w).1, le_trans ?_ (hd L hL w).1,
    (hd L hL w).2.trans ?_⟩
  · calc c / Ck * finrank ℝ (S.E L) ≤ c / Ck * (Ck * L ^ m) :=
          mul_le_mul_of_nonneg_left (hk L hL).2 (div_pos hc hCk).le
      _ = c * L ^ m := by field_simp
  · calc C * L ^ m = C / ck * (ck * L ^ m) := by field_simp
      _ ≤ C / ck * finrank ℝ (S.E L) :=
          mul_le_mul_of_nonneg_left (hk L hL).1 (div_pos hC hck).le

omit [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ] in
/-- The kernel `K_L(·, w)` belongs to `E_L`. -/
private theorem K_left_mem_E (L : ℝ) (w : M) : (fun z ↦ S.K L z w) ∈ S.E L := by
  simp only [K_comm L _ w]
  exact S.K_mem_E L w

/-- `S.K L` is a reproducing kernel of `E_L`. -/
private theorem isReproducingKernel_K (L : ℝ) : IsReproducingKernel μ (S.E L) (S.K L) := fun w ↦ by
  refine ⟨K_left_mem_E L w, fun f hf ↦ ?_⟩
  rw [S.reproducing hf w]
  exact integral_congr_ae (.of_forall fun z ↦ by simp only [K_comm L z w, mul_comm])

/-- `⟨f, ∑ a_j k(·, z_j)⟩ = ∑ a_j f(z_j) / ‖K(·, z_j)‖` for `f ∈ E_L`. -/
private theorem integral_mul_sum_K (L : ℝ) {n : ℕ} (z : Fin n → M)
    (a : Fin n → ℝ) {f : M → ℝ} (hf : f ∈ S.E L) :
    ∫ x, f x * ∑ j, a j * normalizedKernel μ (S.K L) x (z j) ∂μ =
      ∑ j, a j * (f (z j) / √(∫ y, S.K L y (z j) ^ 2 ∂μ)) := by
  rw [integral_mul_sum_normalizedKernel (fun j ↦ integrable_of_continuous_compact
    ((S.continuous_of_mem_E hf).mul (S.continuous_of_mem_E (K_left_mem_E L (z j))))) a]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(isReproducingKernel_K L (z j)).2 f hf]
  ring

/-- `S.K L` is the only reproducing kernel of `E_L`. -/
theorem isReproducingKernel_iff {L : ℝ} {B : M → M → ℝ} :
    IsReproducingKernel μ (S.E L) B ↔ B = S.K L := by
  have hK : IsReproducingKernel μ (S.E L) (S.K L) := isReproducingKernel_K L
  refine ⟨fun hB ↦ ?_, fun h ↦ h ▸ hK⟩
  funext z w
  have hd := Submodule.sub_mem _ (hB w).1 (hK w).1
  have h1 := (hB w).2 _ hd
  have h2 := (hK w).2 _ hd
  have h0 := S.eq_zero_of_integral_sq_nonpos hd (le_of_eq (by
    have i1 := S.integrable_mul_of_mem_E L _ hd _ (hB w).1
    have i2 := S.integrable_mul_of_mem_E L _ hd _ (hK w).1
    have := integral_sub i1 i2
    rw [h1, h2, sub_self] at this
    rw [← this]
    exact integral_congr_ae (.of_forall fun z ↦ by simp only [Pi.sub_apply]; ring)))
  have := congrFun h0 z
  simpa [sub_eq_zero] using this

/-- The right hand inequality of (2.2) characterizes the finite unions of separated arrays. (The
paper says separated arrays: NOTEBOOK.md.) -/
theorem riesz_upper_iff [Nonempty M] (h : S.IsLocalized m) (Z : TriangularFamily M) :
    (∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ a : Fin (Z.card L) → ℝ,
      ∫ z, (∑ j, a j * normalizedKernel μ (S.K L) z (Z.pt L j)) ^ 2 ∂μ ≤ C * ∑ j, a j ^ 2) ↔
      Z.FiniteUnionSeparated := by
  obtain ⟨c, C', hc, hC', hν⟩ := exists_norm_bounds h
  rw [h.theorem3 Z]
  constructor
  · rintro ⟨C, hC, H⟩
    refine ⟨C' * C, mul_pos hC' hC, fun L hL f hf ↦ ?_⟩
    have hk := h.finrank_E_pos hL
    set ν := fun j ↦ √(∫ y, S.K L y (Z.pt L j) ^ 2 ∂μ) with hνdef
    have hν0 : ∀ j, 0 < ν j := fun j ↦ Real.sqrt_pos.2 (hν L hL _).1
    set a := fun j ↦ f (Z.pt L j) / ν j with hadef
    set F := fun x ↦ ∑ j, a j * normalizedKernel μ (S.K L) x (Z.pt L j) with hFdef
    have hF : F ∈ S.E L := sum_mul_normalizedKernel_mem (fun j ↦ K_left_mem_E L (Z.pt L j)) a
    have hfF : ∫ x, f x * F x ∂μ = ∑ j, a j ^ 2 := by
      rw [hFdef, integral_mul_sum_K L _ a hf]
      exact Finset.sum_congr rfl fun j _ ↦ (sq (a j)).symm
    have hCS := sq_integral_mul_le_of_continuous (ν := μ) (S.continuous_of_mem_E hf)
      (S.continuous_of_mem_E hF)
    rw [hfF] at hCS
    have hI : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have key : ∑ j, a j ^ 2 ≤ C * ∫ x, f x ^ 2 ∂μ :=
      le_of_sq_le_mul_self (mul_nonneg hC.le hI)
        ((hCS.trans (mul_le_mul_of_nonneg_left (H L hL a) hI)).trans_eq (by ring))
    have hsum : ∑ j, f (Z.pt L j) ^ 2 ≤ C' * finrank ℝ (S.E L) * ∑ j, a j ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have e : f (Z.pt L j) ^ 2 = ν j ^ 2 * a j ^ 2 := by
        have := (hν0 j).ne'
        rw [hadef, ← mul_pow]
        field_simp
      rw [e, hνdef, Real.sq_sqrt (hν L hL _).1.le]
      exact mul_le_mul_of_nonneg_right (hν L hL _).2.2 (sq_nonneg _)
    rw [one_div, inv_mul_le_iff₀ hk]
    refine hsum.trans ((mul_le_mul_of_nonneg_left key (mul_nonneg hC'.le hk.le)).trans_eq ?_)
    ring
  · rintro ⟨P, hP, H⟩
    refine ⟨P / c, div_pos hP hc, fun L hL a ↦ ?_⟩
    have hk := h.finrank_E_pos hL
    set F := fun x ↦ ∑ j, a j * normalizedKernel μ (S.K L) x (Z.pt L j) with hFdef
    have hF : F ∈ S.E L := sum_mul_normalizedKernel_mem (fun j ↦ K_left_mem_E L (Z.pt L j)) a
    set ν := fun j ↦ ∫ y, S.K L y (Z.pt L j) ^ 2 ∂μ
    have hFF : ∫ x, F x ^ 2 ∂μ = ∑ j, a j * (F (Z.pt L j) / √(ν j)) := by
      have e : ∫ x, F x ^ 2 ∂μ =
          ∫ x, F x * ∑ j, a j * normalizedKernel μ (S.K L) x (Z.pt L j) ∂μ := by
        simp only [sq, hFdef]
      rw [e, integral_mul_sum_K L _ a hF]
    have hsum : ∑ j, (F (Z.pt L j) / √(ν j)) ^ 2 ≤ P / c * ∫ x, F x ^ 2 ∂μ := by
      have h2 := H L hL F hF
      rw [one_div, inv_mul_le_iff₀ hk] at h2
      refine (sum_div_sqrt_sq_le (mul_pos hc hk) fun j ↦ (hν L hL _).2.1).trans
        ((div_le_iff₀ (mul_pos hc hk)).2 (h2.trans_eq ?_))
      field_simp
    exact le_mul_sum_sq_of_eq_sum_mul (div_pos hP hc).le hFF hsum

/-- The kernels at the points of an interpolating array are Riesz sequences: the lower inequality
pairs an interpolant with `∑ a_j k(·, z_j)`, the upper one holds as the array is separated. -/
private theorem isRiesz_of_isInterpolating [Nonempty M] (h : S.IsLocalized m)
    {Z : TriangularFamily M} (hZ : IsInterpolating μ S.E Z) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L →
      IsRiesz μ (fun j z ↦ normalizedKernel μ (S.K L) z (Z.pt L j)) C := by
  obtain ⟨_, C', _, hC', hν⟩ := exists_norm_bounds h
  obtain ⟨C₁, hC₁, hint⟩ := hZ.lemma2 S.integrable_mul_of_mem_E
  obtain ⟨s, hs, hsep⟩ := h.proposition1 hZ
  obtain ⟨Cu, _, hup⟩ := (riesz_upper_iff h Z).2
    ⟨1, s, hs, fun L hL ↦ ⟨fun _ ↦ 0, fun j k hjk _ ↦ hsep L hL j k hjk⟩⟩
  have hD : 0 < C₁ * C' := mul_pos hC₁ hC'
  refine ⟨max (C₁ * C') Cu, lt_max_of_lt_left hD, fun L hL a ↦ ?_⟩
  simp only [Real.norm_eq_abs, sq_abs]
  have ha : 0 ≤ ∑ j, a j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨?_, (hup L hL a).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ha)⟩
  refine le_trans (mul_le_mul_of_nonneg_right (inv_anti₀ hD (le_max_left _ _)) ha) ?_
  rw [inv_mul_le_iff₀ hD]
  have hk := h.finrank_E_pos hL
  obtain ⟨f, hf, hfz, hfi⟩ := hint L hL fun j ↦ a j * √(∫ y, S.K L y (Z.pt L j) ^ 2 ∂μ)
  refine (sum_sq_le_of_interpolant (z := Z.pt L) (B := S.K L) (N := C' * finrank ℝ (S.E L))
    (fun j ↦ S.continuous_of_mem_E (K_left_mem_E L (Z.pt L j))) (S.continuous_of_mem_E hf)
    (fun j ↦ (isReproducingKernel_K L (Z.pt L j)).2 f hf) (fun j ↦ (hν L hL _).1)
    (mul_nonneg hC'.le hk.le) (fun j ↦ (hν L hL _).2.2) hfz (div_nonneg hC₁.le hk.le)
    hfi).trans_eq ?_
  field_simp

/-- If the kernels at the points of an array are Riesz sequences, the array is interpolating: the
lower inequality makes the Gram matrix invertible, and its inverse gives the interpolant. -/
private theorem isInterpolating_of_isRiesz [Nonempty M] (h : S.IsLocalized m)
    {Z : TriangularFamily M} {C : ℝ} (hC : 0 < C) (hR : ∀ L : ℝ, 1 ≤ L →
      IsRiesz μ (fun j z ↦ normalizedKernel μ (S.K L) z (Z.pt L j)) C) :
    IsInterpolating μ S.E Z := by
  obtain ⟨c, C', hc, _, hν⟩ := exists_norm_bounds h
  have hI : ∀ F : M → ℝ, 0 ≤ ∫ x, F x ^ 2 ∂μ := fun F ↦ integral_nonneg fun _ ↦ sq_nonneg _
  -- the synthesis operator `a ↦ ∑ a_j k(·, z_j)`, injective by the lower inequality
  have hT : ∀ L : ℝ, 1 ≤ L → ∃ T : (Fin (Z.card L) → ℝ) →ₗ[ℝ] S.E L,
      (∀ a, (T a : M → ℝ) = fun x ↦ ∑ j, a j * normalizedKernel μ (S.K L) x (Z.pt L j)) ∧
      (∀ a, ∑ j, a j ^ 2 ≤ C * ∫ x, (T a : M → ℝ) x ^ 2 ∂μ) ∧
      ∀ a, ∫ x, (T a : M → ℝ) x ^ 2 ∂μ = 0 → a = 0 := fun L hL ↦ by
    let T : (Fin (Z.card L) → ℝ) →ₗ[ℝ] S.E L :=
      { toFun := fun a ↦ ⟨_, sum_mul_normalizedKernel_mem (μ := μ)
          (fun j ↦ K_left_mem_E L (Z.pt L j)) a⟩
        map_add' := fun a b ↦ Subtype.ext <| funext fun x ↦ by
          simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun t a ↦ Subtype.ext <| funext fun x ↦ by
          simp [mul_assoc, Finset.mul_sum] }
    have hlow : ∀ a, ∑ j, a j ^ 2 ≤ C * ∫ x, (T a : M → ℝ) x ^ 2 ∂μ := fun a ↦ by
      have := (hR L hL a).1
      simp only [Real.norm_eq_abs, sq_abs] at this
      rwa [inv_mul_le_iff₀ hC] at this
    refine ⟨T, fun _ ↦ rfl, hlow, fun a ha ↦ ?_⟩
    have h1 := hlow a
    rw [ha, mul_zero] at h1
    have h2 := (Fintype.sum_eq_zero_iff_of_nonneg fun i ↦ sq_nonneg (a i)).1
      (le_antisymm h1 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    exact funext fun j ↦ sq_eq_zero_iff.1 (congrFun h2 j)
  refine isInterpolating_of_uniform (C := C / c) (fun L hL ↦ ?_) (div_pos hC hc).le
    fun L hL d ↦ ?_
  · obtain ⟨T, -, -, hzero⟩ := hT L hL
    have hinj : Function.Injective T := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      exact fun a ha ↦ hzero a (by simp [ha])
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  obtain ⟨T, hTa, hlow, hzero⟩ := hT L hL
  have hk := h.finrank_E_pos hL
  set ν := fun j ↦ ∫ y, S.K L y (Z.pt L j) ^ 2 ∂μ with hνdef
  have hν0 : ∀ j, 0 < √(ν j) := fun j ↦ Real.sqrt_pos.2 (hν L hL _).1
  have hsqT : ∀ a, ∫ x, (T a : M → ℝ) x ^ 2 ∂μ =
      ∑ j, a j * ((T a : M → ℝ) (Z.pt L j) / √(ν j)) := fun a ↦ by
    have := integral_mul_sum_K L (Z.pt L) a (T a).property
    simp only [← congrFun (hTa a)] at this
    simpa only [sq, hνdef] using this
  -- the Gram matrix, as an operator
  let G : (Fin (Z.card L) → ℝ) →ₗ[ℝ] (Fin (Z.card L) → ℝ) :=
    LinearMap.pi fun i ↦ (√(ν i))⁻¹ • (LinearMap.proj (Z.pt L i) ∘ₗ (S.E L).subtype ∘ₗ T)
  have hG : ∀ a i, G a i = (T a : M → ℝ) (Z.pt L i) / √(ν i) := fun a i ↦ inv_mul_eq_div _ _
  have hGinj : Function.Injective G := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    refine fun a ha ↦ hzero a ?_
    rw [hsqT]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [← hG, ha, Pi.zero_apply, mul_zero]
  obtain ⟨a, ha⟩ := LinearMap.injective_iff_surjective.1 hGinj fun i ↦ d i / √(ν i)
  refine ⟨T a, (T a).property, fun i ↦ ?_, ?_⟩
  · have := congrFun ha i
    rwa [hG, div_left_inj₀ (hν0 i).ne'] at this
  have hFF : ∫ x, (T a : M → ℝ) x ^ 2 ∂μ = ∑ j, a j * (d j / √(ν j)) := by
    rw [hsqT]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hG, ha]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a fun j ↦ d j / √(ν j)
  rw [← hFF] at hCS
  have hd := sum_div_sqrt_sq_le (g := d) (mul_pos hc hk) fun j ↦ (hν L hL (Z.pt L j)).2.1
  have hd0 : 0 ≤ ∑ j, d j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have key := hCS.trans (mul_le_mul (hlow a) hd (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (mul_nonneg hC.le (hI _)))
  refine le_of_sq_le_mul_self
    (mul_nonneg (div_nonneg (div_pos hC hc).le hk.le) hd0) (key.trans_eq ?_)
  field_simp

/-- An array is interpolating if and only if the normalized reproducing kernels at its points are
Riesz sequences, with a uniform constant: (2.2). -/
theorem isInterpolating_iff_isRiesz [Nonempty M] (h : S.IsLocalized m) (Z : TriangularFamily M) :
    IsInterpolating μ S.E Z ↔ ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L →
      IsRiesz μ (fun j z ↦ normalizedKernel μ (S.K L) z (Z.pt L j)) C :=
  ⟨isRiesz_of_isInterpolating h, fun ⟨_, hC, hR⟩ ↦ isInterpolating_of_isRiesz h hC hR⟩

/-- **Remark 2.9.** Fekete points of degree `L` are interpolating for the spaces `E_{(1+ε)L}`. -/
theorem isInterpolating_enlarged [Nonempty M] (h : S.IsLocalized m) (hS : IsAdmissible S.E)
    {Z : TriangularFamily M} (hZ : IsFeketeFamily S.E Z) {ε : ℝ} (hε : 0 < ε) :
    IsInterpolating μ (fun L ↦ S.E ((1 + ε) * L)) Z := by
  have h1ε : 0 < 1 + ε := by linarith
  set δ := ε / (1 + ε) with hδdef
  have hδ : 0 < δ := div_pos hε h1ε
  have hδ1 : δ < 1 := (div_lt_one h1ε).2 (by linarith)
  have hδε : ∀ L : ℝ, (1 - δ) * ((1 + ε) * L) = L := fun L ↦ by
    rw [hδdef]; field_simp; ring
  -- replace the points of degree `L < 1` by Fekete points
  have hg : ∀ L : ℝ, ∃ p : Σ n, Fin n → M, IsFekete (S.E L) p.2 ∧
      (1 ≤ L → p = ⟨Z.card L, Z.pt L⟩) := fun L ↦ by
    by_cases hL : 1 ≤ L
    · exact ⟨⟨Z.card L, Z.pt L⟩, hZ L hL, fun _ ↦ rfl⟩
    · obtain ⟨z, hz⟩ := exists_isFekete (S.E L) fun f hf ↦ S.continuous_of_mem_E hf
      exact ⟨⟨_, z⟩, hz, fun h ↦ absurd h hL⟩
  choose g hgF hgZ using hg
  have hI := h.theorem10 hS (Z := ⟨fun L ↦ (g L).1, fun L ↦ (g L).2⟩) hδ hδ1 fun L _ ↦ hgF L
  obtain ⟨C, hC, hint⟩ := hI.lemma2 S.integrable_mul_of_mem_E
  have hle : ∀ L : ℝ, 1 ≤ L → L ≤ (1 + ε) * L := fun L hL ↦
    le_mul_of_one_le_left (zero_le_one.trans hL) (by linarith)
  refine isInterpolating_of_uniform (C := C) (fun L hL ↦ ?_) hC.le fun L hL c ↦ ?_
  · rw [← (hZ L hL).finrank_eq]
    exact Submodule.finrank_mono (S.E_mono (hle L hL))
  have key : ∀ p : Σ n, Fin n → M, p = g ((1 - δ) * ((1 + ε) * L)) → ∀ c : Fin p.1 → ℝ,
      ∃ f ∈ S.E ((1 + ε) * L), (∀ j, f (p.2 j) = c j) ∧
        ∫ x, f x ^ 2 ∂μ ≤ C / (finrank ℝ (S.E ((1 + ε) * L)) : ℝ) * ∑ j, c j ^ 2 := by
    rintro p rfl c
    obtain ⟨f, hf, hfz, hfi⟩ := hint _ (hL.trans (hle L hL)) c
    simp only [hfz] at hfi
    exact ⟨f, hf, hfz, hfi⟩
  exact key ⟨Z.card L, Z.pt L⟩ (by rw [hδε]; exact (hgZ L hL).symm) c

end UBP
