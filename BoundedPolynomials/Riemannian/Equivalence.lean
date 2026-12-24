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
/-- The sum `∑ a_j k(·, z_j)` of normalized reproducing kernels belongs to `E_L`. -/
private theorem sum_normalizedKernel_mem_E (L : ℝ) {n : ℕ} (z : Fin n → M) (a : Fin n → ℝ) :
    (fun x ↦ ∑ j, a j * normalizedKernel μ (S.K L) x (z j)) ∈ S.E L := by
  have e : (fun x ↦ ∑ j, a j * normalizedKernel μ (S.K L) x (z j)) =
      ∑ j, (a j / √(∫ y, S.K L y (z j) ^ 2 ∂μ)) • S.K L (z j) := by
    funext x
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, K_comm L (z j)]
    unfold normalizedKernel
    ring
  rw [e]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (S.K_mem_E L _)

/-- `⟨f, ∑ a_j k(·, z_j)⟩ = ∑ a_j f(z_j) / ‖K(·, z_j)‖` for `f ∈ E_L`. -/
private theorem integral_mul_sum_normalizedKernel (L : ℝ) {n : ℕ} (z : Fin n → M)
    (a : Fin n → ℝ) {f : M → ℝ} (hf : f ∈ S.E L) :
    ∫ x, f x * ∑ j, a j * normalizedKernel μ (S.K L) x (z j) ∂μ =
      ∑ j, a j * (f (z j) / √(∫ y, S.K L y (z j) ^ 2 ∂μ)) := by
  have hc : ∀ w, Continuous fun x ↦ S.K L x w := fun w ↦ by
    simp only [K_comm L _ w]
    exact S.continuous_K L w
  simp only [Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have e : ∫ x, f x * (a j * normalizedKernel μ (S.K L) x (z j)) ∂μ =
        a j / √(∫ y, S.K L y (z j) ^ 2 ∂μ) * ∫ x, S.K L (z j) x * f x ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [normalizedKernel, K_comm L (z j)]
      ring
    rw [e, ← S.reproducing hf]
    ring
  · intro j _
    exact integrable_of_continuous_compact
      ((S.continuous_of_mem_E hf).mul (continuous_const.mul ((hc (z j)).div_const _)))

/-- `S.K L` is the only reproducing kernel of `E_L`. -/
theorem isReproducingKernel_iff {L : ℝ} {B : M → M → ℝ} :
    IsReproducingKernel μ (S.E L) B ↔ B = S.K L := by
  have hK : IsReproducingKernel μ (S.E L) (S.K L) := fun w ↦ by
    have e : (fun z ↦ S.K L z w) = S.K L w := funext fun z ↦ K_comm L z w
    refine ⟨e ▸ S.K_mem_E L w, fun f hf ↦ ?_⟩
    rw [S.reproducing hf w]
    exact integral_congr_ae (.of_forall fun z ↦ by simp only [K_comm L z w, mul_comm])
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
    have hF : F ∈ S.E L := sum_normalizedKernel_mem_E L _ a
    have hfF : ∫ x, f x * F x ∂μ = ∑ j, a j ^ 2 := by
      rw [hFdef, integral_mul_sum_normalizedKernel L _ a hf]
      exact Finset.sum_congr rfl fun j _ ↦ (sq (a j)).symm
    have hCS := sq_integral_mul_le_of_continuous (ν := μ) (S.continuous_of_mem_E hf)
      (S.continuous_of_mem_E hF)
    rw [hfF] at hCS
    have hI : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have ha : 0 ≤ ∑ j, a j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have key : ∑ j, a j ^ 2 ≤ C * ∫ x, f x ^ 2 ∂μ := by
      rcases ha.eq_or_lt with h0 | h0
      · rw [← h0]; exact mul_nonneg hC.le hI
      refine le_of_mul_le_mul_right ?_ h0
      calc (∑ j, a j ^ 2) * ∑ j, a j ^ 2 = (∑ j, a j ^ 2) ^ 2 := (sq _).symm
        _ ≤ (∫ x, f x ^ 2 ∂μ) * (C * ∑ j, a j ^ 2) :=
          hCS.trans (mul_le_mul_of_nonneg_left (H L hL a) hI)
        _ = C * (∫ x, f x ^ 2 ∂μ) * ∑ j, a j ^ 2 := by ring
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
    have hF : F ∈ S.E L := sum_normalizedKernel_mem_E L _ a
    set ν := fun j ↦ √(∫ y, S.K L y (Z.pt L j) ^ 2 ∂μ) with hνdef
    have hFF : ∫ x, F x ^ 2 ∂μ = ∑ j, a j * (F (Z.pt L j) / ν j) := by
      have e : ∫ x, F x ^ 2 ∂μ =
          ∫ x, F x * ∑ j, a j * normalizedKernel μ (S.K L) x (Z.pt L j) ∂μ := by
        simp only [sq, hFdef]
      rw [e, integral_mul_sum_normalizedKernel L _ a hF]
    have hI : 0 ≤ ∫ x, F x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hsum : ∑ j, (F (Z.pt L j) / ν j) ^ 2 ≤ P / c * ∫ x, F x ^ 2 ∂μ := by
      have h1 : ∑ j, (F (Z.pt L j) / ν j) ^ 2 ≤
          (∑ j, F (Z.pt L j) ^ 2) / (c * finrank ℝ (S.E L)) := by
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [div_pow, hνdef, Real.sq_sqrt (hν L hL _).1.le]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hc hk) (hν L hL _).2.1
      have h2 := H L hL F hF
      rw [one_div, inv_mul_le_iff₀ hk] at h2
      refine h1.trans ((div_le_iff₀ (mul_pos hc hk)).2 (h2.trans_eq ?_))
      field_simp
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a fun j ↦ F (Z.pt L j) / ν j
    rw [← hFF] at hCS
    have ha : 0 ≤ ∑ j, a j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have key := hCS.trans (mul_le_mul_of_nonneg_left hsum ha)
    change ∫ x, F x ^ 2 ∂μ ≤ P / c * ∑ j, a j ^ 2
    rcases hI.eq_or_lt with h0 | h0
    · rw [← h0]
      exact mul_nonneg (div_pos hP hc).le ha
    · refine le_of_mul_le_mul_right (le_trans ?_ (key.trans_eq ?_)) h0
      · rw [sq]
      · ring

/-- An array is interpolating if and only if the normalized reproducing kernels at its points are
Riesz sequences, with a uniform constant: (2.2). -/
theorem isInterpolating_iff_isRiesz [Nonempty M] (h : S.IsLocalized m) (Z : TriangularFamily M) :
    IsInterpolating μ S.E Z ↔ ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L →
      IsRiesz μ (fun j z ↦ normalizedKernel μ (S.K L) z (Z.pt L j)) C := by
  obtain ⟨c, C', hc, hC', hν⟩ := exists_norm_bounds h
  have hsq : ∀ x : ℝ, ‖x‖ ^ 2 = x ^ 2 := fun x ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hI : ∀ F : M → ℝ, 0 ≤ ∫ x, F x ^ 2 ∂μ := fun F ↦ integral_nonneg fun _ ↦ sq_nonneg _
  constructor
  · intro hZ
    obtain ⟨C₁, hC₁, hint⟩ := hZ.lemma2 S.integrable_mul_of_mem_E
    obtain ⟨s, hs, hsep⟩ := h.proposition1 hZ
    obtain ⟨Cu, _, hup⟩ := (riesz_upper_iff h Z).2
      ⟨1, s, hs, fun L hL ↦ ⟨fun _ ↦ 0, fun j k hjk _ ↦ hsep L hL j k hjk⟩⟩
    have hD : 0 < C₁ * C' := mul_pos hC₁ hC'
    refine ⟨max (C₁ * C') Cu, lt_max_of_lt_left hD, fun L hL a ↦ ?_⟩
    simp only [hsq]
    have ha : 0 ≤ ∑ j, a j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    refine ⟨?_, (hup L hL a).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ha)⟩
    refine le_trans (mul_le_mul_of_nonneg_right (inv_anti₀ hD (le_max_left _ _)) ha) ?_
    rw [inv_mul_le_iff₀ hD]
    have hk := h.finrank_E_pos hL
    set ν := fun j ↦ √(∫ y, S.K L y (Z.pt L j) ^ 2 ∂μ) with hνdef
    have hν0 : ∀ j, 0 < ν j := fun j ↦ Real.sqrt_pos.2 (hν L hL _).1
    obtain ⟨f, hf, hfz, hfi⟩ := hint L hL fun j ↦ a j * ν j
    simp only [hfz] at hfi
    set F := fun x ↦ ∑ j, a j * normalizedKernel μ (S.K L) x (Z.pt L j) with hFdef
    have hF : F ∈ S.E L := sum_normalizedKernel_mem_E L _ a
    have hfF : ∫ x, f x * F x ∂μ = ∑ j, a j ^ 2 := by
      rw [hFdef, integral_mul_sum_normalizedKernel L _ a hf]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hfz j]
      change a j * (a j * ν j / ν j) = a j ^ 2
      have := (hν0 j).ne'
      field_simp
    have hfD : ∫ x, f x ^ 2 ∂μ ≤ C₁ * C' * ∑ j, a j ^ 2 := by
      have h2 : ∑ j, (a j * ν j) ^ 2 ≤ C' * finrank ℝ (S.E L) * ∑ j, a j ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [mul_pow, mul_comm (C' * _), hνdef, Real.sq_sqrt (hν L hL _).1.le]
        exact mul_le_mul_of_nonneg_left (hν L hL _).2.2 (sq_nonneg _)
      refine hfi.trans ((mul_le_mul_of_nonneg_left h2 (div_nonneg hC₁.le hk.le)).trans_eq ?_)
      field_simp
    have hCS := sq_integral_mul_le_of_continuous (ν := μ) (S.continuous_of_mem_E hf)
      (S.continuous_of_mem_E hF)
    rw [hfF] at hCS
    have key := hCS.trans (mul_le_mul_of_nonneg_right hfD (hI F))
    change ∑ j, a j ^ 2 ≤ C₁ * C' * ∫ x, F x ^ 2 ∂μ
    rcases ha.eq_or_lt with h0 | h0
    · rw [← h0]
      exact mul_nonneg hD.le (hI F)
    · refine le_of_mul_le_mul_right (le_trans ?_ (key.trans_eq ?_)) h0
      · rw [sq]
      · ring
  · rintro ⟨C, hC, hR⟩
    have hfin : ∀ L, FiniteDimensional ℝ (S.E L) := fun L ↦
      FiniteDimensional.span_of_finite ℝ ((S.finite_le L).image _)
    -- the synthesis operator `a ↦ ∑ a_j k(·, z_j)`, injective by the lower inequality
    have hT : ∀ L : ℝ, 1 ≤ L → ∃ T : (Fin (Z.card L) → ℝ) →ₗ[ℝ] S.E L,
        (∀ a, (T a : M → ℝ) = fun x ↦ ∑ j, a j * normalizedKernel μ (S.K L) x (Z.pt L j)) ∧
        ∀ a, ∑ j, a j ^ 2 ≤ C * ∫ x, (T a : M → ℝ) x ^ 2 ∂μ := fun L hL ↦ by
      refine ⟨
        { toFun := fun a ↦ ⟨_, sum_normalizedKernel_mem_E L (Z.pt L) a⟩
          map_add' := fun a b ↦ Subtype.ext <| funext fun x ↦ by
            simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun t a ↦ Subtype.ext <| funext fun x ↦ by
            simp [mul_assoc, Finset.mul_sum] },
        fun _ ↦ rfl, fun a ↦ ?_⟩
      have := (hR L hL a).1
      simp only [hsq] at this
      rwa [inv_mul_le_iff₀ hC] at this
    refine isInterpolating_of_uniform (C := C / c) (fun L hL ↦ ?_) (div_pos hC hc).le
      fun L hL d ↦ ?_
    · obtain ⟨T, -, hlow⟩ := hT L hL
      have hinj : Function.Injective T := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro a ha
        have h1 := hlow a
        rw [ha] at h1
        simp only [ZeroMemClass.coe_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, integral_zero, mul_zero] at h1
        funext j
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (a i)).1
          (le_antisymm h1 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) j (Finset.mem_univ j)
        exact pow_eq_zero_iff two_ne_zero |>.1 h2
      simpa using LinearMap.finrank_le_finrank_of_injective hinj
    · obtain ⟨T, hTa, hlow⟩ := hT L hL
      have hk := h.finrank_E_pos hL
      set ν := fun j ↦ √(∫ y, S.K L y (Z.pt L j) ^ 2 ∂μ) with hνdef
      have hν0 : ∀ j, 0 < ν j := fun j ↦ Real.sqrt_pos.2 (hν L hL _).1
      have hsqT : ∀ a, ∫ x, (T a : M → ℝ) x ^ 2 ∂μ =
          ∑ j, a j * ((T a : M → ℝ) (Z.pt L j) / ν j) := fun a ↦ by
        have := integral_mul_sum_normalizedKernel L (Z.pt L) a (T a).property
        simp only [← congrFun (hTa a)] at this
        simpa only [sq, hνdef] using this
      -- the Gram matrix, as an operator
      let G : (Fin (Z.card L) → ℝ) →ₗ[ℝ] (Fin (Z.card L) → ℝ) :=
        LinearMap.pi fun i ↦ (ν i)⁻¹ •
          (LinearMap.proj (Z.pt L i) ∘ₗ (S.E L).subtype ∘ₗ T)
      have hG : ∀ a i, G a i = (T a : M → ℝ) (Z.pt L i) / ν i := fun a i ↦
        (inv_mul_eq_div _ _)
      have hGinj : Function.Injective G := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro a ha
        have h1 := hlow a
        have h0 : ∑ j, a j * ((T a : M → ℝ) (Z.pt L j) / ν j) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [← hG, ha, Pi.zero_apply, mul_zero]
        rw [hsqT, h0, mul_zero] at h1
        funext j
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (a i)).1
          (le_antisymm h1 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) j (Finset.mem_univ j)
        exact pow_eq_zero_iff two_ne_zero |>.1 h2
      obtain ⟨a, ha⟩ := LinearMap.injective_iff_surjective.1 hGinj fun i ↦ d i / ν i
      refine ⟨T a, (T a).property, fun i ↦ ?_, ?_⟩
      · have := congrFun ha i
        rwa [hG, div_left_inj₀ (hν0 i).ne'] at this
      have hFF : ∫ x, (T a : M → ℝ) x ^ 2 ∂μ = ∑ j, a j * (d j / ν j) := by
        rw [hsqT]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← hG, ha]
      have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a fun j ↦ d j / ν j
      rw [← hFF] at hCS
      have hd : ∑ j, (d j / ν j) ^ 2 ≤ (∑ j, d j ^ 2) / (c * finrank ℝ (S.E L)) := by
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [div_pow, hνdef, Real.sq_sqrt (hν L hL _).1.le]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hc hk) (hν L hL _).2.1
      have key := hCS.trans (mul_le_mul (hlow a) hd (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (mul_nonneg hC.le (hI _)))
      have hd0 : 0 ≤ ∑ j, d j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rcases (hI (T a : M → ℝ)).eq_or_lt with h0 | h0
      · rw [← h0]
        exact mul_nonneg (div_nonneg (div_pos hC hc).le hk.le) hd0
      · refine le_of_mul_le_mul_right (le_trans ?_ (key.trans_eq ?_)) h0
        · rw [sq]
        · field_simp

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
  have hfin : ∀ L, FiniteDimensional ℝ (S.E L) := fun L ↦
    FiniteDimensional.span_of_finite ℝ ((S.finite_le L).image _)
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
