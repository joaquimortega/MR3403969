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

## Implementation notes

* The lower inequality of Lemma 2.11 is the projection argument of the paper in dual form: the
  interpolant `f ∈ E_{(1-ε)L}` is paired with `∑ a_j b(·, z_j)`.
* NOTEBOOK: the paper takes `n = k_{(1-2ε)L}` points and says `n ≥ (1-ε) k_L`; but
  `k_{(1-2ε)L} / k_L → (1-2ε)^m < 1-ε`. The `ε` of the kernels has to be smaller than the one of the
  proportion.
* NOTEBOOK: `L` has to be large in Lemma 2.11: the kernels vanish on the frequency `L` itself
  (`β(1) = 0`), so for `L = λ₁` there are not enough of them.
-/

@[expose] public noncomputable section

open MeasureTheory Module BL Filter
open scoped Topology

namespace UBP

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ] {S : SpectralSystem M μ} {m : ℕ}

omit [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ] in
/-- The sum `∑ a_j b(·, z_j)` of normalized kernels belongs to `E_L`. -/
private theorem sum_rieszKernel_mem_E (β : ℝ → ℝ) (L : ℝ) {n : ℕ} (z : Fin n → M)
    (a : Fin n → ℝ) : (fun x ↦ ∑ j, a j * rieszKernel S β L x (z j)) ∈ S.E L := by
  have e : (fun x ↦ ∑ j, a j * rieszKernel S β L x (z j)) =
      ∑ j, (a j / √(∫ y, S.kernel β L y (z j) ^ 2 ∂μ)) • S.kernel β L (z j) := by
    funext x
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, S.kernel_comm β L (z j)]
    unfold rieszKernel normalizedKernel
    ring
  rw [e]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (S.kernel_mem_E β L _)

/-- The inner product of `f` with `∑ a_j b(·, z_j)`. -/
private theorem integral_mul_sum_rieszKernel (β : ℝ → ℝ) (L : ℝ) {n : ℕ} (z : Fin n → M)
    (a : Fin n → ℝ) {f : M → ℝ} (hf : Continuous f) :
    ∫ x, f x * ∑ j, a j * rieszKernel S β L x (z j) ∂μ =
      ∑ j, a j / √(∫ y, S.kernel β L y (z j) ^ 2 ∂μ) * ∫ x, f x * S.kernel β L x (z j) ∂μ := by
  have hc : ∀ w, Continuous fun x ↦ S.kernel β L x w := fun w ↦ by
    simp only [S.kernel_comm β L _ w]
    exact S.continuous_kernel_right β L w
  simp only [Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [rieszKernel, normalizedKernel]
    ring
  · intro j _
    exact integrable_of_continuous_compact
      (hf.mul (continuous_const.mul ((hc (z j)).div_const _)))

/-- The right hand inequality of (2.4): it holds for separated points. -/
theorem exists_riesz_upper [Nonempty M] (h : S.IsLocalized m) {ε : ℝ} (hε : ε ≤ 1) {β : ℝ → ℝ}
    (hβ : IsCutoff ε β) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ (n : ℕ) (z : Fin n → M),
      (∀ i j, i ≠ j → s / L ≤ dist (z i) (z j)) → ∀ a : Fin n → ℝ,
        ∫ x, (∑ j, a j * rieszKernel S β L x (z j)) ^ 2 ∂μ ≤ C * ∑ j, a j ^ 2 := by
  obtain ⟨c, _, hc, _, hb⟩ := exists_integral_kernel_sq_bounds h hε hβ
  obtain ⟨Cp, hCp, hp⟩ := h.exists_sum_sq_le hs
  obtain ⟨_, Ck, _, hCk, hk⟩ := h.exists_finrank_bounds
  refine ⟨Cp * Ck / c, div_pos (mul_pos hCp hCk) hc, fun L hL n z hz a ↦ ?_⟩
  have hLm : 0 < L ^ m := pow_pos (one_pos.trans_le hL) m
  set F := fun x ↦ ∑ j, a j * rieszKernel S β L x (z j) with hFdef
  have hF : F ∈ S.E L := sum_rieszKernel_mem_E β L z a
  set ν := fun j ↦ √(∫ y, S.kernel β L y (z j) ^ 2 ∂μ) with hν
  set G := S.transform β L F
  have hG : G ∈ S.E L :=
    S.transform_mem_E β L (integrable_of_continuous_compact (S.continuous_of_mem_E hF))
  have hGz : ∀ j, ∫ x, F x * S.kernel β L x (z j) ∂μ = G (z j) := fun j ↦
    integral_congr_ae (.of_forall fun x ↦ by
      simp only [S.kernel_comm β L x (z j), mul_comm])
  have hFF : ∫ x, F x ^ 2 ∂μ = ∑ j, a j * (G (z j) / ν j) := by
    have e : ∫ x, F x ^ 2 ∂μ = ∫ x, F x * ∑ j, a j * rieszKernel S β L x (z j) ∂μ := by
      simp only [sq, hFdef]
    rw [e, integral_mul_sum_rieszKernel β L z a (S.continuous_of_mem_E hF)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hGz, hν]
    ring
  have hGsum : ∑ j, (G (z j) / ν j) ^ 2 ≤ Cp * Ck / c * ∫ x, F x ^ 2 ∂μ := by
    have h1 : ∑ j, (G (z j) / ν j) ^ 2 ≤ (∑ j, G (z j) ^ 2) / (c * L ^ m) := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [div_pow, hν, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hc hLm) (hb L hL (z j)).1
    have h2 : ∑ j, G (z j) ^ 2 ≤ Cp * Ck * L ^ m * ∫ x, F x ^ 2 ∂μ := by
      have hkpos := h.finrank_E_pos hL
      have h3 := hp L hL n z hz G hG
      rw [one_div, inv_mul_le_iff₀ hkpos] at h3
      have h4 : ∫ y, G y ^ 2 ∂μ ≤ ∫ x, F x ^ 2 ∂μ :=
        S.integral_transform_sq_le hβ.abs_le_one L hF
      calc ∑ j, G (z j) ^ 2 ≤ finrank ℝ (S.E L) * (Cp * ∫ y, G y ^ 2 ∂μ) := h3
        _ ≤ (Ck * L ^ m) * (Cp * ∫ x, F x ^ 2 ∂μ) :=
          mul_le_mul (hk L hL).2 (mul_le_mul_of_nonneg_left h4 hCp.le)
            (mul_nonneg hCp.le (integral_nonneg fun _ ↦ sq_nonneg _))
            (mul_nonneg hCk.le hLm.le)
        _ = Cp * Ck * L ^ m * ∫ x, F x ^ 2 ∂μ := by ring
    refine h1.trans ((div_le_iff₀ (mul_pos hc hLm)).2 (h2.trans_eq ?_))
    field_simp
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a fun j ↦ G (z j) / ν j
  rw [← hFF] at hCS
  have hI : 0 ≤ ∫ x, F x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have ha : 0 ≤ ∑ j, a j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have key := hCS.trans (mul_le_mul_of_nonneg_left hGsum ha)
  rcases hI.eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg (div_pos (mul_pos hCp hCk) hc).le ha
  · refine le_of_mul_le_mul_right (le_trans ?_ (key.trans_eq ?_)) h0
    · rw [sq]
    · ring

/-- Lemma 2.11 for a given array of Fekete points. -/
theorem exists_isRiesz_fekete [Nonempty M] (h : S.IsLocalized m) (hS : IsAdmissible S.E)
    {ε : ℝ} (hε1 : ε < 1) {β : ℝ → ℝ} (hβ : IsCutoff ε β) {Z : TriangularFamily M}
    (hZ : ∀ L : ℝ, 1 - ε ≤ L → IsFekete (S.E L) (Z.pt L)) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ (1 - ε) * L →
      IsRiesz μ (fun j z ↦ rieszKernel S β L z (Z.pt ((1 - ε) * ((1 - ε) * L)) j)) C := by
  have hε : 0 < ε := hβ.pos
  have hZ' := h.theorem10 hS hε hε1 hZ
  obtain ⟨C₁, hC₁, hint⟩ := hZ'.lemma2 S.integrable_mul_of_mem_E
  obtain ⟨s, hs, hsep⟩ := h.proposition1 hZ'
  obtain ⟨Cu, _, hup⟩ := exists_riesz_upper h hε1.le hβ hs
  obtain ⟨_, C, _, hC, hb⟩ := exists_integral_kernel_sq_bounds h hε1.le hβ
  obtain ⟨ck, _, hck, _, hk⟩ := h.exists_finrank_bounds
  have h1ε : 0 < 1 - ε := sub_pos.2 hε1
  set D := C₁ * C / (ck * (1 - ε) ^ m) with hDdef
  have hD : 0 < D := div_pos (mul_pos hC₁ hC) (mul_pos hck (pow_pos h1ε m))
  refine ⟨max D Cu, lt_max_of_lt_left hD, fun L hL a ↦ ?_⟩
  have hL0 : 0 < L := pos_of_mul_pos_right (one_pos.trans_le hL) h1ε.le
  have hL'L : (1 - ε) * L ≤ L := mul_le_of_le_one_left hL0.le (by linarith)
  have hL1 : 1 ≤ L := hL.trans hL'L
  have hLm : 0 < L ^ m := pow_pos hL0 m
  set z := Z.pt ((1 - ε) * ((1 - ε) * L))
  have hsq : ∀ x : ℝ, ‖x‖ ^ 2 = x ^ 2 := fun x ↦ by rw [Real.norm_eq_abs, sq_abs]
  simp only [hsq]
  have ha : 0 ≤ ∑ j, a j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hI : 0 ≤ ∫ x, (∑ j, a j * rieszKernel S β L x (z j)) ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨?_, ?_⟩
  swap
  · refine (hup L hL1 _ z (fun i j hij ↦ ?_) a).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ha)
    exact (div_le_div_of_nonneg_left hs.le (one_pos.trans_le hL) hL'L).trans (hsep _ hL i j hij)
  refine le_trans (mul_le_mul_of_nonneg_right (inv_anti₀ hD (le_max_left _ _)) ha) ?_
  rw [inv_mul_le_iff₀ hD]
  set ν := fun j ↦ √(∫ y, S.kernel β L y (z j) ^ 2 ∂μ) with hν
  have hν0 : ∀ j, 0 < ν j := fun j ↦ by
    obtain ⟨c, _, hc, _, hb'⟩ := exists_integral_kernel_sq_bounds h hε1.le hβ
    exact Real.sqrt_pos.2 ((mul_pos hc hLm).trans_le (hb' L hL1 (z j)).1)
  obtain ⟨f, hf, hfz, hfi⟩ := hint _ hL fun j ↦ a j * ν j
  simp only [hfz] at hfi
  have hfF : ∫ x, f x * ∑ j, a j * rieszKernel S β L x (z j) ∂μ = ∑ j, a j ^ 2 := by
    rw [integral_mul_sum_rieszKernel β L z a (S.continuous_of_mem_E hf)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_mul_kernel hL0 hβ hf]
    have e : f (z j) = a j * ν j := hfz j
    rw [e]
    change a j / ν j * (a j * ν j) = a j ^ 2
    have := (hν0 j).ne'
    field_simp
  have hfD : ∫ x, f x ^ 2 ∂μ ≤ D * ∑ j, a j ^ 2 := by
    have hk' := (hk _ hL).1
    have h2 : ∑ j, (a j * ν j) ^ 2 ≤ C * L ^ m * ∑ j, a j ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [mul_pow, mul_comm (C * L ^ m), hν, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hb L hL1 (z j)).2 (sq_nonneg _)
    have h3 : C₁ / (finrank ℝ (S.E ((1 - ε) * L)) : ℝ) ≤ C₁ / (ck * ((1 - ε) * L) ^ m) :=
      div_le_div_of_nonneg_left hC₁.le (mul_pos hck (pow_pos (one_pos.trans_le hL) m)) hk'
    calc ∫ x, f x ^ 2 ∂μ
        ≤ C₁ / (finrank ℝ (S.E ((1 - ε) * L)) : ℝ) * ∑ j, (a j * ν j) ^ 2 := hfi
      _ ≤ C₁ / (ck * ((1 - ε) * L) ^ m) * (C * L ^ m * ∑ j, a j ^ 2) :=
        mul_le_mul h3 h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (div_nonneg hC₁.le (mul_nonneg hck.le (pow_nonneg (zero_le_one.trans hL) m)))
      _ = D * ∑ j, a j ^ 2 := by
        rw [hDdef, mul_pow]
        field_simp
  have hCS := sq_integral_mul_le_of_continuous (ν := μ) (S.continuous_of_mem_E hf)
    (S.continuous_of_mem_E (sum_rieszKernel_mem_E (S := S) β L z a))
  rw [hfF] at hCS
  have key := hCS.trans (mul_le_mul_of_nonneg_right hfD hI)
  rcases ha.eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg hD.le hI
  · refine le_of_mul_le_mul_right (le_trans ?_ (key.trans_eq ?_)) h0
    · rw [sq]
    · ring

/-- The dimension of `E_{(1-ε)²L}` is at least `(1 - η) dim E_L` if `ε` is small and `L` large. -/
theorem exists_finrank_ratio [Nonempty M] (h : S.IsLocalized m) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L →
      (1 - η) * finrank ℝ (S.E L) ≤ finrank ℝ (S.E ((1 - ε) * ((1 - ε) * L))) := by
  obtain ⟨κ, hκ, hw⟩ := h.weyl
  have hA : 0 < κ * μ.real Set.univ := mul_pos hκ h.measure_univ_pos
  have ht := SpectralSystem.IsLocalized.tendsto_finrank (S := S) (m := m) hw
  have hcont : Continuous fun ε : ℝ ↦ ((1 - ε) * (1 - ε)) ^ m := by fun_prop
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), 1 - η < ((1 - ε) * (1 - ε)) ^ m :=
    hcont.continuousAt.eventually_const_lt (by simpa using hη)
  obtain ⟨ε, ⟨hε, hε0⟩, hε1⟩ := ((((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))).and
    ((eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds))).exists
  refine ⟨ε, hε0, hε1, ?_⟩
  set ρ := (1 - ε) * (1 - ε) with hρ
  have hρ0 : 0 < ρ := mul_pos (sub_pos.2 hε1) (sub_pos.2 hε1)
  have h2 := ht.comp (tendsto_id.const_mul_atTop hρ0)
  have h3 := (h2.div ht hA.ne').mul_const (ρ ^ m)
  rw [div_self hA.ne', one_mul] at h3
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1
    ((h3.eventually_const_lt hε).and (eventually_ge_atTop (1 : ℝ)))
  refine ⟨L₀, fun L hL ↦ ?_⟩
  obtain ⟨hlt, hL1⟩ := hL₀ L hL
  have hk := h.finrank_E_pos hL1
  have hL0 : 0 < L := one_pos.trans_le hL1
  have e : (finrank ℝ (S.E (ρ * L)) : ℝ) / (ρ * L) ^ m / ((finrank ℝ (S.E L) : ℝ) / L ^ m) * ρ ^ m =
      (finrank ℝ (S.E (ρ * L)) : ℝ) / finrank ℝ (S.E L) := by
    have := (pow_pos hρ0 m).ne'
    have := (pow_pos hL0 m).ne'
    rw [mul_pow]
    field_simp
  simp only [Pi.div_apply, Function.comp_apply, id_eq] at hlt
  rw [e, lt_div_iff₀ hk] at hlt
  rw [← mul_assoc, ← hρ]
  exact hlt.le

/-- **Lemma 2.11.** The number `ε` of the cut-off is small, depending on the proportion `1 - η`, and
`L` has to be large (NOTEBOOK.md). The points are separated. -/
theorem exists_riesz_sequence [Nonempty M] (h : S.IsLocalized m) (hS : IsAdmissible S.E) {η : ℝ}
    (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧ ∀ ε ≤ ε₀, ∀ β : ℝ → ℝ, IsCutoff ε β →
      ∃ C s L₀ : ℝ, 0 < C ∧ 0 < s ∧ 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∃ (n : ℕ) (z : Fin n → M),
        (1 - η) * finrank ℝ (S.E L) ≤ n ∧ n ≤ finrank ℝ (S.E L) ∧
        (∀ i j, i ≠ j → s / L ≤ dist (z i) (z j)) ∧
        IsRiesz μ (fun j x ↦ rieszKernel S β L x (z j)) C := by
  obtain ⟨ε₀, hε₀, hε₀1, L₁, hL₁⟩ := exists_finrank_ratio h hη
  refine ⟨ε₀, hε₀, hε₀1, fun ε hε β hβ ↦ ?_⟩
  have hε1 : ε < 1 := hε.trans_lt hε₀1
  have hε0 := hβ.pos
  have h1ε : 0 < 1 - ε := sub_pos.2 hε1
  have hfin : ∀ L, FiniteDimensional ℝ (S.E L) := fun L ↦
    FiniteDimensional.span_of_finite ℝ ((S.finite_le L).image _)
  have hF : ∀ L, ∃ z : Fin (finrank ℝ (S.E L)) → M, IsFekete (S.E L) z := fun L ↦
    exists_isFekete (S.E L) fun f hf ↦ S.continuous_of_mem_E hf
  choose pt hpt using hF
  let Z : TriangularFamily M := ⟨fun L ↦ finrank ℝ (S.E L), pt⟩
  obtain ⟨C, hC, hR⟩ := exists_isRiesz_fekete h hS hε1 hβ (Z := Z) fun L _ ↦ hpt L
  obtain ⟨s, hs, hsep⟩ := h.uniformlySeparated_of_isFeketeFamily (Z := Z) fun L _ ↦ hpt L
  refine ⟨C, s, max (max L₁ 1) (1 / ((1 - ε) * (1 - ε))), hC, hs,
    le_max_of_le_left (le_max_right _ _), fun L hL ↦ ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hL0 : 0 < L := one_pos.trans_le hL1
  have hL' : 1 ≤ (1 - ε) * ((1 - ε) * L) := by
    have := (div_le_iff₀ (mul_pos h1ε h1ε)).1 ((le_max_right _ _).trans hL)
    linarith
  have hle : (1 - ε) * L ≤ L := mul_le_of_le_one_left hL0.le (by linarith)
  have hle' : (1 - ε) * ((1 - ε) * L) ≤ (1 - ε) * L :=
    mul_le_of_le_one_left (mul_pos h1ε hL0).le (by linarith)
  refine ⟨_, Z.pt ((1 - ε) * ((1 - ε) * L)), ?_, ?_, fun i j hij ↦ ?_,
    hR L (hL'.trans hle')⟩
  · refine (hL₁ L ((le_max_left _ _).trans ((le_max_left _ _).trans hL))).trans
      (Nat.cast_le.2 (Submodule.finrank_mono (S.E_mono ?_)))
    have h01 : 0 ≤ 1 - ε₀ := (sub_pos.2 hε₀1).le
    exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right (by linarith) hL0.le)
      (mul_nonneg h01 hL0.le) h1ε.le
  · exact Submodule.finrank_mono (S.E_mono (hle'.trans hle))
  · exact (div_le_div_of_nonneg_left hs.le (one_pos.trans_le hL') (hle'.trans hle)).trans
      (hsep _ hL' i j hij)

end UBP
