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

For `M` with a localized spectral system, the normalized kernels `b_L^ε` at Fekete points of degree
`(1 - ε)² L`, which are interpolating for `E_{(1-ε)L}`, form a Riesz sequence, and there are at
least `(1 - η) dim E_L` of them if `ε` is small and `L` large. Reference: J. Marzo,
J. Ortega-Cerdà, *Uniformly bounded orthonormal polynomials on the sphere*, Bull. London Math.
Soc. 47 (2015), 883–891, Lemma 2.11.

## Implementation notes

* The upper inequality is duality and the Plancherel–Pólya inequality. The lower inequality is the
  projection argument of the paper in dual form: the interpolant `f ∈ E_{(1-ε)L}` is paired with
  `∑ a_j b(·, z_j)` (`sum_sq_le_of_interpolant`).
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
  have hF : F ∈ S.E L :=
    sum_mul_normalizedKernel_mem (fun j ↦ kernel_left_mem_E β L (z j)) a
  have hFc : Continuous F := S.continuous_of_mem_E hF
  set ν := fun j ↦ ∫ y, S.kernel β L y (z j) ^ 2 ∂μ with hν
  set G := S.transform β L F
  have hG : G ∈ S.E L := S.transform_mem_E β L (integrable_of_continuous_compact hFc)
  have hGz : ∀ j, ∫ x, F x * S.kernel β L x (z j) ∂μ = G (z j) := fun j ↦
    integral_congr_ae (.of_forall fun x ↦ by
      simp only [S.kernel_comm β L x (z j), mul_comm])
  have hFF : ∫ x, F x ^ 2 ∂μ = ∑ j, a j * (G (z j) / √(ν j)) := by
    have e : ∫ x, F x ^ 2 ∂μ = ∫ x, F x * ∑ j, a j * rieszKernel S β L x (z j) ∂μ := by
      simp only [sq, hFdef]
    unfold rieszKernel at e
    rw [e, integral_mul_sum_normalizedKernel (fun j ↦ integrable_of_continuous_compact
      (hFc.mul (S.continuous_of_mem_E (kernel_left_mem_E β L (z j))))) a]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hGz, hν]
    ring
  have hGsum : ∑ j, (G (z j) / √(ν j)) ^ 2 ≤ Cp * Ck / c * ∫ x, F x ^ 2 ∂μ := by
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
    refine (sum_div_sqrt_sq_le (mul_pos hc hLm) fun j ↦ (hb L hL (z j)).1).trans
      ((div_le_iff₀ (mul_pos hc hLm)).2 (h2.trans_eq ?_))
    field_simp
  exact le_mul_sum_sq_of_eq_sum_mul (div_pos (mul_pos hCp hCk) hc).le hFF hGsum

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
  simp only [Real.norm_eq_abs, sq_abs]
  have ha : 0 ≤ ∑ j, a j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨?_, ?_⟩
  swap
  · refine (hup L hL1 _ z (fun i j hij ↦ ?_) a).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ha)
    exact (div_le_div_of_nonneg_left hs.le (one_pos.trans_le hL) hL'L).trans (hsep _ hL i j hij)
  refine le_trans (mul_le_mul_of_nonneg_right (inv_anti₀ hD (le_max_left _ _)) ha) ?_
  rw [inv_mul_le_iff₀ hD]
  have hν0 : ∀ j, 0 < ∫ y, S.kernel β L y (z j) ^ 2 ∂μ := fun j ↦ by
    obtain ⟨c, _, hc, _, hb'⟩ := exists_integral_kernel_sq_bounds h hε1.le hβ
    exact (mul_pos hc hLm).trans_le (hb' L hL1 (z j)).1
  obtain ⟨f, hf, hfz, hfi⟩ := hint _ hL fun j ↦ a j * √(∫ y, S.kernel β L y (z j) ^ 2 ∂μ)
  have hk' := (hk _ hL).1
  have hkpos : 0 < ck * ((1 - ε) * L) ^ m := mul_pos hck (pow_pos (one_pos.trans_le hL) m)
  have hc₁ : 0 ≤ C₁ / (finrank ℝ (S.E ((1 - ε) * L)) : ℝ) :=
    div_nonneg hC₁.le (Nat.cast_nonneg _)
  refine (sum_sq_le_of_interpolant (z := z) (B := S.kernel β L)
    (fun j ↦ S.continuous_of_mem_E (kernel_left_mem_E β L (z j))) (S.continuous_of_mem_E hf)
    (fun j ↦ integral_mul_kernel hL0 hβ hf (z j)) hν0 (mul_nonneg hC.le hLm.le)
    (fun j ↦ (hb L hL1 (z j)).2) hfz hc₁ hfi).trans
    (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ ↦ sq_nonneg _))
  calc C₁ / (finrank ℝ (S.E ((1 - ε) * L)) : ℝ) * (C * L ^ m)
      ≤ C₁ / (ck * ((1 - ε) * L) ^ m) * (C * L ^ m) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC₁.le hkpos hk')
          (mul_nonneg hC.le hLm.le)
    _ = D := by
      rw [hDdef, mul_pow]
      field_simp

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
