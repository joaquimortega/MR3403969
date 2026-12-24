/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BoundedPolynomials.Core.Basic
public import BoundedPolynomials.Riemannian.Riesz

/-!
# Theorem 2.4 for a localized spectral system

The spaces `E_L` of a localized spectral system have uniformly bounded orthonormal systems with at
least `(1 - η) dim E_L` elements. For `L` large the normalized kernels of Lemma 2.11 are a Riesz
sequence with a localized Gram matrix, and `exists_bounded_orthonormal` turns it into an
orthonormal system; for bounded `L` the eigenfunctions themselves are used. Reference: J. Marzo,
J. Ortega-Cerdà, *Uniformly bounded orthonormal polynomials on the sphere*, Bull. London Math.
Soc. 47 (2015), 883–891, Theorem 2.4.

## Implementation notes

* NOTEBOOK (precision, not a mistake): Jaffard's theorem needs a decay exponent strictly larger than
  the exponent of summability, which the paper does not specify. Here the summability exponent is
  `m + 1` and (2.6) is used with `m + 2`.
-/

@[expose] public noncomputable section

open MeasureTheory Module BL

namespace UBP

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ] {S : SpectralSystem M μ} {m : ℕ}

omit [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ] in
/-- The normalized kernels belong to `E_L`. -/
private theorem rieszKernel_mem_E (β : ℝ → ℝ) (L : ℝ) (w : M) :
    (fun x ↦ rieszKernel S β L x w) ∈ S.E L := by
  have e : (fun x ↦ rieszKernel S β L x w) =
      (√(∫ y, S.kernel β L y w ^ 2 ∂μ))⁻¹ • fun x ↦ S.kernel β L x w :=
    funext fun x ↦ (inv_mul_eq_div _ _).symm
  rw [e]
  exact Submodule.smul_mem _ _ (kernel_left_mem_E β L w)

/-- For bounded `L` the functions `φ_i` are uniformly bounded. -/
theorem exists_bounded_of_le (S : SpectralSystem M μ) (L₀ : ℝ) :
    ∃ C : ℝ, ∀ L : ℝ, L ≤ L₀ → ∃ s : Fin (finrank ℝ (S.E L)) → M → ℝ,
      (∀ i, s i ∈ S.E L) ∧ IsOrthonormal μ s ∧ ∀ i x, |s i x| ≤ C := by
  have hc : Continuous fun x ↦ ∑ i ∈ S.idx L₀, |S.φ i x| :=
    continuous_finsetSum _ fun i _ ↦ (S.continuous_φ i).abs
  obtain ⟨C, hC⟩ := (isCompact_range hc).bddAbove
  refine ⟨C, fun L hL ↦ ?_⟩
  let e := (S.idx L).equivFinOfCardEq (S.finrank_E L).symm
  refine ⟨fun i ↦ S.φ (e.symm i), fun i ↦ S.φ_mem_E (S.mem_idx.1 (e.symm i).property),
    fun i j ↦ ?_, fun i x ↦ le_trans ?_ (hC ⟨x, rfl⟩)⟩
  · have := S.integral_mul (e.symm i) (e.symm j)
    simp only [conj_trivial]
    rw [this]
    by_cases h : i = j
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right]
      exact fun h' ↦ h (e.symm.injective (Subtype.ext h'))
  · exact Finset.single_le_sum (f := fun i ↦ |S.φ i x|) (fun _ _ ↦ abs_nonneg _)
      (S.mem_idx.2 (le_trans (S.mem_idx.1 (e.symm i).property) hL))

/-- **Theorem 2.4** for a localized spectral system, with real valued functions. -/
theorem exists_bounded_orthonormal_E [Nonempty M] (h : S.IsLocalized m)
    (hS : IsAdmissible S.E) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, ∀ L : ℝ, ∃ (n : ℕ) (s : Fin n → M → ℝ), (∀ i, s i ∈ S.E L) ∧ IsOrthonormal μ s ∧
      (1 - η) * finrank ℝ (S.E L) ≤ n ∧ ∀ i x, |s i x| ≤ C := by
  set η' := min η (1 / 2)
  have hη' : 0 < η' := lt_min hη (by norm_num)
  obtain ⟨ε, hε, hε1, hR⟩ := exists_riesz_sequence h hS hη'
  obtain ⟨β, hβ⟩ := exists_isCutoff hε hε1
  obtain ⟨CR, s, L₀, hCR, hs, hL₀, hz⟩ := hR ε le_rfl β hβ
  obtain ⟨Cg, _, hgram⟩ := exists_abs_gram_le h hε1.le hβ (m + 2)
  obtain ⟨Cs, _, hsum⟩ := h.exists_sum_decay_le (Nat.lt_succ_self m) hs
  obtain ⟨Cr, hCr, hker⟩ := exists_abs_rieszKernel_le h hε1.le hβ (m + 1)
  obtain ⟨ck, _, hck, _, hk⟩ := h.exists_finrank_bounds
  set A := max Cg (Cr * √(2 / ck))
  obtain ⟨K, hK⟩ := exists_bounded_orthonormal (𝕜 := ℝ) (N := ((m + 1 : ℕ) : ℝ))
    (α := ((m + 2 : ℕ) : ℝ)) (by positivity) (by exact_mod_cast Nat.lt_succ_self (m + 1))
    A Cs 2 (inv_pos.2 hCR)
  obtain ⟨C₀, h₀⟩ := exists_bounded_of_le S L₀
  refine ⟨max K C₀, fun L ↦ ?_⟩
  rcases le_or_gt L L₀ with hL | hL
  · obtain ⟨t, ht, hto, htb⟩ := h₀ L hL
    exact ⟨_, t, ht, hto, mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith),
      fun i x ↦ (htb i x).trans (le_max_right _ _)⟩
  have hL1 : 1 ≤ L := hL₀.trans hL.le
  have hL0 : 0 < L := one_pos.trans_le hL1
  obtain ⟨n, z, hn, _, hsep, hriesz⟩ := hz L hL.le
  set b := fun j x ↦ rieszKernel S β L x (z j)
  have hbc : ∀ j, Continuous (b j) := fun j ↦ S.continuous_of_mem_E (rieszKernel_mem_E β L (z j))
  have hnk : (finrank ℝ (S.E L) : ℝ) ≤ 2 * n := by
    have : η' ≤ 1 / 2 := min_le_right _ _
    have := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - η' by linarith)
      (Nat.cast_nonneg (α := ℝ) (finrank ℝ (S.E L)))
    linarith
  have hsqrt : √(L ^ m) ≤ √(2 / ck) * √n := by
    rw [← Real.sqrt_mul (div_pos two_pos hck).le]
    refine Real.sqrt_le_sqrt ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hck, mul_comm]
    exact (hk L hL1).1.trans hnk
  have hD : ∀ (x y : M) (k : ℕ), 0 < (1 + L * dist x y) ^ k := fun x y k ↦ by positivity
  obtain ⟨t, ht, hto, htb⟩ := hK M μ L hL0.le n z b (hartleyMatrix n)
    (hartleyMatrix_mul_conjTranspose n) (norm_hartleyMatrix_le n)
    (fun i j ↦ integrable_of_continuous_compact ((hbc i).mul (hbc j)))
    (fun a ↦ (hriesz a).1)
    (fun i j ↦ by
      rw [Real.rpow_natCast]
      simp only [gramMatrix, Matrix.of_apply, conj_trivial, Real.norm_eq_abs]
      exact (hgram L hL1 (z i) (z j)).trans
        (div_le_div_of_nonneg_right (le_max_left _ _) (hD _ _ _).le))
    (fun x ↦ by
      simp only [Real.rpow_natCast]
      have := hsum L hL1 n z hsep 0 le_rfl x
      simpa [dist_comm x, dist_nonneg] using this)
    (fun j x ↦ by
      rw [Real.rpow_natCast, Real.norm_eq_abs]
      refine (hker L hL1 x (z j)).trans (div_le_div_of_nonneg_right ?_ (hD _ _ _).le)
      calc Cr * √(L ^ m) ≤ Cr * (√(2 / ck) * √n) := mul_le_mul_of_nonneg_left hsqrt hCr.le
        _ = Cr * √(2 / ck) * √n := by ring
        _ ≤ A * √n := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  refine ⟨n, t, fun i ↦ ?_, hto, ?_, fun i x ↦ (htb i x).trans (le_max_left _ _)⟩
  · refine Submodule.span_le.2 ?_ (ht i)
    rintro _ ⟨j, rfl⟩
    exact rieszKernel_mem_E β L (z j)
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) hn
    have : η' ≤ η := min_le_left _ _
    linarith

end UBP
