/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BoundedPolynomials.Defs
public import BeurlingLandau.Estimates
public import BeurlingLandau.PlancherelPolya

/-!
# The Bochner–Riesz type kernels (Definition 2.10)

For a cut-off `β` with `β = 1` on `[0, 1 - ε]` the kernels are
`B_L^ε(z, w) = ∑ β(λ_i / L) φ_i(z) φ_i(w)`, `BL.SpectralSystem.kernel` in Lean; `rieszKernel` is the
normalized kernel `b_L^ε`.

## Implementation notes

* The lower bound of `‖B_L^ε(·, w)‖₂²` is proved for all `ε ≤ 1` at once: `β² ≥ 1/2` on some
  `[0, δ]` with `δ > 0`, and the local estimates of `K_{δL}` are used.
* `exists_integral_decay_mul_decay_le` does not split the integral: the integrand is at most the sum
  of the two bounds everywhere. NOTEBOOK: in (2.5) the printed factor `L^m` on the right is
  spurious.
-/

@[expose] public noncomputable section

open MeasureTheory Module BL

namespace UBP

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ] {S : SpectralSystem M μ} {m : ℕ}

/-- The normalized kernel `b_L^ε(z, w) = B_L^ε(z, w) / ‖B_L^ε(·, w)‖₂`. -/
def rieszKernel (S : SpectralSystem M μ) (β : ℝ → ℝ) (L : ℝ) : M → M → ℝ :=
  normalizedKernel μ (S.kernel β L)

/-- `∫ B(z, w) B(z, w') dμ(z)` is the kernel of the multiplier `H²` at `(w, w')`. -/
theorem integral_kernel_mul_kernel (H : ℝ → ℝ) (L : ℝ) (w w' : M) :
    ∫ z, S.kernel H L z w * S.kernel H L z w' ∂μ = S.kernel (fun x ↦ H x ^ 2) L w w' := by
  have hi : Integrable (fun z ↦ S.kernel H L z w') μ := by
    simp only [S.kernel_comm H L _ w']
    exact integrable_of_continuous_compact (S.continuous_kernel_right H L w')
  have e : (fun z ↦ S.kernel H L z w') =
      fun z ↦ ∑ j ∈ S.idx L, (H (S.lam j / L) * S.φ j w') * S.φ j z :=
    funext fun z ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h1 : ∫ z, S.kernel H L z w * S.kernel H L z w' ∂μ =
      S.transform H L (fun z ↦ S.kernel H L z w') w :=
    integral_congr_ae (.of_forall fun z ↦ by simp only [S.kernel_comm H L z w])
  rw [h1, S.transform_eq_sum H L hi]
  refine Finset.sum_congr rfl fun i hi' ↦ ?_
  rw [e, S.coef_sum, ite_eq_left (S.mem_idx.1 hi')]
  ring

/-- `‖B_L^ε(·, w)‖₂² ≃ L^m`. -/
theorem exists_integral_kernel_sq_bounds (h : S.IsLocalized m) {ε : ℝ} (hε : ε ≤ 1) {β : ℝ → ℝ}
    (hβ : IsCutoff ε β) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ w : M,
      c * L ^ m ≤ ∫ z, S.kernel β L z w ^ 2 ∂μ ∧ ∫ z, S.kernel β L z w ^ 2 ∂μ ≤ C * L ^ m := by
  rcases isEmpty_or_nonempty M with _ | _
  · exact ⟨1, 1, one_pos, one_pos, fun _ _ w ↦ isEmptyElim w⟩
  have hβ2 := hβ.sq
  have h0 : β 0 = 1 := hβ.eq_one 0 (by simpa using hε)
  obtain ⟨δ, hδ, hδ1, hδβ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ x, 0 ≤ x → x ≤ δ → 1 / 2 ≤ β x ^ 2 := by
    have hc : Continuous fun x ↦ β x ^ 2 := hβ.contDiff.continuous.pow 2
    have : ∀ᶠ x in nhds (0 : ℝ), 1 / 2 < β x ^ 2 :=
      hc.continuousAt.eventually_const_lt (by simp only [h0]; norm_num)
    obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff.1 this
    refine ⟨min (r / 2) 1, lt_min (half_pos hr) one_pos, min_le_right _ _, fun x hx hxr ↦ ?_⟩
    refine (H ?_).le
    rw [Real.dist_0_eq_abs, abs_of_nonneg hx]
    exact (hxr.trans (min_le_left _ _)).trans_lt (half_lt_self hr)
  obtain ⟨c₀, C, hc₀, hC, hdiag⟩ := h.exists_diag_bounds
  obtain ⟨c₁, hc₁, hpos⟩ := h.diag_pos
  refine ⟨min c₀ c₁ * δ ^ m / 2, C, by have := lt_min hc₀ hc₁; positivity, hC, fun L hL w ↦ ?_⟩
  have hL0 : 0 < L := one_pos.trans_le hL
  have e : ∫ z, S.kernel β L z w ^ 2 ∂μ = S.kernel (fun x ↦ β x ^ 2) L w w := by
    rw [← S.integral_kernel_sq]
    simp only [S.kernel_comm β L _ w]
  rw [e]
  refine ⟨?_, (S.kernel_le_K hβ2 w).trans (hdiag L hL w).2⟩
  have hK : min c₀ c₁ * (δ * L) ^ m ≤ S.K (δ * L) w w := by
    have hδL : 0 ≤ δ * L := mul_nonneg hδ.le hL0.le
    rcases le_or_gt 1 (δ * L) with h1 | h1
    · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
        (hdiag _ h1 w).1
    · exact le_trans (mul_le_of_le_one_right (lt_min hc₀ hc₁).le (pow_le_one₀ hδL h1.le))
        ((min_le_right _ _).trans (hpos _ hδL w))
  have hsub : S.idx (δ * L) ⊆ S.idx L := fun i hi ↦
    S.mem_idx.2 ((S.mem_idx.1 hi).trans (mul_le_of_le_one_left hL0.le hδ1))
  have hhalf : S.K (δ * L) w w / 2 ≤ S.kernel (fun x ↦ β x ^ 2) L w w := by
    unfold SpectralSystem.K SpectralSystem.kernel
    rw [Finset.sum_div]
    refine le_trans (Finset.sum_le_sum fun i hi ↦ ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ ?_)
    · have := hδβ (S.lam i / L) (div_nonneg (S.lam_nonneg i) hL0.le)
        ((div_le_iff₀ hL0).2 (S.mem_idx.1 hi))
      nlinarith [mul_self_nonneg (S.φ i w)]
    · rw [mul_assoc]
      exact mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
  refine le_trans ?_ hhalf
  rw [mul_pow] at hK
  calc min c₀ c₁ * δ ^ m / 2 * L ^ m = min c₀ c₁ * (δ ^ m * L ^ m) / 2 := by ring
    _ ≤ S.K (δ * L) w w / 2 := by gcongr

/-- The kernels reproduce `E_{(1-ε)L}`. -/
theorem integral_mul_kernel {ε L : ℝ} (hL : 0 < L) {β : ℝ → ℝ} (hβ : IsCutoff ε β) {f : M → ℝ}
    (hf : f ∈ S.E ((1 - ε) * L)) (w : M) : ∫ z, f z * S.kernel β L z w ∂μ = f w := by
  have hε := hβ.pos
  have hf' : f ∈ S.E L := S.E_mono (by nlinarith) hf
  have hi : Integrable f μ := integrable_of_continuous_compact (S.continuous_of_mem_E hf)
  have h1 : ∫ z, f z * S.kernel β L z w ∂μ = S.transform β L f w :=
    integral_congr_ae (.of_forall fun z ↦ by simp only [S.kernel_comm β L z w, mul_comm])
  have hc : ∀ i, ¬ S.lam i ≤ (1 - ε) * L → S.coef (μ := μ) f i = 0 := fun i h ↦ by
    have e : f = fun z ↦ ∑ j ∈ S.idx ((1 - ε) * L), S.coef f j * S.φ j z :=
      funext (S.eq_sum_coef hf)
    rw [e, S.coef_sum, ite_eq_right h]
  rw [h1, S.transform_eq_sum β L hi, S.eq_sum_coef hf' w]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : S.lam i ≤ (1 - ε) * L
  · rw [hβ.eq_one _ (by
      rw [abs_of_nonneg (div_nonneg (S.lam_nonneg i) hL.le), div_le_iff₀ hL]; exact h), one_mul]
  · rw [hc i h]; ring

/-- (2.3) for the normalized kernels. -/
theorem exists_abs_rieszKernel_le (h : S.IsLocalized m) {ε : ℝ} (hε : ε ≤ 1) {β : ℝ → ℝ}
    (hβ : IsCutoff ε β) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ z w : M,
      |rieszKernel S β L z w| ≤ C * √(L ^ m) / (1 + L * dist z w) ^ N := by
  obtain ⟨c, _, hc, _, hb⟩ := exists_integral_kernel_sq_bounds h hε hβ
  obtain ⟨C, hC, hd⟩ := h.kernel_decay β hβ.toIsMultiplier N
  refine ⟨C / √c, div_pos hC (Real.sqrt_pos.2 hc), fun L hL z w ↦ ?_⟩
  have hL0 : 0 < L := one_pos.trans_le hL
  have hLm : 0 < L ^ m := pow_pos hL0 m
  have hD : 0 < (1 + L * dist z w) ^ N :=
    pow_pos (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hL0.le dist_nonneg)) N
  unfold rieszKernel normalizedKernel
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc |S.kernel β L z w| / √(∫ x, S.kernel β L x w ^ 2 ∂μ)
      ≤ (C * L ^ m / (1 + L * dist z w) ^ N) / √(c * L ^ m) :=
        div_le_div₀ (div_nonneg (mul_nonneg hC.le hLm.le) hD.le) (hd L hL z w)
          (Real.sqrt_pos.2 (mul_pos hc hLm)) (Real.sqrt_le_sqrt (hb L hL w).1)
    _ = C / √c * (L ^ m / √(L ^ m)) / (1 + L * dist z w) ^ N := by
        rw [Real.sqrt_mul hc.le]; ring
    _ = C / √c * √(L ^ m) / (1 + L * dist z w) ^ N := by rw [Real.div_sqrt]

/-- The estimate of the integral on p. 888, with the partition `M = A ∪ B`:
`∫ L^m (1 + L d(z, w))^{-N} (1 + L d(z, w'))^{-N} dμ(z) ≤ C (1 + L d(w, w'))^{-N}` for `N > m`. -/
theorem exists_integral_decay_mul_decay_le (h : S.IsLocalized m) {N : ℕ} (hN : m < N) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ w w' : M,
      ∫ z, L ^ m / ((1 + L * dist z w) ^ N * (1 + L * dist z w') ^ N) ∂μ ≤
        C / (1 + L * dist w w') ^ N := by
  rcases isEmpty_or_nonempty M with _ | _
  · exact ⟨1, one_pos, fun _ _ w ↦ isEmptyElim w⟩
  obtain ⟨C, hC, hI⟩ := h.exists_integral_decay_le hN
  refine ⟨2 ^ N * (C + C), by positivity, fun L hL w w' ↦ ?_⟩
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hpos : ∀ x y : M, (0 : ℝ) < 1 + L * dist x y := fun x y ↦
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hL0 dist_nonneg)
  have hint : ∀ v : M, Integrable (fun z ↦ L ^ m / (1 + L * dist z v) ^ N) μ := fun v ↦
    integrable_of_continuous_compact
      (continuous_decay_dist hL0 _ N continuous_id continuous_const)
  have hle : ∀ v : M, ∫ z, L ^ m / (1 + L * dist z v) ^ N ∂μ ≤ C := fun v ↦ by
    have := hI L hL 0 le_rfl v
    simpa [dist_nonneg] using this
  set D := (1 + L * dist w w') ^ N
  have : 0 < D := pow_pos (hpos _ _) N
  have key : ∀ z, L ^ m / ((1 + L * dist z w) ^ N * (1 + L * dist z w') ^ N) ≤
      2 ^ N / D * (L ^ m / (1 + L * dist z w) ^ N + L ^ m / (1 + L * dist z w') ^ N) := by
    intro z
    have htri : 1 + L * dist w w' ≤ (1 + L * dist z w) + (1 + L * dist z w') := by
      have := mul_le_mul_of_nonneg_left (dist_triangle_left w w' z) hL0
      linarith
    have := pow_pos (hpos z w) N
    have := pow_pos (hpos z w') N
    have aux : ∀ a b : ℝ, 0 < a → 0 < b → 1 + L * dist w w' ≤ 2 * a →
        L ^ m / (a ^ N * b ^ N) ≤ 2 ^ N / D * (L ^ m / b ^ N) := fun a b ha hb hab ↦ by
      have h2 : D ≤ 2 ^ N * a ^ N := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (hpos _ _).le hab N
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      calc L ^ m * (D * b ^ N) ≤ L ^ m * (2 ^ N * a ^ N * b ^ N) := by gcongr
        _ = 2 ^ N * L ^ m * (a ^ N * b ^ N) := by ring
    rw [mul_add]
    rcases le_total (1 + L * dist z w') (1 + L * dist z w) with hab | hab
    · refine (aux _ _ (hpos z w) (hpos z w') (by linarith)).trans
        (le_add_of_nonneg_left (by positivity))
    · rw [mul_comm ((1 + L * dist z w) ^ N)]
      refine (aux _ _ (hpos z w') (hpos z w) (by linarith)).trans
        (le_add_of_nonneg_right (by positivity))
  calc ∫ z, L ^ m / ((1 + L * dist z w) ^ N * (1 + L * dist z w') ^ N) ∂μ
      ≤ ∫ z, 2 ^ N / D * (L ^ m / (1 + L * dist z w) ^ N +
          L ^ m / (1 + L * dist z w') ^ N) ∂μ :=
        integral_mono_of_nonneg (.of_forall fun z ↦ by
          have := hpos z w; have := hpos z w'; positivity)
          (((hint w).add (hint w')).const_mul _) (.of_forall key)
    _ = 2 ^ N / D * (∫ z, L ^ m / (1 + L * dist z w) ^ N ∂μ +
          ∫ z, L ^ m / (1 + L * dist z w') ^ N ∂μ) := by
        rw [integral_const_mul, integral_add (hint w) (hint w')]
    _ ≤ 2 ^ N / D * (C + C) := by gcongr <;> apply hle
    _ = 2 ^ N * (C + C) / D := by ring

/-- (2.6): the decay of the Gram matrix of the normalized kernels. -/
theorem exists_abs_gram_le (h : S.IsLocalized m) {ε : ℝ} (hε : ε ≤ 1) {β : ℝ → ℝ}
    (hβ : IsCutoff ε β) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ w w' : M,
      |∫ z, rieszKernel S β L z w * rieszKernel S β L z w' ∂μ| ≤
        C / (1 + L * dist w w') ^ N := by
  obtain ⟨c, _, hc, _, hb⟩ := exists_integral_kernel_sq_bounds h hε hβ
  obtain ⟨C, hC, hd⟩ := h.kernel_decay _ hβ.sq.toIsMultiplier N
  refine ⟨C / c, div_pos hC hc, fun L hL w w' ↦ ?_⟩
  have hL0 : 0 < L := one_pos.trans_le hL
  have hLm : 0 < L ^ m := pow_pos hL0 m
  have hD : 0 < (1 + L * dist w w') ^ N :=
    pow_pos (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hL0.le dist_nonneg)) N
  have e : ∫ z, rieszKernel S β L z w * rieszKernel S β L z w' ∂μ =
      S.kernel (fun x ↦ β x ^ 2) L w w' /
        (√(∫ x, S.kernel β L x w ^ 2 ∂μ) * √(∫ x, S.kernel β L x w' ^ 2 ∂μ)) := by
    unfold rieszKernel normalizedKernel
    simp only [div_mul_div_comm]
    rw [integral_div, integral_kernel_mul_kernel]
  have hν : c * L ^ m ≤
      √(∫ x, S.kernel β L x w ^ 2 ∂μ) * √(∫ x, S.kernel β L x w' ^ 2 ∂μ) := by
    calc c * L ^ m = √(c * L ^ m) * √(c * L ^ m) :=
          (Real.mul_self_sqrt (mul_pos hc hLm).le).symm
      _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt (hb L hL w).1) (Real.sqrt_le_sqrt (hb L hL w').1)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [e, abs_div, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  calc |S.kernel (fun x ↦ β x ^ 2) L w w'| /
        (√(∫ x, S.kernel β L x w ^ 2 ∂μ) * √(∫ x, S.kernel β L x w' ^ 2 ∂μ))
      ≤ (C * L ^ m / (1 + L * dist w w') ^ N) / (c * L ^ m) :=
        div_le_div₀ (div_nonneg (mul_nonneg hC.le hLm.le) hD.le) (hd L hL w w')
          (mul_pos hc hLm) hν
    _ = C / c / (1 + L * dist w w') ^ N := by
        field_simp

end UBP
