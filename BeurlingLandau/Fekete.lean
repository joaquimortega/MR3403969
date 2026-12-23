/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Interpolation

/-!
# Fekete points

Section 5.1: existence of Fekete points, Lagrange functions, and the relation of Fekete families
with Marcinkiewicz–Zygmund families (Theorem 9) and interpolating families (Theorem 10).

## Implementation notes

* Both theorems use the weights `p(z, w) = b(z, w) / b(z, z)`, where `b` is the kernel of degree `ℓ`
  of a cut-off function. In Theorem 10 the interpolating function is `∑_j c_j p(z_j, z) l_j(z)`,
  with the weight normalized at the node `z_j`.
* NOTEBOOK: the paper writes `p(z, z_j)` in the operator of Theorem 10; its denominator depends on
  `z`, so that the function need not belong to `E_L`.
* Theorem 9 is split into its lower inequality (`exists_lower_of_isFeketeFamily`) and the rest, and
  Theorem 10 into the construction of the interpolants (`exists_interpolant_of_isFekete`) and the
  rest.
-/

@[expose] public section

open MeasureTheory Module Filter
open scoped ContDiff ENNReal Topology

namespace BL

section

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [Nonempty M]

omit [TopologicalSpace M] [CompactSpace M] [Nonempty M] in
/-- A set of Fekete points of `V` has `dim V` points. -/
theorem IsFekete.finrank_eq {V : Submodule ℝ (M → ℝ)} {n : ℕ} {z : Fin n → M} (hz : IsFekete V z) :
    finrank ℝ V = n := by
  obtain ⟨b, -⟩ := hz
  rw [finrank_eq_card_basis b, Fintype.card_fin]

/-- Fekete points exist. -/
theorem exists_isFekete (V : Submodule ℝ (M → ℝ)) [FiniteDimensional ℝ V]
    (hV : ∀ f ∈ V, Continuous f) : ∃ z : Fin (finrank ℝ V) → M, IsFekete V z := by
  set b := finBasis ℝ V
  have hcont : Continuous fun x : Fin (finrank ℝ V) → M ↦
      |(Matrix.of fun i j ↦ (b i : M → ℝ) (x j)).det| :=
    (Continuous.matrix_det (continuous_matrix fun i j ↦
      (hV _ (b i).property).comp (continuous_apply j))).abs
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  exact ⟨z, b, fun x ↦ hz (Set.mem_univ x)⟩

omit [TopologicalSpace M] [CompactSpace M] [Nonempty M] in
/-- The determinant of a basis of a space of functions does not vanish at some points. -/
private theorem exists_det_ne_zero {V : Submodule ℝ (M → ℝ)} {n : ℕ} (b : Basis (Fin n) ℝ V) :
    ∃ x : Fin n → M, (Matrix.of fun i j ↦ (b i : M → ℝ) (x j)).det ≠ 0 := by
  set v : M → (Fin n → ℝ) := fun x i ↦ (b i : M → ℝ) x with hv
  have htop : Submodule.span ℝ (Set.range v) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hbot⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne)
      inferInstance
    set a : Fin n → ℝ := fun i ↦ f (Pi.single i 1)
    have hfa : ∀ w : Fin n → ℝ, f w = ∑ i, w i * a i := fun w ↦ by
      conv_lhs => rw [pi_eq_sum_univ' w]
      simp only [map_sum, map_smul, smul_eq_mul, a]
    have hsum : ∑ i, a i • b i = 0 := by
      apply Subtype.ext
      funext x
      have h0 : f (v x) = 0 := by
        have : f (v x) ∈ (Submodule.span ℝ (Set.range v)).map f :=
          Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_range_self x))
        rwa [hbot, Submodule.mem_bot] at this
      rw [hfa] at h0
      simpa [hv, mul_comm] using h0
    have ha := Fintype.linearIndependent_iff.1 b.linearIndependent a hsum
    exact hf (LinearMap.ext fun w ↦ by simp [hfa, ha])
  obtain ⟨t, hts, hspan, hli⟩ := exists_linearIndependent ℝ (Set.range v)
  have : Finite t := hli.finite
  have : Fintype t := Fintype.ofFinite t
  let B : Basis t ℝ (Fin n → ℝ) := Basis.mk hli (by rw [Subtype.range_coe, hspan, htop])
  have hcard : Fintype.card t = n := by
    rw [← finrank_eq_card_basis B, finrank_fin_fun]
  let e : Fin n ≃ t := (Fintype.equivFinOfCardEq hcard).symm
  have hx : ∀ j, ∃ x, v x = (e j : Fin n → ℝ) := fun j ↦ hts (e j).property
  choose x hx using hx
  refine ⟨x, ?_⟩
  have hcol : LinearIndependent ℝ (Matrix.of fun i j ↦ (b i : M → ℝ) (x j)).col := by
    have : (Matrix.of fun i j ↦ (b i : M → ℝ) (x j)).col = fun j ↦ (e j : Fin n → ℝ) := by
      funext j
      rw [← hx j]
      rfl
    rw [this]
    exact hli.comp e e.injective
  rw [Matrix.linearIndependent_col_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at hcol
  exact hcol.ne_zero

omit [TopologicalSpace M] [CompactSpace M] [Nonempty M] in
/-- The Lagrange functions of a set of Fekete points: they are in `V`, `l_i(z_j) = δ_ij` and
`|l_i| ≤ 1`. -/
theorem IsFekete.exists_lagrange {V : Submodule ℝ (M → ℝ)} {n : ℕ} {z : Fin n → M}
    (hz : IsFekete V z) :
    ∃ l : Fin n → M → ℝ, (∀ i, l i ∈ V) ∧ (∀ i j, l i (z j) = if i = j then 1 else 0) ∧
      (∀ i x, |l i x| ≤ 1) ∧
      ∀ f ∈ V, ∀ x, f x = ∑ j, f (z j) * l j x := by
  obtain ⟨b, hb⟩ := hz
  set A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (b i : M → ℝ) (z j) with hAdef
  have hdet : A.det ≠ 0 := by
    obtain ⟨x, hx⟩ := exists_det_ne_zero b
    intro h0
    have : |(Matrix.of fun i j ↦ (b i : M → ℝ) (x j)).det| ≤ |A.det| := hb x
    rw [h0, abs_zero] at this
    exact hx (abs_nonpos_iff.1 this)
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.2 hdet
  set l : Fin n → M → ℝ := fun j x ↦ (A⁻¹.mulVec fun i ↦ (b i : M → ℝ) x) j with hl
  have hmem : ∀ j, l j ∈ V := by
    intro j
    have : l j = ((∑ i, A⁻¹ j i • b i : V) : M → ℝ) := by
      funext x
      simp [hl, Matrix.mulVec, dotProduct]
    rw [this]
    exact Submodule.coe_mem _
  have hdelta : ∀ i j, l i (z j) = if i = j then 1 else 0 := by
    intro i j
    have : l i (z j) = (A⁻¹ * A) i j := by
      simp [hl, hAdef, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    rw [this, Matrix.nonsing_inv_mul A hunit, Matrix.one_apply]
  refine ⟨l, hmem, hdelta, fun j x ↦ ?_, fun f hf x ↦ ?_⟩
  · set v : Fin n → ℝ := fun i ↦ (b i : M → ℝ) x
    have h1 : A.det * l j x = (A.updateCol j v).det := by
      have h2 : A.mulVec (A⁻¹.mulVec v) = v := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit, Matrix.one_mulVec]
      have h3 : A.cramer v = A.det • A⁻¹.mulVec v := by
        conv_lhs => rw [← h2]
        rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
          Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [← Matrix.cramer_apply, h3]
      rfl
    have h4 : A.updateCol j v =
        Matrix.of fun i k ↦ (b i : M → ℝ) (Function.update z j x k) := by
      ext i k
      rw [Matrix.updateCol_apply, Matrix.of_apply]
      rcases eq_or_ne k j with rfl | hk
      · simp [v]
      · simp [hk, hAdef]
    have h5 : |A.det * l j x| ≤ |A.det| * 1 := by
      rw [h1, h4, mul_one]
      exact hb _
    rw [abs_mul] at h5
    exact le_of_mul_le_mul_left h5 (abs_pos.2 hdet)
  · set g : V := ⟨f, hf⟩ - ∑ j, f (z j) • ⟨l j, hmem j⟩ with hg
    have hgx : ∀ y, (g : M → ℝ) y = f y - ∑ j, f (z j) * l j y := fun y ↦ by
      simp [hg]
    have hgz : ∀ k, (g : M → ℝ) (z k) = 0 := fun k ↦ by
      rw [hgx]
      simp [hdelta]
    have hrepr : ∀ y, (g : M → ℝ) y = ∑ i, b.repr g i * (b i : M → ℝ) y := fun y ↦ by
      have h1 := congrArg (fun w : V ↦ (w : M → ℝ) y) (b.sum_repr g)
      simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
        smul_eq_mul] at h1
      exact h1.symm
    have h0 : Matrix.vecMul (fun i ↦ b.repr g i) A = 0 := by
      funext k
      simpa [Matrix.vecMul, dotProduct, hAdef, ← hrepr] using hgz k
    have hc := Matrix.eq_zero_of_vecMul_eq_zero hdet h0
    have h1 : (g : M → ℝ) x = 0 := by
      rw [hrepr]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [show b.repr g i = 0 from congrFun hc i, zero_mul]
    rw [hgx] at h1
    linarith

end

namespace SpectralSystem.IsLocalized

variable {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M] [MeasurableSpace M]
  [BorelSpace M]
  {μ : Measure M} [IsFiniteMeasure μ] {S : SpectralSystem M μ} {m : ℕ}

omit [Nonempty M] in
/-- Fekete points of `E_L` are separated, with a constant independent of `L`. -/
private theorem exists_separated_of_isFekete (h : S.IsLocalized m) :
    ∃ s : ℝ, 0 < s ∧ ∀ L : ℝ, 1 ≤ L → ∀ (n : ℕ) (z : Fin n → M), IsFekete (S.E L) z →
      ∀ j k, j ≠ k → s / L ≤ dist (z j) (z k) := by
  obtain ⟨C, hC, hb⟩ := h.exists_bernstein
  refine ⟨C⁻¹, inv_pos.2 hC, fun L hL n z hz j k hjk ↦ ?_⟩
  obtain ⟨l, hmem, hdelta, hle, -⟩ := hz.exists_lagrange
  have h1 := hb L hL (l j) (hmem j) 1 (hle j) (z j) (z k)
  rw [hdelta, hdelta, ite_eq_left rfl, ite_eq_right hjk, sub_zero, abs_one, mul_one] at h1
  have hL0 : 0 < L := one_pos.trans_le hL
  rw [div_le_iff₀ hL0, inv_le_iff_one_le_mul₀ hC]
  linarith

omit [Nonempty M] in
/-- Fekete families are uniformly separated (first part of the proof of Theorem 9). -/
theorem uniformlySeparated_of_isFeketeFamily (h : S.IsLocalized m) {Z : TriangularFamily M}
    (hZ : IsFeketeFamily S.E Z) : Z.UniformlySeparated := by
  obtain ⟨s, hs, hsep⟩ := exists_separated_of_isFekete h
  exact ⟨s, hs, fun L hL j k hjk ↦ hsep L hL _ _ (hZ L hL) j k hjk⟩

omit [CompactSpace M] [Nonempty M] [BorelSpace M] [IsFiniteMeasure μ] in
/-- The normalized kernels of degree `ℓ`, used as weights in Theorems 9 and 10. -/
private theorem exists_peak (h : S.IsLocalized m) :
    ∃ D : ℝ, 0 < D ∧ ∀ ℓ : ℝ, 1 ≤ ℓ → ∃ p : M → M → ℝ,
      (∀ z, p z ∈ S.E ℓ) ∧ (∀ z, p z z = 1) ∧ (∀ w, Continuous fun z ↦ p z w) ∧
      ∀ z w, |p z w| ≤ D / (1 + ℓ * dist z w) ^ (m + 1) ∧
        |p w z| ≤ D / (1 + ℓ * dist z w) ^ (m + 1) := by
  obtain ⟨β, hβ⟩ := exists_isCutoff (ε := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨c, hc, hdiag⟩ := h.exists_le_kernel_diag
  obtain ⟨C, hC, hdec⟩ := h.kernel_decay β hβ.toIsMultiplier (m + 1)
  refine ⟨C / c, div_pos hC hc, fun ℓ hℓ ↦ ?_⟩
  have hℓ0 : 0 < ℓ := one_pos.trans_le hℓ
  have hpos : ∀ z, 0 < S.kernel β ℓ z z := fun z ↦
    (mul_pos hc (pow_pos hℓ0 m)).trans_le (hdiag β hβ ℓ hℓ z)
  have hbound : ∀ z w, |S.kernel β ℓ z w / S.kernel β ℓ z z| ≤
      C / c / (1 + ℓ * dist z w) ^ (m + 1) := by
    intro z w
    have hd : 0 < (1 + ℓ * dist z w) ^ (m + 1) := by
      have := dist_nonneg (x := z) (y := w)
      positivity
    rw [abs_div, abs_of_pos (hpos z), div_le_iff₀ (hpos z)]
    refine (hdec ℓ hℓ z w).trans ?_
    have h1 := hdiag β hβ ℓ hℓ z
    have h2 : C / c / (1 + ℓ * dist z w) ^ (m + 1) * (c * ℓ ^ m) =
        C * ℓ ^ m / (1 + ℓ * dist z w) ^ (m + 1) := by
      field_simp
    rw [← h2]
    exact mul_le_mul_of_nonneg_left h1 (div_nonneg (div_nonneg hC.le hc.le) hd.le)
  refine ⟨fun z w ↦ S.kernel β ℓ z w / S.kernel β ℓ z z, fun z ↦ ?_, fun z ↦ ?_, fun w ↦ ?_,
    fun z w ↦ ⟨hbound z w, ?_⟩⟩
  · have : (fun w ↦ S.kernel β ℓ z w / S.kernel β ℓ z z) =
        (S.kernel β ℓ z z)⁻¹ • S.kernel β ℓ z := by
      funext w
      simp [div_eq_inv_mul]
    change (fun w ↦ S.kernel β ℓ z w / S.kernel β ℓ z z) ∈ S.E ℓ
    rw [this]
    exact Submodule.smul_mem _ _ (S.kernel_mem_E β ℓ z)
  · exact div_self (hpos z).ne'
  · exact ((S.continuous_kernel β ℓ).comp (continuous_id.prodMk continuous_const)).div
      ((S.continuous_kernel β ℓ).comp (continuous_id.prodMk continuous_id))
      fun z ↦ (hpos z).ne'
  · rw [dist_comm]
    exact hbound w z

omit [Nonempty M] in
/-- The weights of Theorems 9 and 10: their sums over separated points and their integrals. -/
private theorem exists_weight_bounds (h : S.IsLocalized m) (D : ℝ) (hD : 0 < D) {s : ℝ}
    (hs : 0 < s) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ ℓ : ℝ, 1 ≤ ℓ → ∀ (n : ℕ) (y : Fin n → M),
      (∀ i j, i ≠ j → s / ℓ ≤ dist (y i) (y j)) → ∀ a : M → Fin n → ℝ,
      (∀ j, Continuous fun x ↦ a x j) →
      (∀ x j, |a x j| ≤ D / (1 + ℓ * dist x (y j)) ^ (m + 1)) →
      ∀ v : Fin n → ℝ, ∫ x, (∑ j, a x j * v j) ^ 2 ∂μ ≤ A * (B / ℓ ^ m) * ∑ j, v j ^ 2 := by
  have hm : m < m + 1 := Nat.lt_succ_self m
  obtain ⟨Cs, hCs, hsum⟩ := h.exists_sum_decay_le hm hs
  obtain ⟨Ci, hCi, hint⟩ := h.exists_integral_decay_le hm
  refine ⟨D * Cs, D * Ci, mul_pos hD hCs, mul_pos hD hCi,
    fun ℓ hℓ n y hy a ha hle v ↦ ?_⟩
  have : 0 < ℓ := one_pos.trans_le hℓ
  refine integral_sq_sum_le (fun j ↦ integrable_of_continuous_compact (ha j))
    (mul_pos hD hCs).le (fun x ↦ ?_) (fun j ↦ ?_) v
  · have h1 := hsum ℓ hℓ n y hy 0 le_rfl x
    simp only [zero_div, dist_nonneg, Finset.filter_true, add_zero, one_pow, div_one] at h1
    calc ∑ j, |a x j| ≤ ∑ j, D * (1 / (1 + ℓ * dist (y j) x) ^ (m + 1)) := by
          refine Finset.sum_le_sum fun j _ ↦ (hle x j).trans_eq ?_
          rw [dist_comm, mul_one_div]
      _ ≤ D * Cs := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left h1 hD.le
  · have h1 := hint ℓ hℓ 0 le_rfl (y j)
    simp only [zero_div, dist_nonneg, Set.ofPred_true, Measure.restrict_univ, add_zero, one_pow,
      div_one] at h1
    have hcont : Continuous fun x ↦ ℓ ^ m / (1 + ℓ * dist x (y j)) ^ (m + 1) :=
      continuous_decay_dist (by positivity) _ _ continuous_id continuous_const
    calc ∫ x, |a x j| ∂μ
        ≤ ∫ x, D / ℓ ^ m * (ℓ ^ m / (1 + ℓ * dist x (y j)) ^ (m + 1)) ∂μ := by
          refine integral_mono (integrable_of_continuous_compact (ha j)).abs
            ((integrable_of_continuous_compact hcont).const_mul _) fun x ↦ (hle x j).trans_eq ?_
          field_simp
      _ ≤ D / ℓ ^ m * Ci := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = D * Ci / ℓ ^ m := by ring

/-- A linear combination of functions of `V`, written pointwise, belongs to `V`. -/
private theorem sum_mul_const_mem {X : Type*} {V : Submodule ℝ (X → ℝ)} {n : ℕ}
    {g : Fin n → X → ℝ} (hg : ∀ j, g j ∈ V) (c : Fin n → ℝ) :
    (fun x ↦ ∑ j, g j x * c j) ∈ V := by
  have e : (fun x ↦ ∑ j, g j x * c j) = ∑ j, c j • g j := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [e]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hg j)

omit [Nonempty M] in
/-- `∫ (∑_j l_j c_j)² ≤ μ(M) n ∑_j c_j²` if the continuous functions `l_j` are bounded by `1`. -/
private theorem integral_sq_sum_mul_le {n : ℕ} {l : Fin n → M → ℝ} (hl : ∀ j, Continuous (l j))
    (hle : ∀ j x, |l j x| ≤ 1) (c : Fin n → ℝ) :
    ∫ x, (∑ j, l j x * c j) ^ 2 ∂μ ≤ μ.real Set.univ * (n * ∑ j, c j ^ 2) := by
  have hpt : ∀ x, (∑ j, l j x * c j) ^ 2 ≤ n * ∑ j, c j ^ 2 := by
    intro x
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
    refine (Finset.sum_le_sum fun j _ ↦ (sq_le_one_iff_abs_le_one _).2 (hle j x)).trans_eq ?_
    simp
  have hc : Continuous fun x ↦ ∑ j, l j x * c j :=
    continuous_finsetSum _ fun j _ ↦ (hl j).mul continuous_const
  refine (integral_mono (integrable_of_continuous_compact (hc.pow 2))
    (integrable_const _) hpt).trans_eq ?_
  rw [integral_const, smul_eq_mul]

/-- A small `ε' ∈ (0, 1)` with `C ε' ≤ ε`, for the constant `C` of the product property. -/
private theorem exists_small_degree (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ε' : ℝ, 0 < ε' ∧ ε' < 1 ∧ C * ε' ≤ ε := by
  set C₀ := max C 1
  have hC₀ : 0 < C₀ := one_pos.trans_le (le_max_right _ _)
  have h0 : 0 < min (ε / C₀) (1 / 2) := lt_min (div_pos hε hC₀) (by norm_num)
  refine ⟨_, h0, (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  calc C * min (ε / C₀) (1 / 2) ≤ C₀ * (ε / C₀) :=
        mul_le_mul (le_max_left _ _) (min_le_left _ _) h0.le hC₀.le
    _ = ε := by field_simp

/-- The lower inequality of Theorem 9. -/
private theorem exists_lower_of_isFeketeFamily (h : S.IsLocalized m) (hS : IsAdmissible S.E)
    {Z : TriangularFamily M} (hZ : IsFeketeFamily S.E Z) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℝ, 1 ≤ L → ∀ f ∈ S.E L,
      ∫ x, f x ^ 2 ∂μ ≤
        K / (finrank ℝ (S.E L) : ℝ) * ∑ j, f (Z.pt ((1 + ε) * L) j) ^ 2 := by
  obtain ⟨C, _, hadm⟩ := hS
  obtain ⟨ε', hε'0, hε'1, hCε⟩ := exists_small_degree C hε
  have h1ε : 0 < 1 + ε := by linarith
  have hdeg : ∀ L : ℝ, 1 ≤ L → 1 ≤ (1 + ε) * L ∧ L ≤ (1 + ε) * L := fun L hL ↦ by
    have : L ≤ (1 + ε) * L := le_mul_of_one_le_left (by linarith) (by linarith)
    exact ⟨hL.trans this, this⟩
  have hcard : ∀ L : ℝ, 1 ≤ L →
      finrank ℝ (S.E ((1 + ε) * L)) = Z.card ((1 + ε) * L) := fun L hL ↦
    (hZ _ (hdeg L hL).1).finrank_eq
  obtain ⟨s, hs, hsep⟩ := exists_separated_of_isFekete h
  have hsepL : ∀ L : ℝ, 1 ≤ L → ∀ j k, j ≠ k →
      s / (1 + ε) / L ≤ dist (Z.pt ((1 + ε) * L) j) (Z.pt ((1 + ε) * L) k) := by
    intro L hL j k hjk
    rw [div_div]
    exact hsep _ (hdeg L hL).1 _ _ (hZ _ (hdeg L hL).1) j k hjk
  obtain ⟨D, hD, hpeak⟩ := exists_peak h
  have hs' : 0 < s / (1 + ε) * ε' := mul_pos (div_pos hs h1ε) hε'0
  obtain ⟨A, B, hA, hB, hweight⟩ := exists_weight_bounds h D hD hs'
  obtain ⟨_, Ck, _, hCk, hk⟩ := h.exists_finrank_bounds
  set K₁ : ℝ := (finrank ℝ (S.E ((1 + ε) * (1 / ε'))) : ℝ)
  set K₀ : ℝ := (finrank ℝ (S.E (1 / ε')) : ℝ)
  set C₁ : ℝ := A * B * Ck / ε' ^ m
  set C₂ : ℝ := μ.real Set.univ * K₁ * K₀
  have hC₁ : 0 < C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  refine ⟨C₁ + C₂, by positivity, fun L hL f hf ↦ ?_⟩
  have hL0 : 0 < L := one_pos.trans_le hL
  have hkpos := h.finrank_E_pos hL
  set y := Z.pt ((1 + ε) * L)
  have hfek : IsFekete (S.E ((1 + ε) * L)) y := hZ _ (hdeg L hL).1
  obtain ⟨l, hmem, -, hle, hrep⟩ := hfek.exists_lagrange
  have hsum0 : 0 ≤ ∑ j, f (y j) ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  rw [div_mul_eq_mul_div, le_div_iff₀ hkpos, add_mul]
  by_cases hℓ : 1 ≤ ε' * L
  · obtain ⟨p, hpE, hp1, hpc, hpb⟩ := hpeak (ε' * L) hℓ
    have hrepz : ∀ z, f z = ∑ j, p z (y j) * l j z * f (y j) := by
      intro z
      have hmul : f * p z ∈ S.E ((1 + ε) * L) := by
        refine S.E_mono ?_ (hadm ε' hε'0 hε'1 L hL f hf (p z) (hpE z))
        rw [mul_comm (1 + ε)]
        exact mul_le_mul_of_nonneg_left (by linarith) hL0.le
      have h2 := hrep _ hmul z
      simp only [Pi.mul_apply, hp1, mul_one] at h2
      rw [h2]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hsepℓ : ∀ i j, i ≠ j → s / (1 + ε) * ε' / (ε' * L) ≤ dist (y i) (y j) := by
      intro i j hij
      rw [mul_comm (s / (1 + ε)), mul_div_mul_left _ _ hε'0.ne']
      exact hsepL L hL i j hij
    have h3 := hweight (ε' * L) hℓ _ y hsepℓ (fun z j ↦ p z (y j) * l j z)
      (fun j ↦ (hpc _).mul (S.continuous_of_mem_E (hmem j)))
      (fun z j ↦ by
        rw [abs_mul]
        refine le_trans ?_ (hpb z (y j)).1
        exact mul_le_of_le_one_right (abs_nonneg _) (hle j z))
      (fun j ↦ f (y j))
    simp only [← hrepz] at h3
    have h4 : A * (B / (ε' * L) ^ m) * (finrank ℝ (S.E L) : ℝ) ≤ C₁ := by
      have h5 : A * (B / (ε' * L) ^ m) * (finrank ℝ (S.E L) : ℝ) ≤
          A * (B / (ε' * L) ^ m) * (Ck * L ^ m) :=
        mul_le_mul_of_nonneg_left (hk L hL).2 (by positivity)
      refine h5.trans_eq ?_
      simp only [C₁, mul_pow]
      field_simp
    calc (∫ x, f x ^ 2 ∂μ) * (finrank ℝ (S.E L) : ℝ)
        ≤ (A * (B / (ε' * L) ^ m) * ∑ j, f (y j) ^ 2) * (finrank ℝ (S.E L) : ℝ) :=
          mul_le_mul_of_nonneg_right h3 hkpos.le
      _ = A * (B / (ε' * L) ^ m) * (finrank ℝ (S.E L) : ℝ) * ∑ j, f (y j) ^ 2 := by ring
      _ ≤ C₁ * ∑ j, f (y j) ^ 2 := mul_le_mul_of_nonneg_right h4 hsum0
      _ ≤ C₁ * ∑ j, f (y j) ^ 2 + C₂ * ∑ j, f (y j) ^ 2 :=
          le_add_of_nonneg_right (mul_nonneg hC₂ hsum0)
  · have hLε : L ≤ 1 / ε' := by
      rw [le_div_iff₀ hε'0, mul_comm]
      exact (not_le.1 hℓ).le
    have hfE : f ∈ S.E ((1 + ε) * L) := S.E_mono (hdeg L hL).2 hf
    have hn : (Z.card ((1 + ε) * L) : ℝ) ≤ K₁ := by
      rw [← hcard L hL]
      exact Nat.cast_le.2 (Submodule.finrank_mono
        (S.E_mono (mul_le_mul_of_nonneg_left hLε h1ε.le)))
    have hkK : (finrank ℝ (S.E L) : ℝ) ≤ K₀ :=
      Nat.cast_le.2 (Submodule.finrank_mono (S.E_mono hLε))
    have hint : ∫ x, f x ^ 2 ∂μ ≤ μ.real Set.univ * (K₁ * ∑ j, f (y j) ^ 2) := by
      have e : ∀ x, f x = ∑ j, l j x * f (y j) := fun x ↦
        (hrep f hfE x).trans (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
      refine (integral_congr_ae (.of_forall fun x ↦ congrArg (· ^ 2) (e x))).trans_le ?_
      refine (integral_sq_sum_mul_le (fun j ↦ S.continuous_of_mem_E (hmem j)) hle _).trans ?_
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn hsum0) measureReal_nonneg
    calc (∫ x, f x ^ 2 ∂μ) * (finrank ℝ (S.E L) : ℝ)
        ≤ μ.real Set.univ * (K₁ * ∑ j, f (y j) ^ 2) * K₀ :=
          mul_le_mul hint hkK hkpos.le (by positivity)
      _ = C₂ * ∑ j, f (y j) ^ 2 := by ring
      _ ≤ C₁ * ∑ j, f (y j) ^ 2 + C₂ * ∑ j, f (y j) ^ 2 :=
          le_add_of_nonneg_left (mul_nonneg hC₁.le hsum0)

/-- **Theorem 9.** If the system is admissible and `Z` is a Fekete family, then
`𝒵_ε(L) = 𝒵((1 + ε) L)` is a Marcinkiewicz–Zygmund family. (Without the integer part of the paper.)
-/
theorem theorem9 (h : S.IsLocalized m) (hS : IsAdmissible S.E) {Z : TriangularFamily M}
    (hZ : IsFeketeFamily S.E Z)
    {ε : ℝ} (hε : 0 < ε) :
    IsMZ μ S.E ⟨fun L ↦ Z.card ((1 + ε) * L), fun L ↦ Z.pt ((1 + ε) * L)⟩ := by
  have h1ε : 0 < 1 + ε := by linarith
  have hdeg : ∀ L : ℝ, 1 ≤ L → 1 ≤ (1 + ε) * L ∧ L ≤ (1 + ε) * L := fun L hL ↦ by
    have : L ≤ (1 + ε) * L := le_mul_of_one_le_left (by linarith) (by linarith)
    exact ⟨hL.trans this, this⟩
  have hcard : ∀ L : ℝ, 1 ≤ L →
      finrank ℝ (S.E ((1 + ε) * L)) = Z.card ((1 + ε) * L) := fun L hL ↦
    (hZ _ (hdeg L hL).1).finrank_eq
  obtain ⟨s, hs, hsep⟩ := exists_separated_of_isFekete h
  have hsepL : ∀ L : ℝ, 1 ≤ L → ∀ j k, j ≠ k →
      s / (1 + ε) / L ≤ dist (Z.pt ((1 + ε) * L) j) (Z.pt ((1 + ε) * L) k) := by
    intro L hL j k hjk
    rw [div_div]
    exact hsep _ (hdeg L hL).1 _ _ (hZ _ (hdeg L hL).1) j k hjk
  obtain ⟨Cu, hCu, hup⟩ := h.exists_sum_sq_le (div_pos hs h1ε)
  obtain ⟨K, hK, hlow⟩ := exists_lower_of_isFeketeFamily h hS hZ hε
  refine ⟨fun L hL ↦ ?_, Cu + K, by positivity, fun L hL f hf ↦ ⟨?_, ?_⟩⟩
  · exact (Submodule.finrank_mono (S.E_mono (hdeg L hL).2)).trans_eq (hcard L hL)
  · have h1 := hup L hL _ (Z.pt ((1 + ε) * L)) (hsepL L hL) f hf
    have hI : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
    have h2 : (Cu + K)⁻¹ / (finrank ℝ (S.E L) : ℝ) *
        ∑ j, f (Z.pt ((1 + ε) * L) j) ^ 2 =
        (Cu + K)⁻¹ * ((1 / (finrank ℝ (S.E L) : ℝ)) *
          ∑ j, f (Z.pt ((1 + ε) * L) j) ^ 2) := by
      ring
    rw [h2, inv_mul_le_iff₀ (by positivity)]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hI)
  · refine (hlow L hL f hf).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left hCu.le) (Nat.cast_nonneg _)

/-- The interpolants of Theorem 10, with a bound for their norms. -/
private theorem exists_interpolant_of_isFekete (h : S.IsLocalized m) (hS : IsAdmissible S.E)
    {Z : TriangularFamily M} {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hZ : ∀ L : ℝ, 1 - ε ≤ L → IsFekete (S.E L) (Z.pt L)) :
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℝ, 1 ≤ L → ∀ c : Fin (Z.card ((1 - ε) * L)) → ℝ,
      ∃ f ∈ S.E L, (∀ j, f (Z.pt ((1 - ε) * L) j) = c j) ∧
        (∫ x, f x ^ 2 ∂μ) * (finrank ℝ (S.E L) : ℝ) ≤ K * ∑ j, c j ^ 2 := by
  obtain ⟨C, _, hadm⟩ := hS
  obtain ⟨ε', hε'0, hε'1, hCε⟩ := exists_small_degree C hε
  have h1ε : 0 < 1 - ε := by linarith
  have hdeg : ∀ L : ℝ, 1 ≤ L → 1 - ε ≤ (1 - ε) * L ∧ (1 - ε) * L ≤ L := fun L hL ↦
    ⟨le_mul_of_one_le_right h1ε.le hL, mul_le_of_le_one_left (by linarith) (by linarith)⟩
  have hcard : ∀ L : ℝ, 1 ≤ L →
      finrank ℝ (S.E ((1 - ε) * L)) = Z.card ((1 - ε) * L) := fun L hL ↦
    (hZ _ (hdeg L hL).1).finrank_eq
  obtain ⟨s, hs, hsep⟩ := exists_separated_of_isFekete h
  obtain ⟨D, hD, hpeak⟩ := exists_peak h
  obtain ⟨A, B, hA, hB, hweight⟩ := exists_weight_bounds h D hD (mul_pos hs hε'0)
  obtain ⟨_, Ck, _, hCk, hk⟩ := h.exists_finrank_bounds
  set K : ℝ := (finrank ℝ (S.E (1 / (ε' * (1 - ε)))) : ℝ)
  set C₁ : ℝ := A * B * Ck / (ε' * (1 - ε)) ^ m
  set C₂ : ℝ := μ.real Set.univ * K * K
  have hC₁ : 0 < C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  refine ⟨C₁ + C₂, by positivity, fun L hL ↦ ?_⟩
  have hL0 : 0 < L := one_pos.trans_le hL
  have hkpos := h.finrank_E_pos hL
  set L' := (1 - ε) * L with hL'
  have hL'0 : 0 < L' := mul_pos h1ε hL0
  set y := Z.pt L'
  have hfek : IsFekete (S.E L') y := hZ _ (hdeg L hL).1
  obtain ⟨l, hmem, hdelta, hle, -⟩ := hfek.exists_lagrange
  intro c
  have hsum0 : 0 ≤ ∑ j, c j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  rw [add_mul]
  by_cases hℓ : 1 ≤ ε' * L'
  · obtain ⟨p, hpE, hp1, -, hpb⟩ := hpeak (ε' * L') hℓ
    set f : M → ℝ := fun x ↦ ∑ j, p (y j) x * l j x * c j with hf
    have hfE : f ∈ S.E L := by
      refine sum_mul_const_mem (g := fun j x ↦ p (y j) x * l j x) (fun j ↦ ?_) c
      rw [show (fun x ↦ p (y j) x * l j x) = l j * p (y j) from funext fun x ↦ mul_comm _ _]
      have hL'1 : 1 ≤ L' := hℓ.trans (mul_le_of_le_one_left hL'0.le hε'1.le)
      refine S.E_mono ?_ (hadm ε' hε'0 hε'1 L' hL'1 _ (hmem j) _ (hpE (y j)))
      have h2 : L' * (1 + C * ε') ≤ L' * (1 + ε) :=
        mul_le_mul_of_nonneg_left (by linarith) hL'0.le
      refine h2.trans ?_
      have h3 : 0 ≤ ε ^ 2 * L := by positivity
      calc L' * (1 + ε) = L - ε ^ 2 * L := by rw [hL']; ring
        _ ≤ L := by linarith
    refine ⟨f, hfE, fun k ↦ ?_, ?_⟩
    · simp [hf, hdelta, hp1]
    have hL'1 : 1 ≤ L' := hℓ.trans (mul_le_of_le_one_left hL'0.le hε'1.le)
    have hsepℓ : ∀ i j, i ≠ j → s * ε' / (ε' * L') ≤ dist (y i) (y j) := by
      intro i j hij
      rw [mul_comm s, mul_div_mul_left _ _ hε'0.ne']
      exact hsep L' hL'1 _ _ hfek i j hij
    have h3 := hweight (ε' * L') hℓ _ y hsepℓ (fun x j ↦ p (y j) x * l j x)
      (fun j ↦ (S.continuous_of_mem_E (hpE _)).mul (S.continuous_of_mem_E (hmem j)))
      (fun x j ↦ by
        rw [abs_mul]
        refine le_trans ?_ (hpb x (y j)).2
        exact mul_le_of_le_one_right (abs_nonneg _) (hle j x)) c
    have h4 : A * (B / (ε' * L') ^ m) * (finrank ℝ (S.E L) : ℝ) ≤ C₁ := by
      have h5 : A * (B / (ε' * L') ^ m) * (finrank ℝ (S.E L) : ℝ) ≤
          A * (B / (ε' * L') ^ m) * (Ck * L ^ m) :=
        mul_le_mul_of_nonneg_left (hk L hL).2 (by positivity)
      refine h5.trans_eq ?_
      simp only [C₁, hL', mul_pow]
      field_simp
    calc (∫ x, f x ^ 2 ∂μ) * (finrank ℝ (S.E L) : ℝ)
        ≤ (A * (B / (ε' * L') ^ m) * ∑ j, c j ^ 2) * (finrank ℝ (S.E L) : ℝ) :=
          mul_le_mul_of_nonneg_right h3 hkpos.le
      _ = A * (B / (ε' * L') ^ m) * (finrank ℝ (S.E L) : ℝ) * ∑ j, c j ^ 2 := by ring
      _ ≤ C₁ * ∑ j, c j ^ 2 := mul_le_mul_of_nonneg_right h4 hsum0
      _ ≤ C₁ * ∑ j, c j ^ 2 + C₂ * ∑ j, c j ^ 2 :=
          le_add_of_nonneg_right (mul_nonneg hC₂ hsum0)
  · have hLε : L ≤ 1 / (ε' * (1 - ε)) := by
      rw [le_div_iff₀ (mul_pos hε'0 h1ε)]
      have : L * (ε' * (1 - ε)) = ε' * L' := by rw [hL']; ring
      rw [this]
      exact (not_le.1 hℓ).le
    set f : M → ℝ := fun x ↦ ∑ j, l j x * c j with hf
    have hfE' : f ∈ S.E L' := sum_mul_const_mem hmem c
    have hfE : f ∈ S.E L := S.E_mono (hdeg L hL).2 hfE'
    refine ⟨f, hfE, fun k ↦ by simp [hf, hdelta], ?_⟩
    have hkK : (finrank ℝ (S.E L) : ℝ) ≤ K :=
      Nat.cast_le.2 (Submodule.finrank_mono (S.E_mono hLε))
    have hn : (Z.card L' : ℝ) ≤ K := by
      refine le_trans ?_ hkK
      rw [← hcard L hL]
      exact Nat.cast_le.2 (Submodule.finrank_mono (S.E_mono (hdeg L hL).2))
    have hint : ∫ x, f x ^ 2 ∂μ ≤ μ.real Set.univ * (K * ∑ j, c j ^ 2) :=
      (integral_sq_sum_mul_le (fun j ↦ S.continuous_of_mem_E (hmem j)) hle c).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn hsum0) measureReal_nonneg)
    calc (∫ x, f x ^ 2 ∂μ) * (finrank ℝ (S.E L) : ℝ)
        ≤ μ.real Set.univ * (K * ∑ j, c j ^ 2) * K :=
          mul_le_mul hint hkK hkpos.le (by positivity)
      _ = C₂ * ∑ j, c j ^ 2 := by ring
      _ ≤ C₁ * ∑ j, c j ^ 2 + C₂ * ∑ j, c j ^ 2 :=
          le_add_of_nonneg_left (mul_nonneg hC₁.le hsum0)

/-- **Theorem 10.** If the system is admissible and `𝒵(L)` are Fekete points of degree `L` for
`L ≥ 1 - ε`, then `𝒵_{-ε}(L) = 𝒵((1 - ε) L)` is an interpolating family. -/
theorem theorem10 (h : S.IsLocalized m) (hS : IsAdmissible S.E) {Z : TriangularFamily M} {ε : ℝ}
    (hε : 0 < ε)
    (hε1 : ε < 1) (hZ : ∀ L : ℝ, 1 - ε ≤ L → IsFekete (S.E L) (Z.pt L)) :
    IsInterpolating μ S.E ⟨fun L ↦ Z.card ((1 - ε) * L), fun L ↦ Z.pt ((1 - ε) * L)⟩ := by
  have h1ε : 0 < 1 - ε := by linarith
  have hdeg : ∀ L : ℝ, 1 ≤ L → 1 - ε ≤ (1 - ε) * L ∧ (1 - ε) * L ≤ L := fun L hL ↦
    ⟨le_mul_of_one_le_right h1ε.le hL, mul_le_of_le_one_left (by linarith) (by linarith)⟩
  have hcard : ∀ L : ℝ, 1 ≤ L →
      finrank ℝ (S.E ((1 - ε) * L)) = Z.card ((1 - ε) * L) := fun L hL ↦
    (hZ _ (hdeg L hL).1).finrank_eq
  obtain ⟨K, hK, key⟩ := exists_interpolant_of_isFekete h hS hε hε1 hZ
  refine isInterpolating_of_uniform
    (Z := ⟨fun L ↦ Z.card ((1 - ε) * L), fun L ↦ Z.pt ((1 - ε) * L)⟩)
    (fun L hL ↦ ?_) (C := K) hK.le fun L hL c ↦ ?_
  · exact (hcard L hL).symm.trans_le (Submodule.finrank_mono (S.E_mono (hdeg L hL).2))
  obtain ⟨f, hfE, hfy, hI⟩ := key L hL c
  refine ⟨f, hfE, hfy, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ (h.finrank_E_pos hL)]
  exact hI

end SpectralSystem.IsLocalized

end BL
