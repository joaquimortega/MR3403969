/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BoundedPolynomials.Core.Basic
public import FeketeManifolds.Abstract.Fekete

/-!
# Theorem 2.1 for systems of sections

Theorem 2.1 of J. Marzo, J. Ortega-Cerdà, *Uniformly bounded orthonormal polynomials on the
sphere*, for a system `S` of spaces of sections with the estimates of the Bergman kernel of a
positive line bundle (`exists_bounded_orthonormal_sections`).

Let `d ≈ δ k` and `F` a set of Fekete points of level `k - d`; by the dimension estimate
(`exists_finrank_level_ratio`) it has at least `(1 - η) dim H k` points. The normalized kernels of
level `k` at these points have fast decay, so no cut-off is needed. Their Gram matrix is localized,
interpolation at level `k` gives the lower Riesz bound, and the count of separated points
(Proposition 2.13, `exists_sum_decay_le`) the sums needed in `exists_bounded_orthonormal`.

## Implementation notes

Proposition 2.13 is proved by counting the points in dyadic shells with disjoint balls, without
integrals; `δ ≤ 1` is not needed, and the radius `δ / (2 √k)` is at most the diameter as soon as
there are two points. The instance `V.IsOpenPosMeasure` of the section is omitted there.

In `exists_finrank_level_ratio`, `δ = η / (2 (n + 1))`, so that `(1 - δ) ^ n ≥ 1 - η / 2` by
Bernoulli's inequality. In the lower Riesz bound, the Cauchy–Schwarz inequality is replaced by the
pointwise inequality `‖s‖ ‖f‖ ≤ ‖s‖² / (2 C) + C ‖f‖² / 2`. The bound `k ^ n ≲ r`, needed for the
size of the normalized kernels, follows from `r ≥ dim H k / 2` and the lower bound of the Bergman
function.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Module FM
open scoped ComplexConjugate

namespace UBP

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure] {S : SectionSystem X} {n : ℕ}
  {β : X → ℝ}

omit [V.IsOpenPosMeasure] in
/-- Packing: a set separated at level `k`, with at least two points, has at most `A R ^ (2 n)`
points `y` with `1 + √k d(x, y) < R`, since the balls of radius `δ / (2 √k)` around them are
disjoint. -/
private theorem exists_card_le_of_isSeparatedAt (hV : VolumeBounds V (2 * n)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k : ℕ, 1 ≤ k → ∀ Λ : Finset X, IsSeparatedAt δ k Λ → 1 < Λ.card →
      ∀ x : X, ∀ T ⊆ Λ, ∀ R : ℝ, 1 ≤ R → (∀ y ∈ T, 1 + √k * dist x y < R) →
        (T.card : ℝ) ≤ A * R ^ (2 * n) := by
  obtain ⟨C, hC, hup⟩ := hV.ball_le
  obtain ⟨c, hc, hlow⟩ := hV.le_ball
  refine ⟨C * (1 + δ) ^ (2 * n) / (c * (δ / 2) ^ (2 * n)), by positivity,
    fun k hk Λ hΛ hcard x T hT R hR1 hTd ↦ ?_⟩
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
  set r : ℝ := δ / 2 / √k with hr
  have hr0 : 0 < r := by positivity
  have hrdiam : r ≤ diam (Set.univ : Set X) := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hcard
    refine le_trans ?_ (dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ a)
      (Set.mem_univ b))
    refine le_trans ?_ (hΛ a ha b hb hab)
    rw [hr]; gcongr; linarith
  have hdisj : (Λ : Set X).PairwiseDisjoint fun y ↦ ball y r := by
    intro a ha b hb hab
    refine ball_disjoint_ball ?_
    have := hΛ a ha b hb hab
    have e : r + r = δ / √k := by rw [hr]; ring
    linarith
  set R' : ℝ := (1 + δ) * R / √k with hR'
  have hsub : ∀ y ∈ T, ball y r ⊆ ball x R' := by
    intro y hy
    refine ball_subset_ball' ?_
    have h2 : dist y x ≤ R / √k := by
      rw [le_div_iff₀ hsk, dist_comm, mul_comm]
      linarith [hTd y hy]
    have h3 : δ / 2 ≤ δ * R := by nlinarith
    have h4 : r ≤ δ * R / √k := by rw [hr]; gcongr
    have e : R' = R / √k + δ * R / √k := by rw [hR']; ring
    linarith
  have hsum : ∑ y ∈ T, V.real (ball y r) ≤ V.real (ball x R') := by
    rw [← measureReal_biUnion_finset (hdisj.subset (by exact_mod_cast hT))
      fun _ _ ↦ measurableSet_ball]
    exact measureReal_mono (Set.iUnion₂_subset hsub)
  have h5 : (T.card : ℝ) * (c * r ^ (2 * n)) ≤ C * R' ^ (2 * n) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact ((Finset.sum_le_sum fun y _ ↦ hlow y r hr0.le hrdiam).trans hsum).trans
      (hup x R' (by positivity))
  rw [← le_div_iff₀ (by positivity)] at h5
  refine h5.trans_eq ?_
  have := hsk.ne'
  have := hδ.ne'
  rw [hR', hr]
  simp only [div_pow, mul_pow]
  field_simp

/-- Dyadic summation: if `f ≥ 1` on `Λ` and at most `A R ^ m` points of `Λ` have `f < R`, then
`∑ f ^ (-N) ≤ 2 ^ (m + 1) A` for `N > m`. -/
private theorem sum_one_div_pow_le_of_card_le {α : Type*} {Λ : Finset α} {f : α → ℝ} {A : ℝ}
    {m N : ℕ} (hA : 0 ≤ A) (hN : m < N) (hf : ∀ y, 1 ≤ f y)
    (hcount : ∀ T ⊆ Λ, ∀ R : ℝ, 1 ≤ R → (∀ y ∈ T, f y < R) → (T.card : ℝ) ≤ A * R ^ m) :
    ∑ y ∈ Λ, 1 / f y ^ N ≤ A * 2 ^ m * 2 := by
  set g : α → ℕ := fun y ↦ Nat.log 2 ⌊f y⌋₊
  have hfib : ∀ i ∈ Λ.image g, ∑ y ∈ Λ with g y = i, 1 / f y ^ N ≤ A * 2 ^ m * (1 / 2) ^ i := by
    intro i _
    have hbounds : ∀ y, g y = i → (2 : ℝ) ^ i ≤ f y ∧ f y < 2 ^ (i + 1) := by
      intro y hy
      have hfl : ⌊f y⌋₊ ≠ 0 := (Nat.floor_pos.2 (hf y)).ne'
      constructor
      · have : 2 ^ i ≤ ⌊f y⌋₊ := hy ▸ Nat.pow_log_le_self 2 hfl
        calc (2 : ℝ) ^ i ≤ (⌊f y⌋₊ : ℝ) := by exact_mod_cast this
          _ ≤ _ := Nat.floor_le (zero_le_one.trans (hf y))
      · have : ⌊f y⌋₊ + 1 ≤ 2 ^ (i + 1) := hy ▸ Nat.lt_pow_succ_log_self one_lt_two _
        calc f y < (⌊f y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
          _ ≤ _ := by exact_mod_cast this
    have hle : ∑ y ∈ Λ with g y = i, 1 / f y ^ N ≤
        ((Λ.filter fun y ↦ g y = i).card : ℝ) * (1 / (2 ^ i) ^ N) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun y hy ↦ ?_
      gcongr
      exact (hbounds y (Finset.mem_filter.1 hy).2).1
    refine hle.trans ?_
    refine (mul_le_mul_of_nonneg_right (hcount _ (Finset.filter_subset _ _) _
      (one_le_pow₀ one_le_two) fun y hy ↦ (hbounds y (Finset.mem_filter.1 hy).2).2)
      (by positivity)).trans ?_
    have h2 : ((2 : ℝ) ^ (i + 1)) ^ m * (1 / (2 ^ i) ^ N) ≤ 2 ^ m * (1 / 2) ^ i := by
      rw [mul_one_div, div_le_iff₀ (by positivity), one_div, inv_pow, ← pow_mul, ← pow_mul]
      have e : (2 : ℝ) ^ m * (2 ^ i)⁻¹ * 2 ^ (i * N) = 2 ^ (m + i * N - i) := by
        rw [pow_sub₀ _ two_ne_zero (le_add_left (Nat.le_mul_of_pos_right i (by omega))), pow_add]
        ring
      rw [e]
      refine pow_le_pow_right₀ one_le_two (Nat.le_sub_of_add_le ?_)
      have := Nat.mul_le_mul_left i (Nat.succ_le_of_lt hN)
      rw [Nat.mul_succ] at this
      linarith
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 hA
  rw [← Finset.sum_fiberwise_of_maps_to (t := Λ.image g) (g := g)
    fun y hy ↦ Finset.mem_image_of_mem g hy]
  refine (Finset.sum_le_sum hfib).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (summable_geometric_two.sum_le_tsum _ fun i _ ↦ by positivity).trans_eq
    tsum_geometric_two

omit [V.IsOpenPosMeasure] in
/-- Proposition 2.13 for sets separated at level `k`. -/
theorem exists_sum_decay_le (hV : VolumeBounds V (2 * n)) {N : ℕ} (hN : 2 * n < N) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ B : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ Λ : Finset X, IsSeparatedAt δ k Λ → ∀ x : X,
      ∑ y ∈ Λ, 1 / (1 + √k * dist x y) ^ N ≤ B := by
  obtain ⟨A, hA, hcount⟩ := exists_card_le_of_isSeparatedAt hV hδ
  refine ⟨1 + A * 2 ^ (2 * n) * 2, fun k hk Λ hΛ x ↦ ?_⟩
  have h1 : ∀ y, (1 : ℝ) ≤ 1 + √k * dist x y := fun y ↦
    le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
  rcases le_or_gt Λ.card 1 with hcard | hcard
  · have h2 : ∑ y ∈ Λ, 1 / (1 + √k * dist x y) ^ N ≤ ∑ _y ∈ Λ, (1 : ℝ) :=
      Finset.sum_le_sum fun y _ ↦ div_le_self zero_le_one (one_le_pow₀ (h1 y))
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h2
    have h3 : (Λ.card : ℝ) ≤ 1 := by exact_mod_cast hcard
    exact (h2.trans h3).trans (le_add_of_nonneg_right (by positivity))
  exact (sum_one_div_pow_le_of_card_le hA hN h1 (hcount k hk Λ hΛ hcard x)).trans
    (le_add_of_nonneg_left zero_le_one)

/-- The norm of the Bergman kernel on the diagonal is integrable. -/
private theorem integrable_norm_kernel_diag {H : Submodule ℂ (X → ℂ)} (hH : IsSectionSpace H) :
    Integrable (fun x ↦ ‖kernel V H x x‖) V :=
  ((continuous_norm_kernel hH).comp (continuous_id.prodMk continuous_id)
    ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The asymptotics of the dimension, obtained by integrating those of the Bergman function:
`dim H k = (∫ β + O(k^{-1/2})) k ^ n`. -/
private theorem exists_abs_finrank_sub_le (hP : S.IsPositive V n β) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ k₁ : ℕ, 1 ≤ k₁ ∧ ∀ k ≥ k₁,
      |(finrank ℂ (S.H k) : ℝ) - (∫ x, β x ∂V) * k ^ n| ≤ D / √k * k ^ n := by
  obtain ⟨C, hC, k₁, hk₁, has⟩ := hP.asymptotics
  have hβint : Integrable β V :=
    hP.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨C * V.real Set.univ, mul_nonneg hC.le measureReal_nonneg, k₁, hk₁, fun k hk ↦ ?_⟩
  have hH := S.isSectionSpace k
  rw [← integral_norm_kernel_self (V := V) hH, ← integral_mul_const,
    ← integral_sub (integrable_norm_kernel_diag hH) (hβint.mul_const _), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := C * k ^ n / √k)
    (.of_forall fun x ↦ has k hk x)).trans_eq ?_
  ring

/-- The dimension of `H (k - d)` is at least `(1 - η) dim H k` if `d ≤ δ k` and `k` is large. -/
theorem exists_finrank_level_ratio [Nonempty X] (hP : S.IsPositive V n β) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ d : ℕ, (d : ℝ) ≤ δ * k →
      (1 - η) * finrank ℂ (S.H k) ≤ finrank ℂ (S.H (k - d)) := by
  rcases le_or_gt 1 η with hη1 | hη1
  · refine ⟨1 / 2, by norm_num, by norm_num, 0, fun k _ d _ ↦ ?_⟩
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)).trans
      (Nat.cast_nonneg _)
  obtain ⟨D, hD0, k₁, hk₁, hdim⟩ := exists_abs_finrank_sub_le hP
  have hβint : Integrable β V :=
    hP.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set I := ∫ x, β x ∂V
  have hI0 : 0 < I := by
    refine (integral_pos_iff_support_of_nonneg (fun x ↦ (hP.pos x).le) hβint).2 ?_
    have : Function.support β = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ (hP.pos x).ne'
    rw [this]
    exact isOpen_univ.measure_pos V Set.univ_nonempty
  set δ : ℝ := η / (2 * (n + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ2 : δ < 1 / 2 := by
    rw [hδ, div_lt_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hδn : (n : ℝ) * δ ≤ η / 2 := by
    rw [hδ, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  refine ⟨δ, hδ0, by linarith, max (2 * k₁) (⌈(6 * D / (η * I)) ^ 2⌉₊), fun k hk d hd ↦ ?_⟩
  have hk2 : 2 * k₁ ≤ k := (le_max_left _ _).trans hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hdk : (d : ℝ) ≤ k / 2 := by
    have := mul_le_mul_of_nonneg_right hδ2.le hk0.le
    linarith
  have hdk' : d ≤ k := by
    have : (d : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have h2d : 2 * d ≤ k := by
    have : (2 : ℝ) * d ≤ k := by linarith
    exact_mod_cast this
  have hcast : ((k - d : ℕ) : ℝ) = k - d := by rw [Nat.cast_sub hdk']
  set e := D / √k with he
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have he0 : 0 ≤ e := by positivity
  have heI : 6 * e ≤ η * I := by
    have h : 6 * D / (η * I) ≤ √k := by
      refine Real.le_sqrt_of_sq_le ?_
      exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hk)
    rw [div_le_iff₀ (by positivity)] at h
    rw [he, mul_div_assoc', div_le_iff₀ hsk]
    linarith
  have he' : D / √((k - d : ℕ) : ℝ) ≤ 2 * e := by
    have h : √(k : ℝ) / 2 ≤ √((k - d : ℕ) : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_pow, Real.sq_sqrt hk0.le, hcast]
      linarith
    refine (div_le_div_of_nonneg_left hD0 (by positivity) h).trans_eq ?_
    rw [he]; ring
  have hpow : (1 - η / 2) * (k : ℝ) ^ n ≤ ((k - d : ℕ) : ℝ) ^ n := by
    have h1 : 1 - η / 2 ≤ (1 - δ) ^ n := by
      have := one_add_mul_le_pow (a := -δ) (by linarith) n
      rw [← sub_eq_add_neg] at this
      linarith
    have h2 : (1 - δ) * k ≤ ((k - d : ℕ) : ℝ) := by rw [hcast]; linarith
    calc (1 - η / 2) * (k : ℝ) ^ n ≤ (1 - δ) ^ n * k ^ n :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ((1 - δ) * k) ^ n := (mul_pow _ _ _).symm
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (by linarith) hk0.le) h2 n
  have hup := (abs_le.1 (hdim k (by omega))).2
  have hlo := (abs_le.1 (hdim (k - d) (by omega))).1
  have hηI : η * I ≤ I := mul_le_of_le_one_left hI0.le hη1.le
  have key : (1 - η) * (I + e) ≤ (1 - η / 2) * (I - 2 * e) := by
    nlinarith [mul_nonneg hη.le he0]
  have hIe : 0 ≤ I - 2 * e := by linarith
  calc (1 - η) * finrank ℂ (S.H k) ≤ (1 - η) * ((I + e) * k ^ n) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = (1 - η) * (I + e) * k ^ n := by ring
    _ ≤ (1 - η / 2) * (I - 2 * e) * k ^ n := mul_le_mul_of_nonneg_right key (by positivity)
    _ = (I - 2 * e) * ((1 - η / 2) * k ^ n) := by ring
    _ ≤ (I - 2 * e) * ((k - d : ℕ) : ℝ) ^ n := mul_le_mul_of_nonneg_left hpow hIe
    _ ≤ (I - D / √((k - d : ℕ) : ℝ)) * ((k - d : ℕ) : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ finrank ℂ (S.H (k - d)) := by
        rw [sub_mul]
        linarith

/-- Each space of sections has an orthonormal basis of bounded functions. -/
theorem exists_bounded_basis (S : SectionSystem X) (V : Measure X) [IsFiniteMeasure V]
    [V.IsOpenPosMeasure] (k : ℕ) :
    ∃ (C : ℝ) (s : Fin (finrank ℂ (S.H k)) → X → ℂ), (∀ i, s i ∈ S.H k) ∧ IsOrthonormal V s ∧
      ∀ i x, ‖s i x‖ ≤ C := by
  have hH := S.isSectionSpace k
  obtain ⟨b, hb⟩ := exists_isONB (V := V) hH
  have h : ∀ i, ∃ C : ℝ, ∀ x, ‖(b i : X → ℂ) x‖ ≤ C := fun i ↦ by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (hH.continuous_norm (b i).property).continuousOn
    exact ⟨C, fun x ↦ by simpa using hC x (Set.mem_univ x)⟩
  choose C hC using h
  refine ⟨∑ i, |C i|, fun i ↦ (b i : X → ℂ), fun i ↦ (b i).property, fun i j ↦ ?_, fun i x ↦ ?_⟩
  · have := hb i j
    rw [ip] at this
    rw [this]
    congr
  · exact ((hC i x).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i ↦ |C i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))

/-- A decaying exponential is bounded by any negative power of `1 + t`. -/
private theorem exists_exp_neg_le_div {c : ℝ} (hc : 0 < c) (m : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, 0 ≤ t → Real.exp (-c * t) ≤ M / (1 + t) ^ m := by
  refine ⟨m.factorial * Real.exp c / c ^ m, by positivity, fun t ht ↦ ?_⟩
  have h := Real.pow_div_factorial_le_exp (c * (1 + t)) (by positivity) m
  rw [div_le_iff₀ (by positivity), mul_pow, mul_add, mul_one, Real.exp_add] at h
  rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity), neg_mul, Real.exp_neg,
    mul_assoc, inv_mul_le_iff₀ (Real.exp_pos _), mul_comm]
  exact h.trans_eq (by ring)

/-- A lower bound of the Bergman function gives one for half the dimension. -/
private theorem mul_le_finrank_of_le_norm_kernel {H : Submodule ℂ (X → ℂ)}
    (hH : IsSectionSpace H) {c K : ℝ}
    (h : ∀ x, c * K ≤ ‖kernel V H x x‖) :
    c * V.real Set.univ / 2 * K ≤ 1 / 2 * finrank ℂ H := by
  have h1 := integral_mono (μ := V) (integrable_const (c * K)) (integrable_norm_kernel_diag hH) h
  rw [integral_const, smul_eq_mul, integral_norm_kernel_self hH] at h1
  linarith

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- Points separated at a level are separated at every higher level. -/
private theorem isSeparatedAt_of_level_le {δ : ℝ} (hδ : 0 ≤ δ) {l k : ℕ} (hlk : l ≤ k) (hl : 0 < l)
    {Λ : Finset X} (h : IsSeparatedAt δ l Λ) : IsSeparatedAt δ k Λ := fun a ha c hc hne ↦ by
  refine le_trans ?_ (h a ha c hc hne)
  have : (0 : ℝ) < √(l : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hl)
  gcongr

/-- The Gram matrix of the kernels `Π(·, z j) / ν j`, by the reproducing formula. -/
private theorem gramMatrix_normalized_kernel {H : Submodule ℂ (X → ℂ)} (hH : IsSectionSpace H)
    {r : ℕ} (z : Fin r → X) (ν : Fin r → ℝ) (i j : Fin r) :
    gramMatrix V (fun j x ↦ (ν j : ℂ)⁻¹ * kernel V H x (z j)) i j =
      (ν i : ℂ)⁻¹ * (ν j : ℂ)⁻¹ * kernel V H (z j) (z i) := by
  have h := reproducing (V := V) hH (kernel_mem (V := V) (H := H) (z i)) (z j)
  rw [gramMatrix, Matrix.of_apply, ← h, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [map_mul, map_inv₀, Complex.conj_ofReal, conj_kernel]
  ring

/-- The lower Riesz inequality for the kernels `Π(·, z j) / ν j`, from interpolation at the
points `z j` with control of the norm: pair the interpolating section with the combination. -/
private theorem inv_mul_sum_le_integral_of_interpolation {H : Submodule ℂ (X → ℂ)}
    (hH : IsSectionSpace H) {r : ℕ} (z : Fin r → X) {ν : Fin r → ℝ} (hν : ∀ j, 0 < ν j)
    {C : ℝ} (hC : 0 < C)
    (hint : ∀ a : Fin r → ℂ, ∃ s ∈ H, (∀ j, s (z j) = a j * ν j) ∧
      ∫ x, ‖s x‖ ^ 2 ∂V ≤ C * ∑ j, ‖a j‖ ^ 2) (a : Fin r → ℂ) :
    C⁻¹ * ∑ j, ‖a j‖ ^ 2 ≤
      ∫ x, ‖∑ j, a j * ((ν j : ℂ)⁻¹ * kernel V H x (z j))‖ ^ 2 ∂V := by
  obtain ⟨s, hs, hsz, hsint⟩ := hint a
  set Q := ∑ j, ‖a j‖ ^ 2 with hQ
  set f : X → ℂ := fun x ↦ ∑ j, a j * ((ν j : ℂ)⁻¹ * kernel V H x (z j)) with hf
  have hfmem : f ∈ H := by
    have : f = ∑ j, (a j * (ν j : ℂ)⁻¹) • fun x ↦ kernel V H x (z j) := by
      ext x
      simp only [hf, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [this]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (kernel_mem (z j))
  have hpair : ∫ x, s x * conj (f x) ∂V = (Q : ℂ) := by
    have h : ∀ x, s x * conj (f x) =
        ∑ j, conj (a j) * (ν j : ℂ)⁻¹ * (s x * kernel V H (z j) x) := by
      intro x
      simp only [hf, map_sum, map_mul, map_inv₀, Complex.conj_ofReal, conj_kernel, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hi : ∀ j, Integrable (fun x ↦ s x * kernel V H (z j) x) V := fun j ↦ by
      have := hH.integrable_mul_conj V hs (kernel_mem (V := V) (H := H) (z j))
      simpa only [conj_kernel] using this
    simp only [h]
    rw [integral_finsetSum _ fun j _ ↦ (hi j).const_mul _, hQ, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, reproducing hH hs (z j), hsz, Complex.ofReal_pow,
      ← Complex.conj_mul']
    have : (ν j : ℂ) ≠ 0 := by exact_mod_cast (hν j).ne'
    field_simp
  have hsi := hH.integrable_norm_sq V hs
  have hfi := hH.integrable_norm_sq V hfmem
  have hCS : Q ≤ (∫ x, ‖s x‖ ^ 2 ∂V) / (2 * C) + C / 2 * ∫ x, ‖f x‖ ^ 2 ∂V := by
    have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [← Complex.norm_of_nonneg hQ0, ← hpair, ← integral_div, ← integral_const_mul,
      ← integral_add (hsi.div_const _) (hfi.const_mul _)]
    refine norm_integral_le_of_norm_le ((hsi.div_const _).add (hfi.const_mul _))
      (.of_forall fun x ↦ ?_)
    rw [norm_mul, RCLike.norm_conj]
    have h := div_nonneg (sq_nonneg (‖s x‖ - C * ‖f x‖)) (mul_pos two_pos hC).le
    have e : (‖s x‖ - C * ‖f x‖) ^ 2 / (2 * C) =
        ‖s x‖ ^ 2 / (2 * C) + C / 2 * ‖f x‖ ^ 2 - ‖s x‖ * ‖f x‖ := by
      field_simp
      ring
    linarith
  have h3 : (∫ x, ‖s x‖ ^ 2 ∂V) / (2 * C) ≤ Q / 2 := by
    rw [div_le_iff₀ (by positivity)]
    exact hsint.trans_eq (by ring)
  rw [inv_mul_le_iff₀ hC]
  change Q ≤ C * ∫ x, ‖f x‖ ^ 2 ∂V
  linarith

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- Interpolation at the points of `F` with control of the norm, for the data `a_j ν_j`. -/
private theorem exists_interpolating_of_isInterpolationFor {H : Submodule ℂ (X → ℂ)} {F : Finset X}
    {K E M : ℝ} (hK : 0 < K) (hE : 0 ≤ E) (hint : IsInterpolationFor V H K F E)
    {ν : Fin F.card → ℝ} (hν : ∀ j, 0 ≤ ν j) (hνM : ∀ j, ν j ^ 2 ≤ M * K)
    (a : Fin F.card → ℂ) :
    ∃ s ∈ H, (∀ j, s (F.equivFin.symm j) = a j * ν j) ∧
      ∫ x, ‖s x‖ ^ 2 ∂V ≤ E * M * ∑ j, ‖a j‖ ^ 2 := by
  classical
  let w : X → ℂ := fun x ↦
    if h : x ∈ F then a (F.equivFin ⟨x, h⟩) * ν (F.equivFin ⟨x, h⟩) else 0
  have hw : ∀ j, w (F.equivFin.symm j) = a j * ν j := fun j ↦ by
    have h : (F.equivFin.symm j : X) ∈ F := (F.equivFin.symm j).property
    have e : F.equivFin ⟨F.equivFin.symm j, h⟩ = j := F.equivFin.apply_symm_apply j
    simp only [w, dite_eq_left h, e]
  obtain ⟨s, hs, hsw, hsle⟩ := hint w
  refine ⟨s, hs, fun j ↦ (hsw _ (F.equivFin.symm j).property).trans (hw j), ?_⟩
  have h1 : ∑ x ∈ F, ‖w x‖ ^ 2 ≤ M * K * ∑ j, ‖a j‖ ^ 2 := by
    rw [← Finset.sum_coe_sort F fun x ↦ ‖w x‖ ^ 2,
      ← F.equivFin.symm.sum_comp fun y : F ↦ ‖w y‖ ^ 2, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hw, norm_mul, Complex.norm_of_nonneg (hν j), mul_pow, mul_comm (M * K)]
    exact mul_le_mul_of_nonneg_left (hνM j) (sq_nonneg _)
  refine (hsle.trans (mul_le_mul_of_nonneg_left h1 (div_nonneg hE hK.le))).trans_eq ?_
  field_simp

/-- The lower Riesz inequality for the normalized kernels at the points of a set of
interpolation. -/
private theorem inv_mul_sum_le_integral_of_isInterpolationFor {H : Submodule ℂ (X → ℂ)}
    (hH : IsSectionSpace H) {F : Finset X} {K E E' M : ℝ} (hK : 0 < K) (hE' : 0 ≤ E')
    (hEE : E' ≤ E) (hE : 0 < E) (hM : 0 < M) (hint : IsInterpolationFor V H K F E')
    {ν : Fin F.card → ℝ} (hν : ∀ j, 0 < ν j) (hνM : ∀ j, ν j ^ 2 ≤ M * K)
    (a : Fin F.card → ℂ) :
    (E * M)⁻¹ * ∑ j, ‖a j‖ ^ 2 ≤
      ∫ x, ‖∑ j, a j * ((ν j : ℂ)⁻¹ * kernel V H x (F.equivFin.symm j))‖ ^ 2 ∂V := by
  refine inv_mul_sum_le_integral_of_interpolation hH (fun j ↦ (F.equivFin.symm j : X)) hν
    (mul_pos hE hM) (fun a ↦ ?_) a
  obtain ⟨s, hs, hsz, hsle⟩ :=
    exists_interpolating_of_isInterpolationFor hK hE' hint (fun j ↦ (hν j).le) hνM a
  exact ⟨s, hs, hsz, hsle.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hEE hM.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))⟩

/-- The decay of the Gram matrix of the normalized kernels, from the lower bound of the kernel on
the diagonal and its decay off the diagonal. -/
private theorem norm_gramMatrix_normalized_kernel_le {H : Submodule ℂ (X → ℂ)}
    (hH : IsSectionSpace H) {r : ℕ} (z : Fin r → X) {cA CD M κ q : ℝ} {m : ℕ} (hcA : 0 < cA)
    (hκ : 0 < κ) (hdiag : ∀ x, cA * κ ≤ ‖kernel V H x x‖) (hq : 0 ≤ q)
    (hoff : ∀ x y, ‖kernel V H x y‖ ≤ CD * κ * (M / (1 + q * dist x y) ^ m)) (i j : Fin r) :
    ‖gramMatrix V (fun j x ↦ (√‖kernel V H (z j) (z j)‖ : ℂ)⁻¹ * kernel V H x (z j)) i j‖ ≤
      CD * M / cA / (1 + q * dist (z i) (z j)) ^ m := by
  set ν : Fin r → ℝ := fun j ↦ √‖kernel V H (z j) (z j)‖
  have hνlo : ∀ j, √(cA * κ) ≤ ν j := fun j ↦ Real.sqrt_le_sqrt (hdiag (z j))
  have h0 : 0 < cA * κ := mul_pos hcA hκ
  have hνν : cA * κ ≤ ν i * ν j := by
    rw [← Real.mul_self_sqrt h0.le]
    exact mul_le_mul (hνlo i) (hνlo j) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h1 := hoff (z j) (z i)
  rw [dist_comm] at h1
  rw [gramMatrix_normalized_kernel hH z ν, norm_mul, norm_mul, norm_inv, norm_inv,
    Complex.norm_of_nonneg (show 0 ≤ ν i from Real.sqrt_nonneg _),
    Complex.norm_of_nonneg (show 0 ≤ ν j from Real.sqrt_nonneg _), ← mul_inv]
  refine (mul_le_mul (inv_anti₀ h0 hνν) h1 (norm_nonneg _) (inv_nonneg.2 h0.le)).trans_eq ?_
  field_simp

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- The size of the normalized kernels if `c κ ≤ r`, where `κ` is the size of the kernel on the
diagonal. -/
private theorem norm_normalized_kernel_le {H : Submodule ℂ (X → ℂ)} {cA CD M κ c r t : ℝ}
    {m : ℕ} (hcA : 0 < cA) (hκ : 0 < κ) (hc : 0 < c) (hr : c * κ ≤ r) {x y : X}
    (hdiag : cA * κ ≤ ‖kernel V H y y‖)
    (hoff : ‖kernel V H x y‖ ≤ CD * κ * (M / (1 + t) ^ m)) (ht : 0 ≤ t) :
    ‖(√‖kernel V H y y‖ : ℂ)⁻¹ * kernel V H x y‖ ≤ CD * M / (√cA * √c) * √r / (1 + t) ^ m := by
  have hsκ : 0 < √κ := Real.sqrt_pos.2 hκ
  have hsA : 0 < √cA := Real.sqrt_pos.2 hcA
  have hsc : 0 < √c := Real.sqrt_pos.2 hc
  have hν : √cA * √κ ≤ √‖kernel V H y y‖ := by
    rw [← Real.sqrt_mul hcA.le]
    exact Real.sqrt_le_sqrt hdiag
  have hsr : √c * √κ ≤ √r := by
    rw [← Real.sqrt_mul hc.le]
    exact Real.sqrt_le_sqrt hr
  have hCM : 0 ≤ CD * M / (1 + t) ^ m := by
    have h := (norm_nonneg _).trans hoff
    rw [mul_right_comm] at h
    rw [mul_div_assoc]
    exact nonneg_of_mul_nonneg_left h hκ
  rw [norm_mul, norm_inv, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul (inv_anti₀ (mul_pos hsA hsκ) hν) hoff (norm_nonneg _)
    (inv_nonneg.2 (mul_pos hsA hsκ).le)).trans ?_
  have e : (√cA * √κ)⁻¹ * (CD * κ * (M / (1 + t) ^ m)) =
      CD * M / (1 + t) ^ m * √κ / √cA := by
    field_simp
    rw [Real.sq_sqrt hκ.le]
    ring
  rw [e]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((le_div_iff₀' hsc).2 hsr) hCM) hsA.le).trans_eq ?_
  field_simp

/-- The orthonormal system at level `k` built on Fekete points of level `k - d`, `d ≳ δ k`, if
there are at least `dim H k / 2` of them. The bound does not depend on `k`. -/
private theorem exists_bounded_orthonormal_of_isFeketeSet [Nonempty X]
    (hV : VolumeBounds V (2 * n)) (hS : S.IsRegular V n) (hP : S.IsPositive V n β) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ K : ℝ, ∃ k₁ d₀ : ℕ, ∀ k ≥ k₁, ∀ d ≥ d₀, d < k → δ * k / 2 ≤ d →
      ∀ F, IsFeketeSet (S.H (k - d)) F → (1 / 2 : ℝ) * finrank ℂ (S.H k) ≤ F.card →
        ∃ s : Fin F.card → X → ℂ, (∀ i, s i ∈ S.H k) ∧ IsOrthonormal V s ∧
          ∀ i x, ‖s i x‖ ≤ K := by
  obtain ⟨CI, hCI, d₀, hint⟩ := isInterpolationFor_fekete hS hP
  obtain ⟨cA, CA, hcA, hCA, k₁, -, hdiag⟩ := hP.diag
  obtain ⟨cD, CD, hcD, hCD, k₂, -, hdec⟩ := hP.decay
  obtain ⟨δ₀, hδ₀, -, hsep⟩ := hS.exists_isSeparatedAt
  obtain ⟨B, hB⟩ := exists_sum_decay_le hV (N := 2 * n + 1) (Nat.lt_succ_self _) hδ₀
  obtain ⟨MN, _, hexpN⟩ := exists_exp_neg_le_div hcD (2 * n + 1)
  obtain ⟨Mα, _, hexpα⟩ := exists_exp_neg_le_div hcD (2 * n + 2)
  set v := V.real Set.univ
  have hv0 : 0 < v :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos V Set.univ_nonempty).ne' (measure_ne_top _ _)
  have hc : 0 < cA * v / 2 := by positivity
  set A : ℝ := max (CD * Mα / cA) (CD * MN / (√cA * √(cA * v / 2)))
  set C' : ℝ := CI * (2 / δ) ^ (2 * n) * CA
  have hC'0 : 0 < C' := by positivity
  obtain ⟨K, hK⟩ := exists_bounded_orthonormal (𝕜 := ℂ) (N := ((2 * n + 1 : ℕ) : ℝ))
    (α := ((2 * n + 2 : ℕ) : ℝ)) (by positivity) (by exact_mod_cast Nat.lt_succ_self _) A B 1
    (c := C'⁻¹) (inv_pos.2 hC'0)
  refine ⟨K, max k₁ k₂, d₀, fun k hk d hd₀ hdk hδd F hF hcard ↦ ?_⟩
  have hkk₁ : k₁ ≤ k := (le_max_left _ _).trans hk
  have hkk₂ : k₂ ≤ k := (le_max_right _ _).trans hk
  have hk1 : 1 ≤ k := by omega
  have hd0 : (0 : ℝ) < d :=
    (div_pos (mul_pos hδ (Nat.cast_pos.2 hk1)) two_pos).trans_le hδd
  have hkn : (0 : ℝ) < (k : ℝ) ^ n := by positivity
  have hH := S.isSectionSpace k
  set z : Fin F.card → X := fun j ↦ (F.equivFin.symm j : X)
  set Ker := kernel V (S.H k)
  set ν : Fin F.card → ℝ := fun j ↦ √‖Ker (z j) (z j)‖
  have hν0 : ∀ j, 0 < ν j := fun j ↦
    Real.sqrt_pos.2 ((mul_pos hcA hkn).trans_le (hdiag k hkk₁ (z j)).1)
  set b : Fin F.card → X → ℂ := fun j x ↦ (ν j : ℂ)⁻¹ * Ker x (z j)
  have hbmem : ∀ j, b j ∈ S.H k := fun j ↦
    (S.H k).smul_mem (ν j : ℂ)⁻¹ (kernel_mem (V := V) (H := S.H k) (z j))
  have hbint : ∀ i j, Integrable (fun x ↦ b i x * conj (b j x)) V := fun i j ↦
    hH.integrable_mul_conj V (hbmem i) (hbmem j)
  have hlow : ∀ a : Fin F.card → ℂ,
      C'⁻¹ * ∑ j, ‖a j‖ ^ 2 ≤ ∫ x, ‖∑ j, a j * b j x‖ ^ 2 ∂V := by
    have hE : CI * (k / d : ℝ) ^ (2 * n) ≤ CI * (2 / δ) ^ (2 * n) := by
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hCI.le
      rw [div_le_div_iff₀ hd0 hδ]
      linarith
    exact inv_mul_sum_le_integral_of_isInterpolationFor hH hkn (by positivity) hE (by positivity)
      hCA (hint d hd₀ k hdk F hF) hν0
      (fun j ↦ (Real.sq_sqrt (norm_nonneg _)).trans_le (hdiag k hkk₁ (z j)).2)
  have hsk : (0 : ℝ) ≤ √k := Real.sqrt_nonneg _
  have hker : ∀ (m : ℕ) (M : ℝ), (∀ t : ℝ, 0 ≤ t → Real.exp (-cD * t) ≤ M / (1 + t) ^ m) →
      ∀ x y, ‖Ker x y‖ ≤ CD * (k : ℝ) ^ n * (M / (1 + √k * dist x y) ^ m) := by
    intro m M hM x y
    refine (hdec k hkk₂ x y).trans (mul_le_mul_of_nonneg_left ?_ ?_)
    · rw [mul_assoc]
      exact hM _ (mul_nonneg hsk dist_nonneg)
    · exact mul_nonneg hCD.le hkn.le
  have hgramle : ∀ i j, ‖gramMatrix V b i j‖ ≤
      A / (1 + √k * dist (z i) (z j)) ^ ((2 * n + 2 : ℕ) : ℝ) := by
    intro i j
    rw [Real.rpow_natCast]
    exact (norm_gramMatrix_normalized_kernel_le hH z hcA hkn (fun x ↦ (hdiag k hkk₁ x).1) hsk
      (hker _ _ hexpα) i j).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  have hsepk : IsSeparatedAt δ₀ k F :=
    isSeparatedAt_of_level_le hδ₀.le (Nat.sub_le k d) (by omega) (hsep (k - d) (by omega) F hF)
  have hsum : ∀ x, ∑ j, 1 / (1 + √k * dist x (z j)) ^ ((2 * n + 1 : ℕ) : ℝ) ≤ B := fun x ↦ by
    simp only [Real.rpow_natCast]
    refine le_of_eq_of_le ?_ (hB k hk1 F hsepk x)
    rw [← Finset.sum_coe_sort F]
    exact F.equivFin.symm.sum_comp fun y : F ↦ 1 / (1 + √k * dist x y) ^ (2 * n + 1)
  have hsize : ∀ j x, ‖b j x‖ ≤
      A * √F.card / (1 + √k * dist x (z j)) ^ ((2 * n + 1 : ℕ) : ℝ) := by
    intro j x
    have hcard' : cA * v / 2 * (k : ℝ) ^ n ≤ F.card :=
      (mul_le_finrank_of_le_norm_kernel hH fun y ↦ (hdiag k hkk₁ y).1).trans hcard
    rw [Real.rpow_natCast]
    refine (norm_normalized_kernel_le hcA hkn hc hcard' (hdiag k hkk₁ (z j)).1
      (hker _ _ hexpN x (z j)) (mul_nonneg hsk dist_nonneg)).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)) (by positivity)
  obtain ⟨s, hs, ho, hbd⟩ := hK X V (√k) hsk F.card z b (fourierMatrix F.card)
    (fourierMatrix_mul_conjTranspose _) (fun i j ↦ (norm_fourierMatrix _ i j).le) hbint hlow
    hgramle hsum hsize
  refine ⟨s, fun i ↦ Submodule.span_le.2 ?_ (hs i), ho, hbd⟩
  rintro - ⟨j, rfl⟩
  exact hbmem j

/-- **Theorem 2.1** for a system of sections. -/
theorem exists_bounded_orthonormal_sections [Nonempty X] (hV : VolumeBounds V (2 * n))
    (hS : S.IsRegular V n) (hP : S.IsPositive V n β) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, ∀ k : ℕ, ∃ (r : ℕ) (s : Fin r → X → ℂ), (∀ i, s i ∈ S.H k) ∧ IsOrthonormal V s ∧
      (1 - η) * finrank ℂ (S.H k) ≤ r ∧ ∀ i x, ‖s i x‖ ≤ C := by
  wlog hη2 : η ≤ 1 / 2 generalizing η with H
  · obtain ⟨C, hC⟩ := H (η := 1 / 2) (by norm_num) le_rfl
    refine ⟨C, fun k ↦ ?_⟩
    obtain ⟨r, s, h1, h2, h3, h4⟩ := hC k
    refine ⟨r, s, h1, h2, le_trans ?_ h3, h4⟩
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  obtain ⟨δ, hδ, hδ1, k₀, hratio⟩ := exists_finrank_level_ratio (S := S) (V := V) hP hη
  obtain ⟨K, k₁, d₀, hK⟩ := exists_bounded_orthonormal_of_isFeketeSet hV hS hP hδ
  set K₀ : ℕ := max (max k₀ k₁) (⌈(d₀ + 2 : ℝ) / δ⌉₊)
  choose Cs s₀ hs₀ ho₀ hb₀ using fun k ↦ exists_bounded_basis S V k
  refine ⟨max K (∑ k ∈ Finset.range K₀, |Cs k|), fun k ↦ ?_⟩
  rcases lt_or_ge k K₀ with hk | hk
  · refine ⟨_, s₀ k, hs₀ k, ho₀ k, mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith),
      fun i x ↦ (hb₀ k i x).trans ?_⟩
    refine le_trans (le_abs_self _) (le_trans ?_ (le_max_right _ _))
    exact Finset.single_le_sum (f := fun k ↦ |Cs k|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.2 hk)
  have hkk₀ : k₀ ≤ k := ((le_max_left _ _).trans (le_max_left _ _)).trans hk
  have hkk₁ : k₁ ≤ k := ((le_max_right _ _).trans (le_max_left _ _)).trans hk
  have hδk : (d₀ : ℝ) + 2 ≤ δ * k := by
    have h : (d₀ + 2 : ℝ) / δ ≤ k :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hk)
    rw [div_le_iff₀ hδ] at h
    linarith
  set d := ⌊δ * k⌋₊
  have hdle : (d : ℝ) ≤ δ * k := Nat.floor_le (by positivity)
  have hdlt : δ * k < d + 1 := Nat.lt_floor_add_one _
  have hd₀ : d₀ ≤ d := Nat.le_floor (by linarith)
  have hδk0 : (0 : ℝ) < δ * k := by linarith [(Nat.cast_nonneg d₀ : (0 : ℝ) ≤ d₀)]
  have hk0 : (0 : ℝ) < k := pos_of_mul_pos_right hδk0 hδ.le
  have hdk : d < k := by
    have : (d : ℝ) < k := hdle.trans_lt (mul_lt_of_lt_one_left hk0 hδ1)
    exact_mod_cast this
  obtain ⟨F, hF⟩ := exists_isFeketeSet (S.isSectionSpace (k - d))
  have hr : (1 - η) * finrank ℂ (S.H k) ≤ F.card := by
    rw [hF.card_eq]
    exact hratio k hkk₀ d hdle
  have hhalf : (1 / 2 : ℝ) * finrank ℂ (S.H k) ≤ F.card :=
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans hr
  obtain ⟨s, hs, ho, hbd⟩ := hK k hkk₁ d hd₀ hdk
    (by linarith [(Nat.cast_nonneg d₀ : (0 : ℝ) ≤ d₀)]) F hF hhalf
  exact ⟨F.card, s, hs, ho, hr, fun i x ↦ (hbd i x).trans (le_max_left _ _)⟩

end UBP
