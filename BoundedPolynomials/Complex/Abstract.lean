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

`S` is a system of spaces of sections with the estimates of the Bergman kernel of a positive line
bundle. The kernels themselves have fast decay, so the points are Fekete points of level `k - d`,
`d ≈ δ k`, and no cut-off is needed.

## Implementation notes

Proposition 2.13 (`exists_sum_decay_le`) is proved by counting the points in dyadic shells with
disjoint balls, without integrals; `δ ≤ 1` is not needed, and the radius `δ / (2 √k)` is at most the
diameter as soon as there are two points. The instance `V.IsOpenPosMeasure` of the section is
omitted there.

In `exists_finrank_level_ratio`, `δ = η / (2 (n + 1))`, so that `(1 - δ) ^ n ≥ 1 - η / 2` by
Bernoulli's inequality. In the lower Riesz bound, the Cauchy–Schwarz inequality is replaced by the
pointwise inequality `‖s‖ ‖f‖ ≤ ‖s‖² / (2 C) + C ‖f‖² / 2`. The bound `k ^ n ≲ r`, needed for the
size of the normalized kernels, follows from `r ≥ (1 - η) dim H k` and the lower bound of the
Bergman function.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Module FM
open scoped ComplexConjugate

namespace UBP

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure] {S : SectionSystem X} {n : ℕ}
  {β : X → ℝ}

omit [V.IsOpenPosMeasure] in
/-- Proposition 2.13 for sets separated at level `k`. -/
theorem exists_sum_decay_le (hV : VolumeBounds V (2 * n)) {N : ℕ} (hN : 2 * n < N) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ B : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ Λ : Finset X, IsSeparatedAt δ k Λ → ∀ x : X,
      ∑ y ∈ Λ, 1 / (1 + √k * dist x y) ^ N ≤ B := by
  obtain ⟨C, hC, hup⟩ := hV.ball_le
  obtain ⟨c, hc, hlow⟩ := hV.le_ball
  set A : ℝ := C * (1 + δ) ^ (2 * n) / (c * (δ / 2) ^ (2 * n)) with hA
  refine ⟨1 + A * 2 ^ (2 * n) * 2, fun k hk Λ hΛ x ↦ ?_⟩
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have hA0 : 0 ≤ A := by positivity
  have h1 : ∀ y, (1 : ℝ) ≤ 1 + √k * dist x y := fun y ↦
    le_add_of_nonneg_right (mul_nonneg hsk.le dist_nonneg)
  rcases le_or_gt Λ.card 1 with hcard | hcard
  · have h2 : ∑ y ∈ Λ, 1 / (1 + √k * dist x y) ^ N ≤ ∑ _y ∈ Λ, (1 : ℝ) :=
      Finset.sum_le_sum fun y _ ↦ div_le_self zero_le_one (one_le_pow₀ (h1 y))
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h2
    have h3 : (Λ.card : ℝ) ≤ 1 := by exact_mod_cast hcard
    exact (h2.trans h3).trans (le_add_of_nonneg_right (by positivity))
  set r : ℝ := δ / 2 / √k with hr
  have hr0 : 0 ≤ r := by positivity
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
  have hcount : ∀ i : ℕ, ∀ T ⊆ Λ, (∀ y ∈ T, 1 + √k * dist x y < 2 ^ (i + 1)) →
      (T.card : ℝ) ≤ A * (2 ^ (i + 1)) ^ (2 * n) := by
    intro i T hT hTd
    set R : ℝ := (1 + δ) * 2 ^ (i + 1) / √k with hR
    have hsub : ∀ y ∈ T, ball y r ⊆ ball x R := by
      intro y hy
      refine ball_subset_ball' ?_
      have h2 : dist y x ≤ 2 ^ (i + 1) / √k := by
        rw [le_div_iff₀ hsk, dist_comm, mul_comm]
        linarith [hTd y hy]
      have h3 : δ / 2 ≤ δ * 2 ^ (i + 1) := by
        have : (1 : ℝ) ≤ 2 ^ (i + 1) := one_le_pow₀ one_le_two
        nlinarith
      have h4 : r ≤ δ * 2 ^ (i + 1) / √k := by rw [hr]; gcongr
      have e : R = 2 ^ (i + 1) / √k + δ * 2 ^ (i + 1) / √k := by rw [hR]; ring
      linarith
    have hsum : ∑ y ∈ T, V.real (ball y r) ≤ V.real (ball x R) := by
      rw [← measureReal_biUnion_finset (hdisj.subset (by exact_mod_cast hT))
        fun _ _ ↦ measurableSet_ball]
      exact measureReal_mono (Set.iUnion₂_subset hsub)
    have h5 : (T.card : ℝ) * (c * r ^ (2 * n)) ≤ C * R ^ (2 * n) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact ((Finset.sum_le_sum fun y _ ↦ hlow y r hr0 hrdiam).trans hsum).trans
        (hup x R (by positivity))
    have h6 : 0 < c * r ^ (2 * n) := by
      have : 0 < r := by positivity
      positivity
    rw [← le_div_iff₀ h6] at h5
    refine h5.trans_eq ?_
    have := hsk.ne'
    have := hδ.ne'
    rw [hA, hR, hr]
    simp only [div_pow, mul_pow]
    field_simp
  set f : X → ℕ := fun y ↦ Nat.log 2 ⌊1 + √k * dist x y⌋₊
  have hfib : ∀ i ∈ Λ.image f, ∑ y ∈ Λ with f y = i, 1 / (1 + √k * dist x y) ^ N ≤
      A * 2 ^ (2 * n) * (1 / 2) ^ i := by
    intro i _
    have hbounds : ∀ y, f y = i →
        (2 : ℝ) ^ i ≤ 1 + √k * dist x y ∧ 1 + √k * dist x y < 2 ^ (i + 1) := by
      intro y hy
      have hfl : ⌊1 + √k * dist x y⌋₊ ≠ 0 := (Nat.floor_pos.2 (h1 y)).ne'
      constructor
      · have : 2 ^ i ≤ ⌊1 + √k * dist x y⌋₊ := hy ▸ Nat.pow_log_le_self 2 hfl
        calc (2 : ℝ) ^ i ≤ (⌊1 + √k * dist x y⌋₊ : ℝ) := by exact_mod_cast this
          _ ≤ _ := Nat.floor_le (zero_le_one.trans (h1 y))
      · have : ⌊1 + √k * dist x y⌋₊ + 1 ≤ 2 ^ (i + 1) :=
          hy ▸ Nat.lt_pow_succ_log_self one_lt_two _
        calc 1 + √k * dist x y < (⌊1 + √k * dist x y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
          _ ≤ _ := by exact_mod_cast this
    have hle : ∑ y ∈ Λ with f y = i, 1 / (1 + √k * dist x y) ^ N ≤
        ((Λ.filter fun y ↦ f y = i).card : ℝ) * (1 / (2 ^ i) ^ N) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun y hy ↦ ?_
      gcongr
      exact (hbounds y (Finset.mem_filter.1 hy).2).1
    refine hle.trans ?_
    refine (mul_le_mul_of_nonneg_right (hcount i _ (Finset.filter_subset _ _)
      fun y hy ↦ (hbounds y (Finset.mem_filter.1 hy).2).2) (by positivity)).trans ?_
    have h2 : ((2 : ℝ) ^ (i + 1)) ^ (2 * n) * (1 / (2 ^ i) ^ N) ≤
        2 ^ (2 * n) * (1 / 2) ^ i := by
      rw [mul_one_div, div_le_iff₀ (by positivity), one_div, inv_pow, ← pow_mul, ← pow_mul]
      have e : (2 : ℝ) ^ (2 * n) * (2 ^ i)⁻¹ * 2 ^ (i * N) =
          2 ^ (2 * n + i * N - i) := by
        rw [pow_sub₀ _ two_ne_zero (le_add_left (Nat.le_mul_of_pos_right i (by omega))),
          pow_add]
        ring
      rw [e]
      refine pow_le_pow_right₀ one_le_two (Nat.le_sub_of_add_le ?_)
      have := Nat.mul_le_mul_left i (Nat.succ_le_of_lt hN)
      rw [Nat.mul_succ] at this
      linarith
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 hA0
  rw [← Finset.sum_fiberwise_of_maps_to (t := Λ.image f) (g := f)
    fun y hy ↦ Finset.mem_image_of_mem f hy]
  refine (Finset.sum_le_sum hfib).trans ?_
  rw [← Finset.mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (le_add_of_nonneg_left zero_le_one)
  exact (summable_geometric_two.sum_le_tsum _ fun i _ ↦ by positivity).trans_eq
    tsum_geometric_two

/-- The dimension of `H (k - d)` is at least `(1 - η) dim H k` if `d ≤ δ k` and `k` is large. -/
theorem exists_finrank_level_ratio [Nonempty X] (hP : S.IsPositive V n β) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ d : ℕ, (d : ℝ) ≤ δ * k →
      (1 - η) * finrank ℂ (S.H k) ≤ finrank ℂ (S.H (k - d)) := by
  rcases le_or_gt 1 η with hη1 | hη1
  · refine ⟨1 / 2, by norm_num, by norm_num, 0, fun k _ d _ ↦ ?_⟩
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)).trans
      (Nat.cast_nonneg _)
  obtain ⟨C, hC, k₁, hk₁, has⟩ := hP.asymptotics
  have hβint : Integrable β V :=
    hP.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set I := ∫ x, β x ∂V with hI
  have hI0 : 0 < I := by
    refine (integral_pos_iff_support_of_nonneg (fun x ↦ (hP.pos x).le) hβint).2 ?_
    have : Function.support β = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ (hP.pos x).ne'
    rw [this]
    exact isOpen_univ.measure_pos V Set.univ_nonempty
  set D := C * V.real Set.univ with hD
  have hD0 : 0 ≤ D := mul_nonneg hC.le measureReal_nonneg
  have hdim : ∀ k ≥ k₁, |(finrank ℂ (S.H k) : ℝ) - I * k ^ n| ≤ D / √k * k ^ n := by
    intro k hk
    have hH := S.isSectionSpace k
    have hint : Integrable (fun x ↦ ‖kernel V (S.H k) x x‖) V :=
      ((continuous_norm_kernel hH).comp (continuous_id.prodMk continuous_id)
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_norm_kernel_self (V := V) hH, hI, ← integral_mul_const,
      ← integral_sub hint (hβint.mul_const _), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := C * k ^ n / √k)
      (.of_forall fun x ↦ has k hk x)).trans_eq ?_
    rw [hD]; ring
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
  have hi : Integrable (fun x ↦ ‖kernel V H x x‖) V :=
    ((continuous_norm_kernel hH).comp (continuous_id.prodMk continuous_id)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 := integral_mono (μ := V) (integrable_const (c * K)) hi h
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

/-- **Theorem 2.1** for a system of sections. -/
theorem exists_bounded_orthonormal_sections [Nonempty X] (hV : VolumeBounds V (2 * n))
    (hS : S.IsRegular V n) (hP : S.IsPositive V n β) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, ∀ k : ℕ, ∃ (r : ℕ) (s : Fin r → X → ℂ), (∀ i, s i ∈ S.H k) ∧ IsOrthonormal V s ∧
      (1 - η) * finrank ℂ (S.H k) ≤ r ∧ ∀ i x, ‖s i x‖ ≤ C := by
  classical
  wlog hη2 : η ≤ 1 / 2 generalizing η with H
  · obtain ⟨C, hC⟩ := H (η := 1 / 2) (by norm_num) le_rfl
    refine ⟨C, fun k ↦ ?_⟩
    obtain ⟨r, s, h1, h2, h3, h4⟩ := hC k
    refine ⟨r, s, h1, h2, le_trans ?_ h3, h4⟩
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  obtain ⟨δ, hδ, hδ1, k₀, hratio⟩ := exists_finrank_level_ratio (S := S) (V := V) hP hη
  obtain ⟨CI, hCI, d₀, hint⟩ := isInterpolationFor_fekete hS hP
  obtain ⟨cA, CA, hcA, hCA, k₁, -, hdiag⟩ := hP.diag
  obtain ⟨cD, CD, hcD, hCD, k₂, -, hdec⟩ := hP.decay
  obtain ⟨δ₀, hδ₀, -, hsep⟩ := hS.exists_isSeparatedAt
  obtain ⟨B, hB⟩ := exists_sum_decay_le hV (N := 2 * n + 1) (Nat.lt_succ_self _) hδ₀
  obtain ⟨MN, _, hexpN⟩ := exists_exp_neg_le_div hcD (2 * n + 1)
  obtain ⟨Mα, hMα, hexpα⟩ := exists_exp_neg_le_div hcD (2 * n + 2)
  set v := V.real Set.univ
  have hv0 : 0 < v :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos V Set.univ_nonempty).ne' (measure_ne_top _ _)
  set A : ℝ := max (CD / cA * Mα) (CD * MN / (√cA * √(cA * v / 2))) with hA
  set C' : ℝ := CI * (2 / δ) ^ (2 * n) * CA with hC'
  have hC'0 : 0 < C' := by positivity
  obtain ⟨K, hK⟩ := exists_bounded_orthonormal (𝕜 := ℂ) (N := ((2 * n + 1 : ℕ) : ℝ))
    (α := ((2 * n + 2 : ℕ) : ℝ)) (by positivity) (by exact_mod_cast Nat.lt_succ_self _) A B 1
    (c := C'⁻¹) (inv_pos.2 hC'0)
  set K₀ : ℕ := max (max k₀ (max k₁ k₂)) (⌈(d₀ + 2 : ℝ) / δ⌉₊)
  choose Cs s₀ hs₀ ho₀ hb₀ using fun k ↦ exists_bounded_basis S V k
  refine ⟨max K (∑ k ∈ Finset.range K₀, |Cs k|), fun k ↦ ?_⟩
  rcases lt_or_ge k K₀ with hk | hk
  · refine ⟨_, s₀ k, hs₀ k, ho₀ k, mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith),
      fun i x ↦ (hb₀ k i x).trans ?_⟩
    refine le_trans (le_abs_self _) (le_trans ?_ (le_max_right _ _))
    exact Finset.single_le_sum (f := fun k ↦ |Cs k|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.2 hk)
  have hkk₀ : k₀ ≤ k := ((le_max_left _ _).trans (le_max_left _ _)).trans hk
  have hkk₁ : k₁ ≤ k :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hk
  have hkk₂ : k₂ ≤ k :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hk
  have hδk : (d₀ : ℝ) + 2 ≤ δ * k := by
    have h : (d₀ + 2 : ℝ) / δ ≤ k :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hk)
    rw [div_le_iff₀ hδ] at h
    linarith
  set d := ⌊δ * k⌋₊
  have hdle : (d : ℝ) ≤ δ * k := Nat.floor_le (by positivity)
  have hdlt : δ * k < d + 1 := Nat.lt_floor_add_one _
  have hd₀ : d₀ ≤ d := Nat.le_floor (by linarith)
  have hd1 : (1 : ℝ) ≤ d := by
    have : (0 : ℝ) ≤ d₀ := Nat.cast_nonneg _
    linarith
  have : δ * k / 2 ≤ d := by
    have : (0 : ℝ) ≤ d₀ := Nat.cast_nonneg _
    linarith
  have hk0 : (0 : ℝ) < k := pos_of_mul_pos_right (by linarith [(Nat.cast_nonneg d₀ : (0 : ℝ) ≤ d₀)])
    hδ.le
  have hk1 : 1 ≤ k := by exact_mod_cast hk0
  have hdk : d < k := by
    have : (d : ℝ) < k := hdle.trans_lt (mul_lt_of_lt_one_left hk0 hδ1)
    exact_mod_cast this
  have hH := S.isSectionSpace k
  obtain ⟨F, hF⟩ := exists_isFeketeSet (S.isSectionSpace (k - d))
  have hr : (1 - η) * finrank ℂ (S.H k) ≤ F.card := by
    rw [hF.card_eq]
    exact hratio k hkk₀ d hdle
  set z : Fin F.card → X := fun j ↦ (F.equivFin.symm j : X)
  have hsumF : ∀ f : X → ℝ, ∑ j, f (z j) = ∑ y ∈ F, f y := fun f ↦ by
    rw [← Finset.sum_coe_sort F f]
    exact F.equivFin.symm.sum_comp fun y : F ↦ f y
  set Ker := kernel V (S.H k)
  set ν : Fin F.card → ℝ := fun j ↦ √‖Ker (z j) (z j)‖
  have hkn : (0 : ℝ) < (k : ℝ) ^ n := by positivity
  have hνsq : ∀ j, ν j ^ 2 = ‖Ker (z j) (z j)‖ := fun j ↦ Real.sq_sqrt (norm_nonneg _)
  have hνlo : ∀ j, cA * (k : ℝ) ^ n ≤ ν j ^ 2 := fun j ↦
    (hνsq j).symm ▸ (hdiag k hkk₁ (z j)).1
  have hνup : ∀ j, ν j ^ 2 ≤ CA * (k : ℝ) ^ n := fun j ↦
    (hνsq j).symm ▸ (hdiag k hkk₁ (z j)).2
  have hν0 : ∀ j, 0 < ν j := fun j ↦
    Real.sqrt_pos.2 ((mul_pos hcA hkn).trans_le (hdiag k hkk₁ (z j)).1)
  set b : Fin F.card → X → ℂ := fun j x ↦ (ν j : ℂ)⁻¹ * Ker x (z j) with hb
  have hbmem : ∀ j, b j ∈ S.H k := fun j ↦
    (S.H k).smul_mem (ν j : ℂ)⁻¹ (kernel_mem (V := V) (H := S.H k) (z j))
  have hbint : ∀ i j, Integrable (fun x ↦ b i x * conj (b j x)) V := fun i j ↦
    hH.integrable_mul_conj V (hbmem i) (hbmem j)
  have hgram : ∀ i j, gramMatrix V b i j = (ν i : ℂ)⁻¹ * (ν j : ℂ)⁻¹ * Ker (z j) (z i) :=
    gramMatrix_normalized_kernel hH z ν
  have hlow : ∀ a : Fin F.card → ℂ,
      C'⁻¹ * ∑ j, ‖a j‖ ^ 2 ≤ ∫ x, ‖∑ j, a j * b j x‖ ^ 2 ∂V := by
    refine inv_mul_sum_le_integral_of_interpolation hH z hν0 hC'0 fun a ↦ ?_
    let w : X → ℂ := fun x ↦
      if h : x ∈ F then a (F.equivFin ⟨x, h⟩) * ν (F.equivFin ⟨x, h⟩) else 0
    have hw : ∀ j, w (z j) = a j * ν j := fun j ↦ by
      have h : z j ∈ F := (F.equivFin.symm j).property
      have e : F.equivFin ⟨z j, h⟩ = j := F.equivFin.apply_symm_apply j
      simp only [w, dite_eq_left h, e]
    obtain ⟨s, hs, hsw, hsle⟩ := hint d hd₀ k hdk F hF w
    refine ⟨s, hs, fun j ↦ (hsw _ (F.equivFin.symm j).property).trans (hw j), ?_⟩
    have h1 : ∑ x ∈ F, ‖w x‖ ^ 2 ≤ CA * (k : ℝ) ^ n * ∑ j, ‖a j‖ ^ 2 := by
      rw [← hsumF fun x ↦ ‖w x‖ ^ 2, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [hw, norm_mul, Complex.norm_of_nonneg (hν0 j).le, mul_pow, mul_comm (CA * (k : ℝ) ^ n)]
      exact mul_le_mul_of_nonneg_left (hνup j) (sq_nonneg _)
    have h2 : (k / d : ℝ) ^ (2 * n) ≤ (2 / δ) ^ (2 * n) := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [div_le_div_iff₀ (by linarith) hδ]
      linarith
    refine hsle.trans ?_
    refine (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hCI.le)
      hkn.le) h1 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)).trans_eq ?_
    have := hkn.ne'
    rw [hC']
    field_simp
  have hsk : (0 : ℝ) ≤ √k := Real.sqrt_nonneg _
  have ht : ∀ x y : X, 0 ≤ √k * dist x y := fun x y ↦ mul_nonneg hsk dist_nonneg
  have hker : ∀ (m : ℕ) (M : ℝ), (∀ t : ℝ, 0 ≤ t → Real.exp (-cD * t) ≤ M / (1 + t) ^ m) →
      ∀ x y, ‖Ker x y‖ ≤ CD * (k : ℝ) ^ n * (M / (1 + √k * dist x y) ^ m) := by
    intro m M hM x y
    refine (hdec k hkk₂ x y).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [mul_assoc]
    exact hM _ (ht x y)
  have hgramle : ∀ i j, ‖gramMatrix V b i j‖ ≤
      A / (1 + √k * dist (z i) (z j)) ^ ((2 * n + 2 : ℕ) : ℝ) := by
    intro i j
    have hνν : cA * (k : ℝ) ^ n ≤ ν i * ν j := by
      have h : (cA * (k : ℝ) ^ n) ^ 2 ≤ (ν i * ν j) ^ 2 := by
        rw [mul_pow (ν i), sq (cA * _)]
        exact mul_le_mul (hνlo i) (hνlo j) (by positivity) (sq_nonneg _)
      exact le_of_pow_le_pow_left₀ two_ne_zero (mul_pos (hν0 i) (hν0 j)).le h
    have h1 := hker _ _ hexpα (z j) (z i)
    rw [dist_comm] at h1
    rw [Real.rpow_natCast, hgram, norm_mul, norm_mul, norm_inv, norm_inv,
      Complex.norm_of_nonneg (hν0 i).le, Complex.norm_of_nonneg (hν0 j).le, ← mul_inv,
      inv_mul_le_iff₀ (mul_pos (hν0 i) (hν0 j))]
    refine h1.trans ?_
    have hpos : (0 : ℝ) < (1 + √k * dist (z i) (z j)) ^ (2 * n + 2) :=
      pow_pos (by linarith [ht (z i) (z j)]) _
    have h2 : CD * Mα ≤ cA * A := by
      have := mul_le_mul_of_nonneg_left (le_max_left (CD / cA * Mα)
        (CD * MN / (√cA * √(cA * v / 2)))) hcA.le
      rw [← hA] at this
      refine le_trans (le_of_eq ?_) this
      field_simp
    have hA0 : 0 ≤ A := (mul_nonneg (div_nonneg hCD.le hcA.le) hMα.le).trans (le_max_left _ _)
    rw [mul_div_assoc', mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hpos.le
    calc CD * (k : ℝ) ^ n * Mα = CD * Mα * k ^ n := by ring
      _ ≤ cA * A * k ^ n := mul_le_mul_of_nonneg_right h2 hkn.le
      _ = cA * k ^ n * A := by ring
      _ ≤ ν i * ν j * A := mul_le_mul_of_nonneg_right hνν hA0
  have hsepk : IsSeparatedAt δ₀ k F :=
    isSeparatedAt_of_level_le hδ₀.le (Nat.sub_le k d) (by omega) (hsep (k - d) (by omega) F hF)
  have hsum : ∀ x, ∑ j, 1 / (1 + √k * dist x (z j)) ^ ((2 * n + 1 : ℕ) : ℝ) ≤ B := fun x ↦ by
    simp only [Real.rpow_natCast]
    rw [hsumF fun y ↦ 1 / (1 + √k * dist x y) ^ (2 * n + 1)]
    exact hB k hk1 F hsepk x
  have hsize : ∀ j x, ‖b j x‖ ≤
      A * √F.card / (1 + √k * dist x (z j)) ^ ((2 * n + 1 : ℕ) : ℝ) := by
    intro j x
    have hcard : cA * v / 2 * (k : ℝ) ^ n ≤ F.card :=
      le_trans (mul_le_finrank_of_le_norm_kernel hH fun y ↦ (hdiag k hkk₁ y).1)
        ((mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - η by linarith) (Nat.cast_nonneg _)).trans
          hr)
    have hsqrt : √(cA * v / 2) * √((k : ℝ) ^ n) ≤ √F.card := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hcard
    have hνge : √cA * √((k : ℝ) ^ n) ≤ ν j := by
      rw [← Real.sqrt_mul hcA.le]
      exact Real.sqrt_le_sqrt (hdiag k hkk₁ (z j)).1
    have hpos : (0 : ℝ) < (1 + √k * dist x (z j)) ^ (2 * n + 1) :=
      pow_pos (by linarith [ht x (z j)]) _
    have h2 : CD * MN ≤ A * (√cA * √(cA * v / 2)) := by
      rw [← div_le_iff₀ (by positivity)]
      exact le_max_right _ _
    have hA0 : 0 ≤ A := (mul_nonneg (div_nonneg hCD.le hcA.le) hMα.le).trans (le_max_left _ _)
    rw [Real.rpow_natCast]
    simp only [hb]
    rw [norm_mul, norm_inv, Complex.norm_of_nonneg (hν0 j).le, inv_mul_le_iff₀ (hν0 j)]
    refine (hker _ _ hexpN x (z j)).trans ?_
    rw [mul_div_assoc', mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hpos.le
    set q := √((k : ℝ) ^ n)
    have hq2 : (k : ℝ) ^ n = q * q := (Real.mul_self_sqrt hkn.le).symm
    have hq0 : 0 ≤ q := Real.sqrt_nonneg _
    calc CD * (k : ℝ) ^ n * MN = CD * MN * (q * q) := by rw [hq2]; ring
      _ ≤ A * (√cA * √(cA * v / 2)) * (q * q) :=
          mul_le_mul_of_nonneg_right h2 (mul_nonneg hq0 hq0)
      _ = (√cA * q) * (A * (√(cA * v / 2) * q)) := by ring
      _ ≤ ν j * (A * √F.card) :=
          mul_le_mul hνge (mul_le_mul_of_nonneg_left hsqrt hA0)
            (mul_nonneg hA0 (mul_nonneg (Real.sqrt_nonneg _) hq0)) (hν0 j).le
  obtain ⟨s, hs, ho, hbd⟩ := hK X V (√k) hsk F.card z b (fourierMatrix F.card)
    (fourierMatrix_mul_conjTranspose _) (fun i j ↦ (norm_fourierMatrix _ i j).le) hbint hlow
    hgramle hsum hsize
  refine ⟨F.card, s, fun i ↦ ?_, ho, hr, fun i x ↦ (hbd i x).trans (le_max_left _ _)⟩
  refine Submodule.span_le.2 ?_ (hs i)
  rintro - ⟨j, rfl⟩
  exact hbmem j

end UBP
