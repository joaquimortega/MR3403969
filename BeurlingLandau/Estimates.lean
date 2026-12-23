/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Basics

/-!
# Estimates of sums and integrals of the decay function

Consequences of the volume of small balls and of the local Weyl law: `k_L ≃ L^m`, `K_L(z, z) ≃ L^m`,
integrals of `(1 + L d(z, w))^{-N}` over the space and outside a ball, and sums over separated
points. The points are given by a finite type of indices, so that repeated points are allowed where
the statement makes sense.

## Implementation notes

The integral of the decay function is bounded by a finite sum of indicators of dyadic balls. The
sums over separated points are compared with this integral on disjoint balls of radius comparable to
the separation (`sum_le_setIntegral`); the separation is first decreased to `≤ 1` where needed.
`integral_sq_sum_le` is proved by the Cauchy–Schwarz inequality instead of the Riesz–Thorin theorem
used in the paper; hypotheses and constant are the same.
-/

@[expose] public section

open MeasureTheory Module Filter
open scoped ContDiff ENNReal Topology

namespace BL

/-- Decay functions `a / (1 + L d(f x, g x))^N` are continuous. -/
theorem continuous_decay_dist {X M : Type*} [TopologicalSpace X] [PseudoMetricSpace M] {L : ℝ}
    (hL : 0 ≤ L) (a : ℝ) (N : ℕ) {f g : X → M} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ a / (1 + L * dist (f x) (g x)) ^ N :=
  continuous_const.div₀ ((continuous_const.add (continuous_const.mul (hf.dist hg))).pow N) fun _ ↦
    (pow_pos (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hL dist_nonneg)) N).ne'

namespace SpectralSystem.IsLocalized

variable {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M] [MeasurableSpace M]
  [BorelSpace M]
  {μ : Measure M} [IsFiniteMeasure μ] {S : SpectralSystem M μ} {m : ℕ}

omit [Nonempty M] in
/-- The decay function is integrable. -/
private theorem integrable_decay {L : ℝ} (hL : 0 ≤ L) (w : M) (N : ℕ) :
    Integrable (fun z ↦ L ^ m / (1 + L * dist z w) ^ N) μ :=
  integrable_of_continuous_compact
    (continuous_decay_dist hL _ N continuous_id continuous_const)

omit [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
/-- Balls of radius `t / L` around points separated by `s / L` are disjoint if `t ≤ s / 2`. -/
private theorem pairwise_disjoint_ball {n : ℕ} {x : Fin n → M} {L s s' t : ℝ} (hL : 0 < L)
    (ht : t ≤ s' / 2) (hs : s' ≤ s) (hsep : ∀ i j, i ≠ j → s / L ≤ dist (x i) (x j)) :
    Pairwise (Function.onFun Disjoint fun j ↦ Metric.ball (x j) (t / L)) := by
  intro i j hij
  refine Metric.ball_disjoint_ball (le_trans ?_ (hsep i j hij))
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hL.le

omit [Nonempty M] in
/-- Packing: disjoint balls of radius `t / L` inside `U`. -/
private theorem card_mul_le_measureReal {c : ℝ}
    (hv : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ z : M, c * r ^ m ≤ μ.real (Metric.ball z r))
    {L t : ℝ} (hL : 1 ≤ L) (ht : 0 < t) (ht1 : t ≤ 1) {n : ℕ} (x : Fin n → M)
    (J : Finset (Fin n))
    (hd : (J : Set (Fin n)).Pairwise (Function.onFun Disjoint fun j ↦ Metric.ball (x j) (t / L)))
    {U : Set M} (hU : ∀ j ∈ J, Metric.ball (x j) (t / L) ⊆ U) :
    (J.card : ℝ) * (c * (t / L) ^ m) ≤ μ.real U := by
  have hL0 : 0 < L := by linarith
  have h1 : ∀ j ∈ J, c * (t / L) ^ m ≤ μ.real (Metric.ball (x j) (t / L)) := fun j _ ↦
    hv _ (div_pos ht hL0) ((div_le_one hL0).2 (ht1.trans hL)) _
  rw [← nsmul_eq_mul]
  refine (Finset.card_nsmul_le_sum _ _ _ h1).trans ?_
  rw [← measureReal_biUnion_finset hd fun _ _ ↦ measurableSet_ball]
  exact measureReal_mono (Set.iUnion₂_subset hU)

omit [Nonempty M] in
/-- A sum of values of the decay function at separated points is bounded by its integral. -/
private theorem sum_le_setIntegral {c : ℝ} (hc : 0 < c)
    (hv : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ z : M, c * r ^ m ≤ μ.real (Metric.ball z r))
    {L t A ρ : ℝ} {N : ℕ} {w : M} (hL : 1 ≤ L) (ht : 0 < t) (ht1 : t ≤ 1) (hA : 0 ≤ A)
    {n : ℕ} (x : Fin n → M) (J : Finset (Fin n))
    (hd : (J : Set (Fin n)).Pairwise (Function.onFun Disjoint fun j ↦ Metric.ball (x j) (t / L)))
    (hz : ∀ j ∈ J, ∀ z ∈ Metric.ball (x j) (t / L),
      1 + L * dist z w ≤ A * (1 + L * dist (x j) w) ∧ ρ / L ≤ dist z w) :
    ∑ j ∈ J, 1 / (1 + L * dist (x j) w) ^ N ≤
      A ^ N / (c * t ^ m) * ∫ z in {z | ρ / L ≤ dist z w}, L ^ m / (1 + L * dist z w) ^ N ∂μ := by
  have hL0 : 0 < L := by linarith
  set F : M → ℝ := fun z ↦ L ^ m / (1 + L * dist z w) ^ N with hF
  have hFi : Integrable F μ := integrable_decay hL0.le w N
  have hF0 : ∀ z, 0 ≤ F z := fun z ↦ by
    have : 0 ≤ L * dist z w := mul_nonneg hL0.le dist_nonneg
    positivity
  have hct : 0 < c * t ^ m := by positivity
  have hj : ∀ j ∈ J, 1 / (1 + L * dist (x j) w) ^ N ≤
      A ^ N / (c * t ^ m) * ∫ z in Metric.ball (x j) (t / L), F z ∂μ := by
    intro j hjJ
    have hdj : 0 < 1 + L * dist (x j) w := by
      have : 0 ≤ L * dist (x j) w := mul_nonneg hL0.le dist_nonneg
      positivity
    set q := 1 / (1 + L * dist (x j) w) ^ N with hq
    have hq0 : 0 ≤ q := by positivity
    have h1 : ∀ z ∈ Metric.ball (x j) (t / L), L ^ m * q ≤ A ^ N * F z := by
      intro z hzb
      have h2 := (hz j hjJ z hzb).1
      have h3 : 0 < 1 + L * dist z w := by
        have : 0 ≤ L * dist z w := mul_nonneg hL0.le dist_nonneg
        positivity
      have h4 := pow_le_pow_left₀ h3.le h2 N
      rw [mul_pow] at h4
      simp only [hq, hF]
      rw [mul_one_div, ← mul_div_assoc, div_le_div_iff₀ (pow_pos hdj N) (pow_pos h3 N)]
      have h5 := mul_le_mul_of_nonneg_left h4 (pow_nonneg hL0.le m)
      linarith
    have h6 := setIntegral_mono_on (integrable_const (L ^ m * q)).integrableOn
      (hFi.const_mul (A ^ N)).integrableOn measurableSet_ball h1
    rw [setIntegral_const, smul_eq_mul, integral_const_mul] at h6
    have h7 := mul_le_mul_of_nonneg_right
      (hv _ (div_pos ht hL0) ((div_le_one hL0).2 (ht1.trans hL)) (x j))
      (mul_nonneg (pow_nonneg hL0.le m) hq0)
    have e : c * (t / L) ^ m * (L ^ m * q) = q * (c * t ^ m) := by
      rw [div_pow]
      field_simp
    rw [div_mul_eq_mul_div, le_div_iff₀ hct, ← e]
    exact h7.trans h6
  refine (Finset.sum_le_sum hj).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← integral_biUnion_finset J (fun _ _ ↦ measurableSet_ball) hd fun _ _ ↦ hFi.integrableOn]
  exact setIntegral_mono_set hFi.integrableOn (ae_of_all _ hF0)
    (ae_of_all _ (Set.iUnion₂_subset fun j hjJ z hzb ↦ (hz j hjJ z hzb).2))

omit [CompactSpace M] [Nonempty M] [BorelSpace M] in
/-- `μ(B(z, r)) ≤ C r^m` for all `r > 0`. -/
theorem exists_volume_le (h : S.IsLocalized m) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → ∀ z : M, μ.real (Metric.ball z r) ≤ C * r ^ m := by
  obtain ⟨c₀, hc₀, hv⟩ := h.volume_ball
  obtain ⟨r₀, hr₀, hv⟩ := hv c₀ hc₀
  have hU : 0 ≤ μ.real Set.univ / r₀ ^ m := div_nonneg measureReal_nonneg (by positivity)
  refine ⟨2 * c₀ + μ.real Set.univ / r₀ ^ m, by linarith, fun r hr z ↦ ?_⟩
  rw [add_mul]
  rcases lt_or_ge r r₀ with hlt | hge
  · have h1 := (abs_le.1 (hv r hr hlt z)).2
    have h2 := mul_nonneg hU (pow_nonneg hr.le m)
    linarith
  · have h1 : μ.real (Metric.ball z r) ≤ μ.real Set.univ / r₀ ^ m * r ^ m := by
      refine (measureReal_mono (Set.subset_univ _)).trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀.le hge m) measureReal_nonneg
    have h2 : 0 ≤ 2 * c₀ * r ^ m := by positivity
    linarith

omit [Nonempty M] in
/-- `c r^m ≤ μ(B(z, r))` for `0 < r ≤ 1`. -/
theorem exists_le_volume (h : S.IsLocalized m) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ z : M, c * r ^ m ≤ μ.real (Metric.ball z r) := by
  obtain ⟨c₀, hc₀, hv⟩ := h.volume_ball
  obtain ⟨r₀, hr₀, hv⟩ := hv (c₀ / 2) (by positivity)
  have hlow : ∀ r : ℝ, 0 < r → r < r₀ → ∀ z : M, c₀ / 2 * r ^ m ≤ μ.real (Metric.ball z r) := by
    intro r hr hlt z
    have h1 := (abs_le.1 (hv r hr hlt z)).1
    linarith
  set d := min 1 ((r₀ / 2) ^ m)
  have : 0 < d := lt_min one_pos (by positivity)
  refine ⟨c₀ / 2 * d, by positivity, fun r hr hr1 z ↦ ?_⟩
  rcases lt_or_ge r r₀ with hlt | hge
  · refine le_trans ?_ (hlow r hr hlt z)
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (min_le_left _ _)) (by positivity)
  · have h1 := hlow (r₀ / 2) (by positivity) (by linarith) z
    have h2 : μ.real (Metric.ball z (r₀ / 2)) ≤ μ.real (Metric.ball z r) :=
      measureReal_mono (Metric.ball_subset_ball (by linarith))
    calc c₀ / 2 * d * r ^ m ≤ c₀ / 2 * d :=
          mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr.le hr1)
      _ ≤ c₀ / 2 * (r₀ / 2) ^ m := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ ≤ _ := h1.trans h2

/-- The total measure is positive. -/
theorem measure_univ_pos (h : S.IsLocalized m) : 0 < μ.real Set.univ := by
  obtain ⟨c, hc, hv⟩ := h.exists_le_volume
  obtain ⟨z⟩ := ‹Nonempty M›
  have h1 := hv 1 one_pos le_rfl z
  rw [one_pow, mul_one] at h1
  exact hc.trans_le (h1.trans (measureReal_mono (Set.subset_univ _)))

omit [CompactSpace M] [Nonempty M] [BorelSpace M] [IsFiniteMeasure μ] in
/-- `K_L(z, z) ≃ L^m` for `L ≥ 1`. -/
theorem exists_diag_bounds (h : S.IsLocalized m) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ L : ℝ, 1 ≤ L →
      ∀ z : M, c * L ^ m ≤ S.K L z z ∧ S.K L z z ≤ C * L ^ m := by
  obtain ⟨κ, hκ, hw⟩ := h.weyl
  obtain ⟨L₀, _, hw⟩ := hw (κ / 2) (by positivity)
  obtain ⟨c₀, hc₀, hd⟩ := h.diag_pos
  set L₁ := max L₀ 1
  have h1L₁ : 1 ≤ L₁ := le_max_right _ _
  have hw' : ∀ L : ℝ, L₁ ≤ L → ∀ z : M,
      κ / 2 * L ^ m ≤ S.K L z z ∧ S.K L z z ≤ 3 * κ / 2 * L ^ m := by
    intro L hL z
    have := abs_le.1 (hw L ((le_max_left _ _).trans hL) z)
    constructor <;> linarith [this.1, this.2]
  have hp : 0 < L₁ ^ m := pow_pos (by linarith) m
  refine ⟨min (κ / 2) (c₀ / L₁ ^ m), 3 * κ / 2 * L₁ ^ m, lt_min (by positivity) (by positivity),
    by positivity, fun L hL z ↦ ?_⟩
  have hL0 : 0 ≤ L := by linarith
  have hLm : 1 ≤ L ^ m := one_le_pow₀ hL
  rcases le_or_gt L₁ L with hge | hlt
  · have := hw' L hge z
    constructor
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans this.1
    · refine this.2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1L₁)
  · constructor
    · calc min (κ / 2) (c₀ / L₁ ^ m) * L ^ m ≤ c₀ / L₁ ^ m * L₁ ^ m :=
            mul_le_mul (min_le_right _ _) (pow_le_pow_left₀ hL0 hlt.le m) (by positivity)
              (by positivity)
        _ = c₀ := div_mul_cancel₀ _ hp.ne'
        _ ≤ _ := hd L hL0 z
    · refine (S.K_mono hlt.le z).trans ((hw' L₁ le_rfl z).2.trans ?_)
      exact le_mul_of_one_le_right (by positivity) hLm

omit [CompactSpace M] [Nonempty M] [BorelSpace M] [IsFiniteMeasure μ] in
/-- The kernel of a cut-off with `ε = 1/2` is at least `c L^m` on the diagonal. -/
theorem exists_le_kernel_diag (h : S.IsLocalized m) :
    ∃ c : ℝ, 0 < c ∧ ∀ β : ℝ → ℝ, IsCutoff (1 / 2) β → ∀ L : ℝ, 1 ≤ L → ∀ z : M,
      c * L ^ m ≤ S.kernel β L z z := by
  obtain ⟨c₁, _, hc₁, _, hb⟩ := h.exists_diag_bounds
  obtain ⟨c₀, hc₀, hd⟩ := h.diag_pos
  refine ⟨min c₁ c₀ / 2 ^ m, div_pos (lt_min hc₁ hc₀) (by positivity), fun β hβ L hL z ↦ ?_⟩
  have h1 := S.K_le_kernel (L := L) (by linarith) hβ z
  rw [show L * (1 - 1 / 2) = L / 2 by ring] at h1
  refine le_trans ?_ h1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  rcases le_or_gt 2 L with h2 | h2
  · have h3 := (hb (L / 2) (by linarith) z).1
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at h3
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans h3
  · have h3 := hd (L / 2) (by linarith) z
    exact mul_le_mul ((min_le_right _ _).trans h3) (pow_le_pow_left₀ (by linarith) h2.le m)
      (by positivity) (hc₀.le.trans h3)

/-- `k_L = dim E_L ≃ L^m` for `L ≥ 1`. -/
theorem exists_finrank_bounds (h : S.IsLocalized m) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ L : ℝ, 1 ≤ L →
      c * L ^ m ≤ (finrank ℝ (S.E L) : ℝ) ∧ (finrank ℝ (S.E L) : ℝ) ≤ C * L ^ m := by
  obtain ⟨c, C, hc, hC, hb⟩ := h.exists_diag_bounds
  have hU := h.measure_univ_pos
  refine ⟨c * μ.real Set.univ, C * μ.real Set.univ, mul_pos hc hU, mul_pos hC hU, fun L hL ↦ ?_⟩
  have hi := S.integrable_K_diag μ L
  rw [← S.integral_K_diag L]
  constructor
  · have := integral_mono (integrable_const (c * L ^ m)) hi fun z ↦ (hb L hL z).1
    rw [integral_const, smul_eq_mul] at this
    linarith
  · have := integral_mono hi (integrable_const (C * L ^ m)) fun z ↦ (hb L hL z).2
    rw [integral_const, smul_eq_mul] at this
    linarith

/-- `k_L > 0` for `L ≥ 1`. -/
theorem finrank_E_pos (h : S.IsLocalized m) {L : ℝ} (hL : 1 ≤ L) :
    (0 : ℝ) < finrank ℝ (S.E L) := by
  obtain ⟨c, _, hc, -, hk⟩ := h.exists_finrank_bounds
  exact (mul_pos hc (pow_pos (one_pos.trans_le hL) m)).trans_le (hk L hL).1

omit [Nonempty M] in
/-- (2) of Section 1, with `o(L^m)`: `k_L = κ vol(M) L^m + o(L^m)` with the constant `κ` of the
local Weyl law. -/
theorem tendsto_finrank {κ : ℝ}
    (hκ : ∀ η : ℝ, 0 < η → ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      ∀ z : M, |S.K L z z - κ * L ^ m| ≤ η * L ^ m) :
    Tendsto (fun L : ℝ ↦ (finrank ℝ (S.E L) : ℝ) / L ^ m) atTop (𝓝 (κ * μ.real Set.univ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hU : 0 ≤ μ.real Set.univ := measureReal_nonneg
  set η := ε / (μ.real Set.univ + 1) with hη
  have hη0 : 0 < η := div_pos hε (by linarith)
  obtain ⟨L₀, _, hw⟩ := hκ η hη0
  refine ⟨max L₀ 1, fun L hL ↦ ?_⟩
  have hL0 : 0 < L := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hL)
  have hp : 0 < L ^ m := pow_pos hL0 m
  have h1 := norm_integral_le_of_norm_le_const (μ := μ) (f := fun z ↦ S.K L z z - κ * L ^ m)
    (C := η * L ^ m) (ae_of_all _ fun z ↦ hw L ((le_max_left _ _).trans hL) z)
  rw [integral_sub (S.integrable_K_diag μ L) (integrable_const _), S.integral_K_diag,
    integral_const,
    smul_eq_mul, Real.norm_eq_abs] at h1
  have h2 : (finrank ℝ (S.E L) : ℝ) / L ^ m - κ * μ.real Set.univ =
      ((finrank ℝ (S.E L) : ℝ) - μ.real Set.univ * (κ * L ^ m)) / L ^ m := by
    field_simp
  rw [Real.dist_eq, h2, abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  refine h1.trans_lt ?_
  rw [mul_right_comm]
  refine mul_lt_mul_of_pos_right ?_ hp
  rw [hη, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
  linarith

omit [Nonempty M] in
/-- `∫_{d(z, w) ≥ ρ/L} L^m (1 + L d(z, w))^{-N} dμ(z) ≤ C (1 + ρ)^{-(N - m)}` for `N > m`. -/
theorem exists_integral_decay_le (h : S.IsLocalized m) {N : ℕ} (hN : m < N) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ ρ : ℝ, 0 ≤ ρ → ∀ w : M,
      ∫ z in {z | ρ / L ≤ dist z w}, L ^ m / (1 + L * dist z w) ^ N ∂μ ≤ C / (1 + ρ) ^ (N - m) := by
  obtain ⟨C, hC, hv⟩ := h.exists_volume_le
  refine ⟨2 * C * 2 ^ m, by positivity, fun L hL ρ hρ w ↦ ?_⟩
  have hL0 : 0 < L := by linarith
  set ρ' := 1 + ρ
  have hρ'0 : 0 < ρ' := by linarith
  set D := Metric.diam (Set.univ : Set M)
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (1 + L * D) (one_lt_two (α := ℝ))
  set a : ℕ → ℝ := fun k ↦ L ^ m / (2 ^ k * ρ') ^ N with ha
  set B : ℕ → Set M := fun k ↦ Metric.ball w (2 ^ (k + 1) * ρ' / L) with hB
  set G : M → ℝ := fun z ↦ ∑ k ∈ Finset.range K, (B k).indicator (fun _ ↦ a k) z
  have ha0 : ∀ k, 0 ≤ a k := fun k ↦ by positivity
  have hGi : ∀ k, Integrable ((B k).indicator fun _ ↦ a k) μ := fun k ↦
    (integrable_const _).indicator measurableSet_ball
  have hGint : Integrable G μ := integrable_finsetSum _ fun k _ ↦ hGi k
  have hFG : ∀ z ∈ {z | ρ / L ≤ dist z w}, L ^ m / (1 + L * dist z w) ^ N ≤ G z := by
    intro z hz
    have hz' : ρ ≤ L * dist z w := by
      have := (div_le_iff₀ hL0).1 (show ρ / L ≤ dist z w from hz)
      linarith
    have hx : 1 ≤ (1 + L * dist z w) / ρ' := by
      rw [le_div_iff₀ hρ'0]
      linarith
    obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near hx (one_lt_two (α := ℝ))
    rw [le_div_iff₀ hρ'0] at hk1
    rw [div_lt_iff₀ hρ'0] at hk2
    have hkK : k ∈ Finset.range K := by
      rw [Finset.mem_range]
      refine (pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).1 (lt_of_le_of_lt ?_ hK)
      have h1 : dist z w ≤ D :=
        Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
      have h2 : (2 : ℝ) ^ k ≤ 2 ^ k * ρ' := le_mul_of_one_le_right (by positivity) (by linarith)
      have h3 := mul_le_mul_of_nonneg_left h1 hL0.le
      linarith
    have hzB : z ∈ B k := by
      rw [hB, Metric.mem_ball, lt_div_iff₀ hL0]
      linarith
    refine le_trans ?_ (Finset.single_le_sum
      (fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ ha0 i) z) hkK)
    rw [Set.indicator_of_mem hzB]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) hk1 N)
  have hterm : ∀ k, ∫ z, (B k).indicator (fun _ ↦ a k) z ∂μ ≤
      C * 2 ^ m / ρ' ^ (N - m) * (1 / 2) ^ k := by
    intro k
    rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (hv _ (by positivity) w) (ha0 k)).trans ?_
    have e : C * (2 ^ (k + 1) * ρ' / L) ^ m * a k =
        C * 2 ^ m / ρ' ^ (N - m) * ((2 ^ m) ^ k / (2 ^ N) ^ k) := by
      have e1 : ρ' ^ N = ρ' ^ (N - m) * ρ' ^ m := by rw [← pow_add, Nat.sub_add_cancel hN.le]
      have e2 : ((2 : ℝ) ^ (k + 1)) ^ m = 2 ^ m * (2 ^ m) ^ k := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        ring
      have e3 : ((2 : ℝ) ^ k) ^ N = (2 ^ N) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
      simp only [ha, div_pow, mul_pow, e1, e2, e3]
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← div_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    rw [div_le_iff₀ (by positivity)]
    have : (2 : ℝ) ^ (m + 1) ≤ 2 ^ N := pow_le_pow_right₀ one_le_two hN
    rw [pow_succ] at this
    linarith
  have hs : MeasurableSet {z : M | ρ / L ≤ dist z w} :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).measurableSet
  calc ∫ z in {z | ρ / L ≤ dist z w}, L ^ m / (1 + L * dist z w) ^ N ∂μ
      ≤ ∫ z in {z | ρ / L ≤ dist z w}, G z ∂μ :=
        setIntegral_mono_on (integrable_decay hL0.le w N).integrableOn hGint.integrableOn hs hFG
    _ ≤ ∫ z, G z ∂μ := setIntegral_le_integral hGint
        (ae_of_all _ fun z ↦ Finset.sum_nonneg fun k _ ↦
          Set.indicator_nonneg (fun _ _ ↦ ha0 k) z)
    _ = ∑ k ∈ Finset.range K, ∫ z, (B k).indicator (fun _ ↦ a k) z ∂μ :=
        integral_finsetSum _ fun k _ ↦ hGi k
    _ ≤ ∑ k ∈ Finset.range K, C * 2 ^ m / ρ' ^ (N - m) * (1 / 2) ^ k :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ ≤ C * 2 ^ m / ρ' ^ (N - m) * 2 := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_geometric_two_le K) (by positivity)
    _ = 2 * C * 2 ^ m / ρ' ^ (N - m) := by ring

omit [Nonempty M] in
/-- Sums over points separated by `s / L`:
`∑_{d(z_j, w) ≥ ρ/L} (1 + L d(z_j, w))^{-N} ≤ C (1 + ρ)^{-(N - m)}`. -/
theorem exists_sum_decay_le (h : S.IsLocalized m) {N : ℕ} (hN : m < N) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ (n : ℕ) (x : Fin n → M), (∀ i j, i ≠ j →
      s / L ≤ dist (x i) (x j)) →
      ∀ ρ : ℝ, 0 ≤ ρ → ∀ w : M,
        ∑ j with ρ / L ≤ dist (x j) w, 1 / (1 + L * dist (x j) w) ^ N ≤ C / (1 + ρ) ^ (N - m) := by
  obtain ⟨c, hc, hv⟩ := h.exists_le_volume
  obtain ⟨C, hC, hI⟩ := h.exists_integral_decay_le hN
  set t := min s 1 / 2 with ht
  have ht0 : 0 < t := by
    have : 0 < min s 1 := lt_min hs one_pos
    positivity
  have ht1 : t ≤ 1 / 2 := by
    have := min_le_right s 1
    linarith
  refine ⟨(3 / 2) ^ N / (c * t ^ m) * (C * 2 ^ (N - m)), by positivity,
    fun L hL n x hsep ρ hρ w ↦ ?_⟩
  have hL0 : 0 < L := by linarith
  set ρ₀ := max (ρ - 1 / 2) 0 with hρ₀
  have hρ₀0 : 0 ≤ ρ₀ := le_max_right _ _
  have hdisj := pairwise_disjoint_ball (x := x) hL0 (show t ≤ min s 1 / 2 from le_rfl)
    (min_le_left s 1) hsep
  refine (sum_le_setIntegral (N := N) (w := w) (ρ := ρ₀) (A := 3 / 2) hc hv hL ht0
    (by linarith) (by norm_num) x _ (hdisj.set_pairwise _) fun j hj z hz ↦ ?_).trans ?_
  · have hj' : ρ ≤ L * dist (x j) w := by
      have := (div_le_iff₀ hL0).1 (Finset.mem_filter.1 hj).2
      linarith
    have hz' : L * dist z (x j) < t := by
      have := (lt_div_iff₀ hL0).1 (Metric.mem_ball.1 hz)
      linarith
    have h1 := mul_le_mul_of_nonneg_left (dist_triangle z (x j) w) hL0.le
    have h2 := mul_le_mul_of_nonneg_left (dist_triangle_left (x j) w z) hL0.le
    have : 0 ≤ L * dist (x j) w := mul_nonneg hL0.le dist_nonneg
    refine ⟨by linarith, ?_⟩
    rw [div_le_iff₀ hL0, hρ₀]
    exact max_le (by linarith) (mul_nonneg dist_nonneg hL0.le)
  · rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ((hI L hL ρ₀ hρ₀0 w).trans ?_) (by positivity)
    have h1 : (1 + ρ) / 2 ≤ 1 + ρ₀ := by
      have := le_max_left (ρ - 1 / 2) 0
      linarith
    refine (div_le_div_of_nonneg_left hC.le (by positivity)
      (pow_le_pow_left₀ (by positivity) h1 (N - m))).trans (le_of_eq ?_)
    rw [div_pow, div_div_eq_mul_div]

omit [Nonempty M] in
/-- The sum in the claim (6): if the points are separated by `R / L` with `R ≥ 2`, then
`∑_{j ≠ k} (1 + L d(z_j, z_k))^{-N} ≤ C R^{-(N - m)}`, with `C` independent of `R`. -/
theorem exists_sum_offDiag_le (h : S.IsLocalized m) {N : ℕ} (hN : m < N) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ R : ℝ, 2 ≤ R → ∀ (n : ℕ) (x : Fin n → M),
      (∀ i j, i ≠ j → R / L ≤ dist (x i) (x j)) → ∀ k,
        ∑ j with j ≠ k, 1 / (1 + L * dist (x j) (x k)) ^ N ≤ C / R ^ (N - m) := by
  obtain ⟨c, hc, hv⟩ := h.exists_le_volume
  obtain ⟨C, hC, hI⟩ := h.exists_integral_decay_le hN
  refine ⟨2 ^ N / (c * 1 ^ m) * C, by positivity, fun L hL R hR n x hsep k ↦ ?_⟩
  have hL0 : 0 < L := by linarith
  have hdisj := pairwise_disjoint_ball (x := x) (s := R) (s' := 2) (t := 1) hL0
    (by norm_num) hR hsep
  refine (sum_le_setIntegral (N := N) (w := x k) (ρ := R - 1) (A := 2) hc hv hL one_pos
    le_rfl (by norm_num) x _ (hdisj.set_pairwise _) fun j hj z hz ↦ ?_).trans ?_
  · have hjk : R ≤ L * dist (x j) (x k) := by
      have := (div_le_iff₀ hL0).1 (hsep j k (Finset.mem_filter.1 hj).2)
      linarith
    have hz' : L * dist z (x j) < 1 := by
      have := (lt_div_iff₀ hL0).1 (Metric.mem_ball.1 hz)
      linarith
    have h1 := mul_le_mul_of_nonneg_left (dist_triangle z (x j) (x k)) hL0.le
    have h2 := mul_le_mul_of_nonneg_left (dist_triangle_left (x j) (x k) z) hL0.le
    refine ⟨by linarith, ?_⟩
    rw [div_le_iff₀ hL0]
    linarith
  · rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ((hI L hL (R - 1) (by linarith) (x k)).trans_eq ?_)
      (by positivity)
    rw [add_sub_cancel]

omit [Nonempty M] in
/-- The number of separated points in a ball. -/
theorem exists_card_ball_le (h : S.IsLocalized m) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ (n : ℕ) (x : Fin n → M), (∀ i j, i ≠ j →
      s / L ≤ dist (x i) (x j)) →
      ∀ R : ℝ, 0 < R → ∀ w : M,
        (Nat.card {j // x j ∈ Metric.ball w (R / L)} : ℝ) ≤ C * (1 + R) ^ m := by
  obtain ⟨c, hc, hv⟩ := h.exists_le_volume
  obtain ⟨C, hC, hV⟩ := h.exists_volume_le
  set t := min s 1 / 2 with ht
  have ht0 : 0 < t := by
    have : 0 < min s 1 := lt_min hs one_pos
    positivity
  have ht1 : t ≤ 1 / 2 := by
    have := min_le_right s 1
    linarith
  refine ⟨C / (c * t ^ m), by positivity, fun L hL n x hsep R hR w ↦ ?_⟩
  have hL0 : 0 < L := by linarith
  have hdisj := pairwise_disjoint_ball (x := x) hL0 (show t ≤ min s 1 / 2 from le_rfl)
    (min_le_left s 1) hsep
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h1 := card_mul_le_measureReal (μ := μ) (m := m) hv hL ht0 (by linarith) x
    {j | x j ∈ Metric.ball w (R / L)} (hdisj.set_pairwise _)
    (U := Metric.ball w ((1 + R) / L)) (fun j hj ↦ by
      refine Metric.ball_subset_ball' ?_
      have := Metric.mem_ball.1 (Finset.mem_filter.1 hj).2
      have h2 : t / L + R / L ≤ (1 + R) / L := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hL0.le
      linarith)
  have h2 := h1.trans (hV _ (by positivity) w)
  have e : c * (t / L) ^ m = c * t ^ m / L ^ m := by rw [div_pow, mul_div_assoc]
  rw [e, div_pow (1 + R), ← mul_div_assoc, ← mul_div_assoc,
    div_le_div_iff_of_pos_right (by positivity)] at h2
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact h2

/-- The arithmetic of the volume of an annulus, with the radii `p = R + t + 1` and `q = R - 1`. -/
private theorem annulus_pow_le {m : ℕ} (hm : 1 ≤ m) {c₀ t R : ℝ} (hc₀ : 0 ≤ c₀) (ht : 0 ≤ t)
    (hR : 1 ≤ R) :
    c₀ * ((R + t + 1) ^ m - (R - 1) ^ m) + 1 / R * ((R + t + 1) ^ m + (R - 1) ^ m) ≤
      (c₀ * (m * (t + 2) * (t + 2) ^ (m - 1)) + 2 * (t + 2) ^ m) * R ^ (m - 1) := by
  set p := R + t + 1 with hp
  set q := R - 1 with hq
  have hR0 : 0 < R := by linarith
  have hp0 : 0 < p := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hqp : q ≤ p := by linarith
  have hpow : p ^ m - q ^ m ≤ m * (t + 2) * p ^ (m - 1) := by
    have e : p - q = t + 2 := by
      rw [hp, hq]
      ring
    rw [← e, ← geom_sum₂_mul p q m, mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    refine (Finset.sum_le_card_nsmul _ _ (p ^ (m - 1)) fun i hi ↦ ?_).trans_eq
      (by rw [Finset.card_range, nsmul_eq_mul])
    have hi' := Finset.mem_range.1 hi
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hqp _) (by positivity)).trans_eq ?_
    rw [← pow_add]
    congr 1
    omega
  have hpR : p ≤ (t + 2) * R := by
    have h2 := le_mul_of_one_le_right ht hR
    linarith
  have h2 : p ^ (m - 1) ≤ (t + 2) ^ (m - 1) * R ^ (m - 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hp0.le hpR _
  have h3 : 1 / R * (p ^ m + q ^ m) ≤ 2 * (t + 2) ^ m * R ^ (m - 1) := by
    have h4 : q ^ m ≤ p ^ m := pow_le_pow_left₀ hq0 hqp m
    have h5 : p ^ m ≤ (t + 2) ^ m * (R ^ (m - 1) * R) := by
      rw [← pow_succ, Nat.sub_add_cancel hm, ← mul_pow]
      exact pow_le_pow_left₀ hp0.le hpR _
    rw [one_div, inv_mul_le_iff₀ hR0]
    linarith
  have h6 : c₀ * (p ^ m - q ^ m) ≤ c₀ * (m * (t + 2) * (t + 2) ^ (m - 1)) * R ^ (m - 1) := by
    rw [mul_assoc c₀]
    refine mul_le_mul_of_nonneg_left (hpow.trans ?_) hc₀
    rw [mul_assoc (m * (t + 2) : ℝ)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [add_mul]
  exact add_le_add h6 h3

omit [Nonempty M] in
/-- The number of separated points in an annulus of width `t / L` (Remarks 7 and 8): for each `R`,
if `L` is large, it is at most `C R^{m-1}`, with `C` independent of `R` and `L`. -/
theorem exists_card_annulus_le (h : S.IsLocalized m) (hm : 1 ≤ m) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ᶠ L : ℝ in atTop, ∀ (n : ℕ) (x : Fin n → M),
      (∀ i j, i ≠ j → s / L ≤ dist (x i) (x j)) → ∀ ξ : M,
        (Nat.card {j // x j ∈ Metric.ball ξ ((R + t) / L) ∧
          x j ∉ Metric.ball ξ (R / L)} : ℝ) ≤ C * R ^ (m - 1) := by
  obtain ⟨c, hc, hv⟩ := h.exists_le_volume
  obtain ⟨c₀, hc₀, hV⟩ := h.volume_ball
  set τ := min s 1 / 2 with hτ
  have hτ0 : 0 < τ := by
    have : 0 < min s 1 := lt_min hs one_pos
    positivity
  have hτ1 : τ ≤ 1 / 2 := by
    have := min_le_right s 1
    linarith
  set Ct := c₀ * (m * (t + 2) * (t + 2) ^ (m - 1)) + 2 * (t + 2) ^ m with hCt
  have : 0 < Ct := by positivity
  refine ⟨Ct / (c * τ ^ m), by positivity, fun R hR ↦ ?_⟩
  have : 0 < R := by linarith
  obtain ⟨r₀, hr₀, hV⟩ := hV (1 / R) (by positivity)
  set p := R + t + 1 with hp
  set q := R - 1 with hq
  have hp0 : 0 < p := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hqp : q ≤ p := by linarith
  filter_upwards [eventually_ge_atTop 1, eventually_gt_atTop (p / r₀)] with L hL hLr
  intro n x hsep ξ
  have hL0 : 0 < L := by linarith
  have hpr : p / L < r₀ := by
    rw [div_lt_iff₀ hL0, mul_comm]
    exact (div_lt_iff₀ hr₀).1 hLr
  have hdisj := pairwise_disjoint_ball (x := x) hL0 (show τ ≤ min s 1 / 2 from le_rfl)
    (min_le_left s 1) hsep
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h1 := card_mul_le_measureReal (μ := μ) (m := m) hv hL hτ0 (by linarith) x
    {j | x j ∈ Metric.ball ξ ((R + t) / L) ∧ x j ∉ Metric.ball ξ (R / L)} (hdisj.set_pairwise _)
    (U := Metric.ball ξ (p / L) \ Metric.ball ξ (q / L)) (fun j hj z hz ↦ by
      obtain ⟨_, hin, hout⟩ := Finset.mem_filter.1 hj
      rw [Metric.mem_ball, lt_div_iff₀ hL0] at hin hz
      rw [Metric.mem_ball, lt_div_iff₀ hL0, not_lt] at hout
      have h2 := mul_le_mul_of_nonneg_right (dist_triangle z (x j) ξ) hL0.le
      have h3 := mul_le_mul_of_nonneg_right (dist_triangle_left (x j) ξ z) hL0.le
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, lt_div_iff₀ hL0]
        linarith
      · rw [Metric.mem_ball, lt_div_iff₀ hL0, not_lt]
        linarith)
  have hsmall : c₀ * (q / L) ^ m - 1 / R * (q / L) ^ m ≤ μ.real (Metric.ball ξ (q / L)) := by
    rcases hq0.eq_or_lt with h0 | h0
    · rw [← h0, zero_div, zero_pow (by omega), mul_zero, mul_zero, sub_zero]
      exact measureReal_nonneg
    · have := (abs_le.1 (hV (q / L) (div_pos h0 hL0)
        (lt_of_le_of_lt (div_le_div_of_nonneg_right hqp hL0.le) hpr) ξ)).1
      linarith
  have hbig := (abs_le.1 (hV (p / L) (div_pos hp0 hL0) hpr ξ)).2
  rw [measureReal_sdiff (Metric.ball_subset_ball (div_le_div_of_nonneg_right hqp hL0.le))
    measurableSet_ball] at h1
  have hkey := annulus_pow_le (m := m) hm hc₀.le ht.le hR
  rw [← hp, ← hq, ← hCt] at hkey
  have h7 : ((Finset.univ.filter fun j ↦ x j ∈ Metric.ball ξ ((R + t) / L) ∧
      x j ∉ Metric.ball ξ (R / L)).card : ℝ) * (c * (τ / L) ^ m) ≤
      Ct * R ^ (m - 1) / L ^ m := by
    refine h1.trans ?_
    refine le_trans ?_ (div_le_div_of_nonneg_right hkey (by positivity))
    have e : (c₀ * (p ^ m - q ^ m) + 1 / R * (p ^ m + q ^ m)) / L ^ m =
        (c₀ * (p / L) ^ m + 1 / R * (p / L) ^ m) - (c₀ * (q / L) ^ m - 1 / R * (q / L) ^ m) := by
      rw [div_pow, div_pow]
      ring
    rw [e]
    linarith
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc,
    div_le_div_iff_of_pos_right (by positivity)] at h7
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact h7

end SpectralSystem.IsLocalized

/-- Interpolation between `L¹` and `L^∞` (Riesz–Thorin) for an operator `v ↦ ∑_j a(·, j) v_j` with
`∑_j |a(x, j)| ≤ A` and `∫ |a(·, j)| ≤ B`. The hypothesis `0 ≤ A` is needed if `X` is empty. -/
theorem integral_sq_sum_le {X : Type*} [MeasurableSpace X] {ν : Measure X} {n : ℕ}
    {a : X → Fin n → ℝ} (ha : ∀ j, Integrable (fun x ↦ a x j) ν) {A B : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x, ∑ j, |a x j| ≤ A) (hB : ∀ j, ∫ x, |a x j| ∂ν ≤ B) (v : Fin n → ℝ) :
    ∫ x, (∑ j, a x j * v j) ^ 2 ∂ν ≤ A * B * ∑ j, v j ^ 2 := by
  have h1 : ∀ x, (∑ j, a x j * v j) ^ 2 ≤ A * ∑ j, |a x j| * v j ^ 2 := by
    intro x
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ √|a x j|)
      (fun j ↦ √|a x j| * |v j|)
    have e1 : ∀ j, √|a x j| * (√|a x j| * |v j|) = |a x j * v j| := fun j ↦ by
      rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _), abs_mul]
    have e2 : ∀ j, (√|a x j| * |v j|) ^ 2 = |a x j| * v j ^ 2 := fun j ↦ by
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
    simp only [e1, e2, Real.sq_sqrt (abs_nonneg _)] at this
    calc (∑ j, a x j * v j) ^ 2 ≤ (∑ j, |a x j * v j|) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 2
      _ ≤ _ := this
      _ ≤ _ := mul_le_mul_of_nonneg_right (hA x) (Finset.sum_nonneg fun j _ ↦ by positivity)
  have h2 : Integrable (fun x ↦ A * ∑ j, |a x j| * v j ^ 2) ν :=
    (integrable_finsetSum _ fun j _ ↦ (ha j).abs.mul_const _).const_mul _
  calc _ ≤ ∫ x, A * ∑ j, |a x j| * v j ^ 2 ∂ν :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) h2 (ae_of_all _ h1)
    _ = A * ∑ j, (∫ x, |a x j| ∂ν) * v j ^ 2 := by
        rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ (ha j).abs.mul_const _]
        simp only [integral_mul_const]
    _ ≤ A * ∑ j, B * v j ^ 2 := by
        gcongr with j
        exact hB j
    _ = _ := by rw [← Finset.mul_sum, mul_assoc]

end BL
