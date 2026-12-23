/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Estimates

/-!
# Oscillation of band-limited functions and the Plancherel–Pólya theorem

The functions of `E_L` oscillate little on balls of radius `1/L` (Bernstein's inequality (4), in
Lipschitz form), and Theorem 3: the inequality (5) characterizes the finite unions of uniformly
separated families.

## Implementation notes

All the estimates use the kernel `B = kernel β (2L)`, which reproduces `E_L`, and Cauchy–Schwarz
with the weight `L^m (1 + L d(z, w))^{-N}`. In `exists_integral_osc_le` the hypotheses
`Measurable p` and `0 ≤ δ` are not needed, and neither is `0 ≤ δ` in `exists_sum_osc_le`.
`exists_sum_osc_le_colour` (finitely many colours) is used in `BeurlingLandau.Sampling`.
-/

@[expose] public section

open MeasureTheory Module Filter
open scoped ContDiff ENNReal Topology

namespace BL

section Helpers

/-- The weighted Cauchy–Schwarz inequality for continuous functions. -/
theorem sq_integral_weight_mul_le {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {ν : Measure X} [IsFiniteMeasure ν]
    {g f : X → ℝ} (hg : Continuous g) (hf : Continuous f)
    (h0 : ∀ x, 0 ≤ g x) :
    (∫ x, g x * f x ∂ν) ^ 2 ≤ (∫ x, g x ∂ν) * ∫ x, g x * f x ^ 2 ∂ν := by
  have hquad : ∀ t : ℝ, 0 ≤ (∫ x, g x ∂ν) * (t * t) + (-2 * ∫ x, g x * f x ∂ν) * t
      + ∫ x, g x * f x ^ 2 ∂ν := by
    intro t
    have i1 : Integrable (fun x ↦ t * t * g x) ν :=
      integrable_of_continuous_compact (by fun_prop)
    have i2 : Integrable (fun x ↦ -2 * t * (g x * f x)) ν :=
      integrable_of_continuous_compact (by fun_prop)
    have i3 : Integrable (fun x ↦ g x * f x ^ 2) ν :=
      integrable_of_continuous_compact (by fun_prop)
    have hpos : 0 ≤ ∫ x, (t * t * g x + -2 * t * (g x * f x)) + g x * f x ^ 2 ∂ν := by
      refine integral_nonneg fun x ↦ ?_
      have : t * t * g x + -2 * t * (g x * f x) + g x * f x ^ 2 = g x * (t - f x) ^ 2 := by ring
      simp only [Pi.zero_apply, this]
      exact mul_nonneg (h0 x) (sq_nonneg _)
    rw [integral_add (by exact i1.add i2) i3, integral_add i1 i2, integral_const_mul,
      integral_const_mul] at hpos
    linear_combination hpos
  have := discrim_le_zero hquad
  rw [discrim] at this
  nlinarith

/-- The Cauchy–Schwarz inequality for continuous functions. -/
theorem sq_integral_mul_le_of_continuous {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {ν : Measure X} [IsFiniteMeasure ν]
    {u v : X → ℝ} (hu : Continuous u) (hv : Continuous v) :
    (∫ x, u x * v x ∂ν) ^ 2 ≤ (∫ x, u x ^ 2 ∂ν) * ∫ x, v x ^ 2 ∂ν := by
  have hquad : ∀ t : ℝ, 0 ≤ (∫ x, u x ^ 2 ∂ν) * (t * t) + (2 * ∫ x, u x * v x ∂ν) * t
      + ∫ x, v x ^ 2 ∂ν := by
    intro t
    have i1 : Integrable (fun x ↦ t * t * u x ^ 2) ν :=
      integrable_of_continuous_compact (by fun_prop)
    have i2 : Integrable (fun x ↦ 2 * t * (u x * v x)) ν :=
      integrable_of_continuous_compact (by fun_prop)
    have i3 : Integrable (fun x ↦ v x ^ 2) ν := integrable_of_continuous_compact (by fun_prop)
    have hpos : 0 ≤ ∫ x, (t * t * u x ^ 2 + 2 * t * (u x * v x)) + v x ^ 2 ∂ν := by
      refine integral_nonneg fun x ↦ ?_
      have : t * t * u x ^ 2 + 2 * t * (u x * v x) + v x ^ 2 = (t * u x + v x) ^ 2 := by ring
      simp only [Pi.zero_apply, this]
      exact sq_nonneg _
    rw [integral_add (by exact i1.add i2) i3, integral_add i1 i2, integral_const_mul,
      integral_const_mul] at hpos
    linear_combination hpos
  have := discrim_le_zero hquad
  rw [discrim] at this
  nlinarith

/-- A symmetric relation on `Fin n` in which every vertex has at most `N` neighbours (itself
included) can be coloured with `N + 1` colours. -/
theorem exists_colouring {N : ℕ} : ∀ (n : ℕ) (r : Fin n → Fin n → Prop) [DecidableRel r],
    (∀ i j, r i j → r j i) → (∀ j, (Finset.univ.filter fun i ↦ r i j).card ≤ N) →
    ∃ col : Fin n → Fin (N + 1), ∀ i j, i ≠ j → r i j → col i ≠ col j := by
  intro n
  induction n with
  | zero => exact fun _ _ _ _ ↦ ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ n ih =>
    intro r _ hsymm hcard
    obtain ⟨col, hcol⟩ := ih (fun i j ↦ r i.castSucc j.castSucc) (fun i j ↦ hsymm _ _)
      (fun j ↦ by
        refine le_trans ?_ (hcard j.castSucc)
        refine Finset.card_le_card_of_injOn Fin.castSucc (fun i hi ↦ ?_)
          (Fin.castSucc_injective n).injOn
        simpa using hi)
    set used := (Finset.univ.filter fun i : Fin n ↦ r i.castSucc (Fin.last n)).image col
    have hlt : used.card < (Finset.univ : Finset (Fin (N + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin, Nat.lt_succ_iff]
      refine Finset.card_image_le.trans (le_trans ?_ (hcard (Fin.last n)))
      refine Finset.card_le_card_of_injOn Fin.castSucc (fun i hi ↦ ?_)
        (Fin.castSucc_injective n).injOn
      simpa using hi
    obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hfree : ∀ i : Fin n, r i.castSucc (Fin.last n) → col i ≠ c := by
      intro i hi heq
      exact hc (Finset.mem_image.2 ⟨i, by simpa using hi, heq⟩)
    refine ⟨Fin.snoc col c, fun i j ↦ ?_⟩
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact fun h ↦ absurd rfl h
      | cast j =>
        intro _ hr
        rw [Fin.snoc_last, Fin.snoc_castSucc]
        exact (hfree j (hsymm _ _ hr)).symm
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        intro _ hr
        rw [Fin.snoc_last, Fin.snoc_castSucc]
        exact hfree i hr
      | cast j =>
        intro hne hr
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hcol i j (fun h ↦ hne (by rw [h])) hr

/-- If `a ∑_j g(e_j)` is at most `B` for all injective enumerations `e` of subsets of one colour,
then `a ∑_j g j ≤ K B`, where `K` is the number of colours. -/
theorem mul_sum_le_of_colouring {n K : ℕ} (col : Fin n → Fin K) (g : Fin n → ℝ) (a B : ℝ)
    (h : ∀ c : Fin K, ∀ (n' : ℕ) (e : Fin n' → Fin n), Function.Injective e → (∀ i, col (e i) = c) →
      a * ∑ i, g (e i) ≤ B) : a * ∑ j, g j ≤ K * B := by
  have h1 : ∀ c : Fin K, a * ∑ j with col j = c, g j ≤ B := by
    intro c
    let e := (Fintype.equivFin {j // col j = c}).symm
    have h2 := h c _ (fun i ↦ (e i).val) (Subtype.val_injective.comp e.injective)
      fun i ↦ (e i).property
    rwa [e.sum_comp (fun j : {j // col j = c} ↦ g j.val),
      ← Finset.sum_subtype (Finset.univ.filter fun j ↦ col j = c) (by simp) g] at h2
  rw [← Finset.sum_fiberwise Finset.univ col, Finset.mul_sum]
  refine (Finset.sum_le_sum fun c _ ↦ h1 c).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- A small enough `ε` makes `A ε²` at most `1 / 4`. -/
theorem mul_sq_le_of_le_sqrt {A ε : ℝ} (hA : 0 < A) (hε : 0 ≤ ε) (h : ε ≤ √(1 / (4 * A))) :
    A * ε ^ 2 ≤ 1 / 4 := by
  have h1 := pow_le_pow_left₀ hε h 2
  rw [Real.sq_sqrt (by positivity)] at h1
  refine (mul_le_mul_of_nonneg_left h1 hA.le).trans_eq ?_
  field_simp

end Helpers

namespace SpectralSystem.IsLocalized

variable {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M] [MeasurableSpace M]
  [BorelSpace M]
  {μ : Measure M} [IsFiniteMeasure μ] {S : SpectralSystem M μ} {m : ℕ}

omit [Nonempty M] in
/-- The integral of the decay function is bounded. -/
private theorem exists_int_decay (h : S.IsLocalized m) {N : ℕ} (hN : m < N) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ z : M,
      ∫ w, L ^ m / (1 + L * dist z w) ^ N ∂μ ≤ C ∧
      ∫ w, L ^ m / (1 + L * dist w z) ^ N ∂μ ≤ C := by
  obtain ⟨C, hC, hI⟩ := h.exists_integral_decay_le hN
  refine ⟨C, hC, fun L hL z ↦ ?_⟩
  have h0 := hI L hL 0 le_rfl z
  have huniv : {w : M | 0 / L ≤ dist w z} = Set.univ :=
    Set.eq_univ_of_forall fun w ↦ by simp
  rw [huniv, setIntegral_univ, add_zero, one_pow, div_one] at h0
  exact ⟨by simpa only [dist_comm z] using h0, h0⟩

omit [CompactSpace M] [Nonempty M] [BorelSpace M] [IsFiniteMeasure μ] in
/-- The bounds for the kernel `B = kernel β (2L)` that reproduces `E_L`. -/
private theorem exists_kernel_bounds (h : S.IsLocalized m) (N : ℕ) :
    ∃ β : ℝ → ℝ, IsCutoff (1 / 2) β ∧ ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ z w : M,
      |S.kernel β (2 * L) z w| ≤ C * (L ^ m / (1 + L * dist z w) ^ N) ∧
      ∀ z' : M, dist z z' ≤ 1 / L → |S.kernel β (2 * L) z w - S.kernel β (2 * L) z' w|
        ≤ C * (L * dist z z') * (L ^ m / (1 + L * dist z w) ^ N) := by
  obtain ⟨β, hβ⟩ := exists_isCutoff (ε := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨C1, hC1, hdec⟩ := h.kernel_decay β hβ.toIsMultiplier N
  obtain ⟨C2, hC2, hlip⟩ := h.kernel_lipschitz β hβ.toIsMultiplier N
  set A : ℝ := C1 * 2 ^ m with hA
  set B : ℝ := C2 * 2 ^ (m + 1) with hB
  have hA0 : 0 < A := by positivity
  have hB0 : 0 < B := by positivity
  set C : ℝ := A + B + A * (1 + 2 ^ N) * 2
  have h1 : 0 ≤ A * (1 + 2 ^ N) * 2 := by positivity
  refine ⟨β, hβ, C, by linarith, fun L hL z w ↦ ?_⟩
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  have h2L : 1 ≤ 2 * L := by linarith
  set g : M → ℝ := fun z ↦ L ^ m / (1 + L * dist z w) ^ N with hg
  have hg0 : ∀ z, 0 ≤ g z := fun z ↦ by
    have : 0 ≤ L * dist z w := mul_nonneg hL0.le dist_nonneg
    positivity
  have hden : ∀ a : M, (1 + L * dist a w) ^ N ≤ (1 + 2 * L * dist a w) ^ N := by
    intro a
    have : 0 ≤ L * dist a w := mul_nonneg hL0.le dist_nonneg
    gcongr
    linarith
  have hdecay : ∀ a : M, |S.kernel β (2 * L) a w| ≤ A * g a := by
    intro a
    refine (hdec (2 * L) h2L a w).trans ?_
    have : 0 ≤ L * dist a w := mul_nonneg hL0.le dist_nonneg
    have hpos : 0 < (1 + L * dist a w) ^ N := by positivity
    rw [hg, hA, mul_pow]
    calc C1 * (2 ^ m * L ^ m) / (1 + 2 * L * dist a w) ^ N
        ≤ C1 * (2 ^ m * L ^ m) / (1 + L * dist a w) ^ N :=
          div_le_div_of_nonneg_left (by positivity) hpos (hden a)
      _ = C1 * 2 ^ m * (L ^ m / (1 + L * dist a w) ^ N) := by ring
  change |S.kernel β (2 * L) z w| ≤ C * g z ∧ ∀ z' : M, dist z z' ≤ 1 / L →
    |S.kernel β (2 * L) z w - S.kernel β (2 * L) z' w| ≤ C * (L * dist z z') * g z
  refine ⟨(hdecay z).trans (mul_le_mul_of_nonneg_right (by linarith) (hg0 z)), fun z' hz' ↦ ?_⟩
  have hd0 : 0 ≤ L * dist z z' := mul_nonneg hL0.le dist_nonneg
  rcases le_or_gt (dist z z') (1 / (2 * L)) with hsmall | hbig
  · have hb : |S.kernel β (2 * L) z w - S.kernel β (2 * L) z' w|
        ≤ B * (L * dist z z') * g z := by
      refine (hlip (2 * L) h2L z z' w hsmall).trans ?_
      have : 0 ≤ L * dist z w := mul_nonneg hL0.le dist_nonneg
      have hpos : 0 < (1 + L * dist z w) ^ N := by positivity
      rw [hg, hB, mul_pow]
      calc C2 * (2 ^ m * L ^ m) * (2 * L * dist z z') / (1 + 2 * L * dist z w) ^ N
          ≤ C2 * (2 ^ m * L ^ m) * (2 * L * dist z z') / (1 + L * dist z w) ^ N := by
            exact div_le_div_of_nonneg_left (by positivity) hpos (hden z)
        _ = C2 * 2 ^ (m + 1) * (L * dist z z') * (L ^ m / (1 + L * dist z w) ^ N) := by ring
    refine hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hd0) (hg0 z))
    linarith
  · have h2 : 1 ≤ 2 * (L * dist z z') := by
      rw [div_lt_iff₀ (by positivity)] at hbig
      linarith
    have hgg : g z' ≤ 2 ^ N * g z := by
      have hz : 0 ≤ L * dist z w := mul_nonneg hL0.le dist_nonneg
      have hz'w : 0 ≤ L * dist z' w := mul_nonneg hL0.le dist_nonneg
      have hle : 1 + L * dist z w ≤ 2 * (1 + L * dist z' w) := by
        have h3 : L * dist z z' ≤ 1 := by
          rw [le_div_iff₀ hL0] at hz'
          linarith
        have h4 : L * dist z w ≤ L * dist z z' + L * dist z' w := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (dist_triangle z z' w) hL0.le
        linarith
      have h5 : (1 + L * dist z w) ^ N ≤ 2 ^ N * (1 + L * dist z' w) ^ N := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hle N
      simp only [hg]
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      calc L ^ m * (1 + L * dist z w) ^ N
          ≤ L ^ m * (2 ^ N * (1 + L * dist z' w) ^ N) := by gcongr
        _ = 2 ^ N * L ^ m * (1 + L * dist z' w) ^ N := by ring
    calc |S.kernel β (2 * L) z w - S.kernel β (2 * L) z' w|
        ≤ |S.kernel β (2 * L) z w| + |S.kernel β (2 * L) z' w| := abs_sub _ _
      _ ≤ A * g z + A * (2 ^ N * g z) :=
          add_le_add (hdecay z) ((hdecay z').trans (mul_le_mul_of_nonneg_left hgg hA0.le))
      _ = A * (1 + 2 ^ N) * 1 * g z := by ring
      _ ≤ A * (1 + 2 ^ N) * (2 * (L * dist z z')) * g z := by
          have := hg0 z
          gcongr
      _ = A * (1 + 2 ^ N) * 2 * (L * dist z z') * g z := by ring
      _ ≤ C * (L * dist z z') * g z := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hd0) (hg0 z)
          linarith

omit [Nonempty M] in
/-- Pointwise bound: `|f(x)| ≤ C L^{m/2} ‖f‖₂` for `f ∈ E_L`. -/
theorem exists_sq_le (h : S.IsLocalized m) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ f ∈ S.E L, ∀ x, f x ^ 2 ≤ C * L ^ m * ∫ y, f y ^ 2 ∂μ := by
  obtain ⟨c, C, -, hC, hK⟩ := h.exists_diag_bounds
  refine ⟨C, hC, fun L hL f hf x ↦ ?_⟩
  have hfc := S.continuous_of_mem_E hf
  have hI : 0 ≤ ∫ y, f y ^ 2 ∂μ := integral_nonneg fun y ↦ sq_nonneg _
  calc f x ^ 2 = (∫ w, S.K L x w * f w ∂μ) ^ 2 := by rw [← S.reproducing hf x]
    _ ≤ (∫ w, S.K L x w ^ 2 ∂μ) * ∫ y, f y ^ 2 ∂μ :=
        sq_integral_mul_le_of_continuous (S.continuous_K L x) hfc
    _ ≤ C * L ^ m * ∫ y, f y ^ 2 ∂μ := by
        rw [S.integral_K_sq]
        exact mul_le_mul_of_nonneg_right (hK L hL x).2 hI

omit [Nonempty M] in
/-- **Bernstein's inequality** (4) in Lipschitz form: `|f(x) - f(y)| ≤ C L d(x, y) ‖f‖_∞` for
`f ∈ E_L`. -/
theorem exists_bernstein (h : S.IsLocalized m) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ f ∈ S.E L, ∀ B : ℝ, (∀ x, |f x| ≤ B) →
      ∀ x y, |f x - f y| ≤ C * L * dist x y * B := by
  obtain ⟨β, hβ, C, hC, hB⟩ := h.exists_kernel_bounds (m + 1)
  obtain ⟨Cg, hCg, hg⟩ := h.exists_int_decay (Nat.lt_succ_self m)
  refine ⟨C * Cg + 2, by positivity, fun L hL f hf B hfB x y ↦ ?_⟩
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  have hfc := S.continuous_of_mem_E hf
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hfB x)
  have : 0 ≤ L * dist x y := mul_nonneg hL0.le dist_nonneg
  have e : (C * Cg + 2) * L * dist x y * B
      = C * Cg * (L * dist x y) * B + 2 * (L * dist x y) * B := by ring
  have h1 : 0 ≤ C * Cg * (L * dist x y) * B := by positivity
  have h2 : 0 ≤ 2 * (L * dist x y) * B := by positivity
  rcases le_or_gt (dist x y) (1 / L) with hxy | hxy
  · have i : ∀ a, Integrable (fun w ↦ S.kernel β (2 * L) a w * f w) μ := fun a ↦
      integrable_of_continuous_compact ((S.continuous_kernel_right _ _ a).mul hfc)
    have key : |f x - f y| ≤ C * (L * dist x y) * B * Cg := by
      rw [S.transform_two_mul hβ hL0 hf x, S.transform_two_mul hβ hL0 hf y,
        ← integral_sub (i x) (i y), ← Real.norm_eq_abs]
      have hcont :=
        continuous_decay_dist hL0.le (L ^ m) (m + 1) (continuous_const (y := x)) continuous_id
      refine (norm_integral_le_of_norm_le
        (g := fun w ↦ C * (L * dist x y) * B * (L ^ m / (1 + L * dist x w) ^ (m + 1)))
        (integrable_of_continuous_compact (continuous_const.mul hcont))
        (ae_of_all _ fun w ↦ ?_)).trans ?_
      · rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        refine (mul_le_mul ((hB L hL x w).2 y hxy) (hfB w) (abs_nonneg _) ?_).trans_eq (by ring)
        have : 0 ≤ L * dist x w := mul_nonneg hL0.le dist_nonneg
        positivity
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hg L hL x).1 (by positivity)
    linear_combination key + h2 + e
  · have h3 : 1 ≤ L * dist x y := by
      rw [div_lt_iff₀ hL0] at hxy
      linarith
    have h4 : |f x - f y| ≤ 2 * 1 * B := by
      have := abs_sub (f x) (f y)
      linarith [hfB x, hfB y]
    have h5 : 2 * 1 * B ≤ 2 * (L * dist x y) * B := by gcongr
    linarith

/-- The estimate of [14, Proposition 3.4] in Lipschitz form:
`|f(x) - f(y)|² ≤ C k_L (L d(x, y))² ‖f‖₂²`. -/
theorem exists_bernstein_L2 (h : S.IsLocalized m) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ f ∈ S.E L, ∀ x y,
      (f x - f y) ^ 2 ≤ C * finrank ℝ (S.E L) * (L * dist x y) ^ 2 * ∫ z, f z ^ 2 ∂μ := by
  obtain ⟨β, hβ, C, hC, hB⟩ := h.exists_kernel_bounds (m + 1)
  obtain ⟨Cg, hCg, hg⟩ := h.exists_int_decay (Nat.lt_succ_self m)
  obtain ⟨C1, hC1, hsq⟩ := h.exists_sq_le
  obtain ⟨c, Ck, hc, -, hk⟩ := h.exists_finrank_bounds
  set A : ℝ := C ^ 2 * Cg + 4 * C1 with hA
  have hA0 : 0 < A := by positivity
  refine ⟨A / c, by positivity, fun L hL f hf x y ↦ ?_⟩
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  have hfc := S.continuous_of_mem_E hf
  have hI : 0 ≤ ∫ z, f z ^ 2 ∂μ := integral_nonneg fun y ↦ sq_nonneg _
  have key : (f x - f y) ^ 2 ≤ A * L ^ m * (L * dist x y) ^ 2 * ∫ z, f z ^ 2 ∂μ := by
    have e : A * L ^ m * (L * dist x y) ^ 2 * ∫ z, f z ^ 2 ∂μ
        = C ^ 2 * Cg * L ^ m * (L * dist x y) ^ 2 * (∫ z, f z ^ 2 ∂μ)
          + 4 * C1 * L ^ m * (L * dist x y) ^ 2 * ∫ z, f z ^ 2 ∂μ := by rw [hA]; ring
    have h1 : 0 ≤ C ^ 2 * Cg * L ^ m * (L * dist x y) ^ 2 * ∫ z, f z ^ 2 ∂μ := by positivity
    have h2 : 0 ≤ 4 * C1 * L ^ m * (L * dist x y) ^ 2 * ∫ z, f z ^ 2 ∂μ := by positivity
    rcases le_or_gt (dist x y) (1 / L) with hxy | hxy
    · have i : ∀ a, Integrable (fun w ↦ S.kernel β (2 * L) a w * f w) μ := fun a ↦
        integrable_of_continuous_compact ((S.continuous_kernel_right _ _ a).mul hfc)
      set D : M → ℝ := fun w ↦ S.kernel β (2 * L) x w - S.kernel β (2 * L) y w with hD
      have hDc : Continuous D :=
        (S.continuous_kernel_right _ _ x).sub (S.continuous_kernel_right _ _ y)
      have hfxy : f x - f y = ∫ w, D w * f w ∂μ := by
        rw [S.transform_two_mul hβ hL0 hf x, S.transform_two_mul hβ hL0 hf y,
          ← integral_sub (i x) (i y)]
        simp only [hD, sub_mul]
      have hD2 : ∫ w, D w ^ 2 ∂μ ≤ (C * (L * dist x y)) ^ 2 * (L ^ m * Cg) := by
        have hcont :=
        continuous_decay_dist hL0.le (L ^ m) (m + 1) (continuous_const (y := x)) continuous_id
        have hle : ∀ w, D w ^ 2 ≤ (C * (L * dist x y)) ^ 2 *
            (L ^ m * (L ^ m / (1 + L * dist x w) ^ (m + 1))) := by
          intro w
          have hw : 0 ≤ L * dist x w := mul_nonneg hL0.le dist_nonneg
          set g := L ^ m / (1 + L * dist x w) ^ (m + 1)
          have : 0 ≤ g := by positivity
          have hgL : g ≤ L ^ m :=
            div_le_self (by positivity) (one_le_pow₀ (by linarith))
          have hDw : |D w| ≤ C * (L * dist x y) * g := (hB L hL x w).2 y hxy
          calc D w ^ 2 = |D w| ^ 2 := (sq_abs _).symm
            _ ≤ (C * (L * dist x y) * g) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hDw 2
            _ = (C * (L * dist x y)) ^ 2 * (g * g) := by ring
            _ ≤ (C * (L * dist x y)) ^ 2 * (L ^ m * g) := by gcongr
        refine (integral_mono (integrable_of_continuous_compact (hDc.pow 2))
          (integrable_of_continuous_compact (by fun_prop)) hle).trans ?_
        rw [integral_const_mul, integral_const_mul]
        have := (hg L hL x).1
        gcongr
      have h3 : (f x - f y) ^ 2 ≤ (C * (L * dist x y)) ^ 2 * (L ^ m * Cg) * ∫ z, f z ^ 2 ∂μ := by
        rw [hfxy]
        exact (sq_integral_mul_le_of_continuous hDc hfc).trans
          (mul_le_mul_of_nonneg_right hD2 hI)
      linear_combination h3 + h2 + e
    · have h3 : 1 ≤ (L * dist x y) ^ 2 := by
        rw [div_lt_iff₀ hL0] at hxy
        exact one_le_pow₀ (by linarith)
      have h4 : (f x - f y) ^ 2 ≤ 4 * C1 * L ^ m * 1 * ∫ z, f z ^ 2 ∂μ := by
        have := hsq L hL f hf x
        have := hsq L hL f hf y
        nlinarith [sq_nonneg (f x + f y)]
      have h5 : 4 * C1 * L ^ m * 1 * (∫ z, f z ^ 2 ∂μ)
          ≤ 4 * C1 * L ^ m * (L * dist x y) ^ 2 * ∫ z, f z ^ 2 ∂μ := by gcongr
      linear_combination h4 + h5 + h1 + e
  refine key.trans ?_
  have h6 : A * L ^ m ≤ A / c * finrank ℝ (S.E L) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_assoc, mul_comm (L ^ m)]
    exact mul_le_mul_of_nonneg_left (hk L hL).1 hA0.le
  gcongr

omit [Nonempty M] in
/-- `|f(z)|² ≤ C ∫ L^m (1 + L d(z, w))^{-N} |f(w)|² dμ(w)` for `f ∈ E_L` and `N > m`. -/
theorem exists_sq_le_integral_decay (h : S.IsLocalized m) {N : ℕ} (hN : m < N) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ f ∈ S.E L, ∀ z : M,
      f z ^ 2 ≤ C * ∫ w, L ^ m / (1 + L * dist z w) ^ N * f w ^ 2 ∂μ := by
  obtain ⟨β, hβ, C, hC, hB⟩ := h.exists_kernel_bounds N
  obtain ⟨Cg, hCg, hg⟩ := h.exists_int_decay hN
  refine ⟨C ^ 2 * Cg, by positivity, fun L hL f hf z ↦ ?_⟩
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  have hfc := S.continuous_of_mem_E hf
  set g : M → ℝ := fun w ↦ L ^ m / (1 + L * dist z w) ^ N
  have hgc : Continuous g :=
    continuous_decay_dist hL0.le (L ^ m) N (continuous_const (y := z)) continuous_id
  have hg0 : ∀ w, 0 ≤ g w := fun w ↦ by
    have : 0 ≤ L * dist z w := mul_nonneg hL0.le dist_nonneg
    positivity
  have h1 : |f z| ≤ C * ∫ w, g w * |f w| ∂μ := by
    rw [S.transform_two_mul hβ hL0 hf z, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (g := fun w ↦ C * (g w * |f w|))
      (integrable_of_continuous_compact (by fun_prop)) (ae_of_all _ fun w ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hB L hL z w).1 (abs_nonneg _)
  have h2 := sq_integral_weight_mul_le (ν := μ) hgc hfc.abs hg0
  simp only [sq_abs] at h2
  have h3 : 0 ≤ ∫ w, g w * f w ^ 2 ∂μ :=
    integral_nonneg fun w ↦ mul_nonneg (hg0 w) (sq_nonneg _)
  calc f z ^ 2 = |f z| ^ 2 := (sq_abs _).symm
    _ ≤ (C * ∫ w, g w * |f w| ∂μ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = C ^ 2 * (∫ w, g w * |f w| ∂μ) ^ 2 := by ring
    _ ≤ C ^ 2 * (Cg * ∫ w, g w * f w ^ 2 ∂μ) := by
        gcongr
        exact h2.trans (mul_le_mul_of_nonneg_right (hg L hL z).1 h3)
    _ = C ^ 2 * Cg * ∫ w, g w * f w ^ 2 ∂μ := by ring

omit [Nonempty M] in
/-- The oscillation of `f ∈ E_L` between two points at distance at most `δ/L`. -/
private theorem exists_sq_osc_le (h : S.IsLocalized m) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ f ∈ S.E L, ∀ δ : ℝ, δ ≤ 1 → ∀ x y : M,
      dist x y ≤ δ / L →
      (f x - f y) ^ 2 ≤ C * δ ^ 2 * ∫ w, L ^ m / (1 + L * dist x w) ^ (m + 1) * f w ^ 2 ∂μ := by
  obtain ⟨β, hβ, C, hC, hB⟩ := h.exists_kernel_bounds (m + 1)
  obtain ⟨Cg, hCg, hg⟩ := h.exists_int_decay (Nat.lt_succ_self m)
  refine ⟨C ^ 2 * Cg, by positivity, fun L hL f hf δ hδ1 x y hxy ↦ ?_⟩
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  have hfc := S.continuous_of_mem_E hf
  set g : M → ℝ := fun w ↦ L ^ m / (1 + L * dist x w) ^ (m + 1) with hgdef
  have hgc : Continuous g :=
        continuous_decay_dist hL0.le (L ^ m) (m + 1) (continuous_const (y := x)) continuous_id
  have hg0 : ∀ w, 0 ≤ g w := fun w ↦ by
    have : 0 ≤ L * dist x w := mul_nonneg hL0.le dist_nonneg
    positivity
  have hxy1 : dist x y ≤ 1 / L := hxy.trans (by gcongr)
  have hLd : L * dist x y ≤ δ := by
    rw [le_div_iff₀ hL0] at hxy
    linarith
  have : 0 ≤ δ := (mul_nonneg hL0.le dist_nonneg).trans hLd
  have i : ∀ a, Integrable (fun w ↦ S.kernel β (2 * L) a w * f w) μ := fun a ↦
    integrable_of_continuous_compact ((S.continuous_kernel_right _ _ a).mul hfc)
  have h1 : |f x - f y| ≤ C * δ * ∫ w, g w * |f w| ∂μ := by
    rw [S.transform_two_mul hβ hL0 hf x, S.transform_two_mul hβ hL0 hf y,
      ← integral_sub (i x) (i y), ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (g := fun w ↦ C * δ * (g w * |f w|))
      (integrable_of_continuous_compact (by fun_prop)) (ae_of_all _ fun w ↦ ?_)
    rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (((hB L hL x w).2 y hxy1).trans ?_) (abs_nonneg _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLd hC.le) (hg0 w)
  have h2 := sq_integral_weight_mul_le (ν := μ) hgc hfc.abs hg0
  simp only [sq_abs] at h2
  have h3 : 0 ≤ ∫ w, g w * f w ^ 2 ∂μ :=
    integral_nonneg fun w ↦ mul_nonneg (hg0 w) (sq_nonneg _)
  calc (f x - f y) ^ 2 = |f x - f y| ^ 2 := (sq_abs _).symm
    _ ≤ (C * δ * ∫ w, g w * |f w| ∂μ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = C ^ 2 * δ ^ 2 * (∫ w, g w * |f w| ∂μ) ^ 2 := by ring
    _ ≤ C ^ 2 * δ ^ 2 * (Cg * ∫ w, g w * f w ^ 2 ∂μ) := by
        gcongr
        exact h2.trans (mul_le_mul_of_nonneg_right (hg L hL x).1 h3)
    _ = C ^ 2 * Cg * δ ^ 2 * ∫ w, g w * f w ^ 2 ∂μ := by ring

/-- Summing the local estimates over points separated by `s/L`. -/
private theorem exists_sum_integral_decay_le (h : S.IsLocalized m) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ (n : ℕ) (x : Fin n → M),
      (∀ i j, i ≠ j → s / L ≤ dist (x i) (x j)) → ∀ f ∈ S.E L,
        (1 / (finrank ℝ (S.E L) : ℝ)) *
          ∑ j, ∫ w, L ^ m / (1 + L * dist (x j) w) ^ (m + 1) * f w ^ 2 ∂μ
          ≤ C * ∫ y, f y ^ 2 ∂μ := by
  obtain ⟨Cs, hCs, hsum⟩ := h.exists_sum_decay_le (Nat.lt_succ_self m) hs
  obtain ⟨c, Ck, hc, -, hk⟩ := h.exists_finrank_bounds
  refine ⟨Cs / c, by positivity, fun L hL n x hsep f hf ↦ ?_⟩
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  have hfc := S.continuous_of_mem_E hf
  have hI : 0 ≤ ∫ y, f y ^ 2 ∂μ := integral_nonneg fun y ↦ sq_nonneg _
  have hkpos : 0 < (finrank ℝ (S.E L) : ℝ) :=
    lt_of_lt_of_le (mul_pos hc (pow_pos hL0 m)) (hk L hL).1
  have i : ∀ j, Integrable (fun w ↦ L ^ m / (1 + L * dist (x j) w) ^ (m + 1) * f w ^ 2) μ :=
    fun j ↦ integrable_of_continuous_compact
      ((continuous_decay_dist hL0.le (L ^ m) (m + 1) (continuous_const (y := x j))
        continuous_id).mul (hfc.pow 2))
  have h1 : ∑ j, ∫ w, L ^ m / (1 + L * dist (x j) w) ^ (m + 1) * f w ^ 2 ∂μ
      ≤ Cs * L ^ m * ∫ y, f y ^ 2 ∂μ := by
    rw [← integral_finsetSum _ (fun j _ ↦ i j), ← integral_const_mul]
    refine integral_mono (integrable_finsetSum _ fun j _ ↦ i j)
      (integrable_of_continuous_compact (by fun_prop)) fun w ↦ ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h2 := hsum L hL n x hsep 0 le_rfl w
    rw [Finset.filter_true_of_mem (fun j _ ↦ by simp), add_zero, one_pow, div_one] at h2
    calc ∑ j, L ^ m / (1 + L * dist (x j) w) ^ (m + 1)
        = L ^ m * ∑ j, 1 / (1 + L * dist (x j) w) ^ (m + 1) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_one_div]
      _ ≤ L ^ m * Cs := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Cs * L ^ m := mul_comm _ _
  rw [one_div_mul_eq_div, div_le_iff₀ hkpos]
  refine h1.trans ?_
  have h3 : Cs * L ^ m ≤ Cs / c * finrank ℝ (S.E L) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_assoc, mul_comm (L ^ m)]
    exact mul_le_mul_of_nonneg_left (hk L hL).1 hCs.le
  calc Cs * L ^ m * ∫ y, f y ^ 2 ∂μ ≤ Cs / c * finrank ℝ (S.E L) * ∫ y, f y ^ 2 ∂μ :=
        mul_le_mul_of_nonneg_right h3 hI
    _ = Cs / c * (∫ y, f y ^ 2 ∂μ) * finrank ℝ (S.E L) := by ring

/-- Sums of the oscillation over separated points: if `d(z_j, z'_j) ≤ δ/L`, `δ ≤ 1`, and the `z_j`
are separated by `s/L`, then `(1/k_L) ∑ |f(z_j) - f(z'_j)|² ≤ C δ² ‖f‖₂²`, with `C` depending on
`s`. -/
theorem exists_sum_osc_le (h : S.IsLocalized m) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ (n : ℕ) (x x' : Fin n → M),
      (∀ i j, i ≠ j → s / L ≤ dist (x i) (x j)) → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        (∀ j, dist (x j) (x' j) ≤ δ / L) →
        ∀ f ∈ S.E L, (1 / (finrank ℝ (S.E L) : ℝ)) * ∑ j,
          (f (x j) - f (x' j)) ^ 2 ≤ C * δ ^ 2 * ∫ y, f y ^ 2 ∂μ := by
  obtain ⟨C1, hC1, hosc⟩ := h.exists_sq_osc_le
  obtain ⟨C2, hC2, hsum⟩ := h.exists_sum_integral_decay_le hs
  refine ⟨C1 * C2, by positivity, fun L hL n x x' hsep δ _ hδ1 hxx' f hf ↦ ?_⟩
  have h1 := Finset.sum_le_sum (s := Finset.univ)
    fun j _ ↦ hosc L hL f hf δ hδ1 (x j) (x' j) (hxx' j)
  rw [← Finset.mul_sum] at h1
  have hk : 0 ≤ 1 / (finrank ℝ (S.E L) : ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_left h1 hk).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (hsum L hL n x hsep f hf) (by positivity)).trans_eq ?_
  ring

omit [Nonempty M] in
/-- The integral version, with a constant that depends only on `S`: if `p` moves the points less
than `δ/L`, then `∫ |f - f ∘ p|² ≤ C δ² ‖f‖₂²`. -/
theorem exists_integral_osc_le (h : S.IsLocalized m) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ p : M → M, Measurable p → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      (∀ x, dist x (p x) ≤ δ / L) → ∀ f ∈ S.E L,
        ∫ x, (f x - f (p x)) ^ 2 ∂μ ≤ C * δ ^ 2 * ∫ y, f y ^ 2 ∂μ := by
  obtain ⟨C1, hC1, hosc⟩ := h.exists_sq_osc_le
  obtain ⟨Cg, hCg, hg⟩ := h.exists_int_decay (Nat.lt_succ_self m)
  refine ⟨C1 * Cg, by positivity, fun L hL p _ δ _ hδ1 hp f hf ↦ ?_⟩
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  have hfc := S.continuous_of_mem_E hf
  set F : M → M → ℝ := fun x w ↦ L ^ m / (1 + L * dist x w) ^ (m + 1) * f w ^ 2 with hF
  have hFc : Continuous (Function.uncurry F) := by
    exact (continuous_decay_dist hL0.le (L ^ m) (m + 1) continuous_fst continuous_snd).mul
      ((hfc.comp continuous_snd).pow 2)
  have hFi : Integrable (Function.uncurry F) (μ.prod μ) := integrable_of_continuous_compact hFc
  have h1 : ∫ x, (f x - f (p x)) ^ 2 ∂μ ≤ ∫ x, C1 * δ ^ 2 * ∫ w, F x w ∂μ ∂μ :=
    integral_mono_of_nonneg (ae_of_all _ fun x ↦ sq_nonneg _)
      (hFi.integral_prod_left.const_mul _)
      (ae_of_all _ fun x ↦ hosc L hL f hf δ hδ1 x (p x) (hp x))
  have h2 : ∫ x, ∫ w, F x w ∂μ ∂μ ≤ Cg * ∫ y, f y ^ 2 ∂μ := by
    rw [integral_integral_swap hFi, ← integral_const_mul]
    refine integral_mono hFi.integral_prod_right
      (integrable_of_continuous_compact (by fun_prop)) fun w ↦ ?_
    simp only [hF]
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hg L hL w).2 (sq_nonneg _)
  rw [integral_const_mul] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_)
  ring

/-- The upper inequality for separated points, with a constant that depends only on the separation.
-/
theorem exists_sum_sq_le (h : S.IsLocalized m) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ (n : ℕ) (x : Fin n → M), (∀ i j, i ≠ j →
      s / L ≤ dist (x i) (x j)) →
      ∀ f ∈ S.E L, (1 / (finrank ℝ (S.E L) : ℝ)) * ∑ j, f (x j) ^ 2 ≤ C * ∫ y, f y ^ 2 ∂μ := by
  obtain ⟨C1, hC1, hsq⟩ := h.exists_sq_le_integral_decay (Nat.lt_succ_self m)
  obtain ⟨C2, hC2, hsum⟩ := h.exists_sum_integral_decay_le hs
  refine ⟨C1 * C2, by positivity, fun L hL n x hsep f hf ↦ ?_⟩
  have h1 := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hsq L hL f hf (x j)
  rw [← Finset.mul_sum] at h1
  have hk : 0 ≤ 1 / (finrank ℝ (S.E L) : ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_left h1 hk).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (hsum L hL n x hsep f hf) hC1.le).trans_eq ?_
  ring

/-- If (5) holds, the balls of a certain radius `δ/L` contain at most `N` points. -/
theorem exists_card_ball_le_of_plancherelPolya (h : S.IsLocalized m) {Z : TriangularFamily M}
    (hZ : PlancherelPolya μ S.E Z) :
    ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ L : ℝ, 1 ≤ L →
      ∀ w : M, Nat.card {j // Z.pt L j ∈ Metric.ball w (δ / L)} ≤ N := by
  classical
  obtain ⟨CZ, hCZ, hZ⟩ := hZ
  obtain ⟨β, hβ⟩ := exists_isCutoff (ε := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨c1, hc1, hdiag⟩ := h.exists_le_kernel_diag
  obtain ⟨C, hC, hlip⟩ := h.kernel_lipschitz β hβ.toIsMultiplier 0
  obtain ⟨c2, C2, _, hC2, hK⟩ := h.exists_diag_bounds
  obtain ⟨c, C3, hc, _, hk⟩ := h.exists_finrank_bounds
  set δ : ℝ := min 1 (c1 / (2 * C))
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  refine ⟨⌈C3 * CZ * C2 / (c1 / 2) ^ 2⌉₊, δ, hδ0, fun L hL w ↦ ?_⟩
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  have hLm : 0 < L ^ m := pow_pos hL0 m
  have hkpos : 0 < (finrank ℝ (S.E L) : ℝ) := lt_of_lt_of_le (mul_pos hc hLm) (hk L hL).1
  set f : M → ℝ := S.kernel β L w with hf
  have hfE : f ∈ S.E L := S.kernel_mem_E β L w
  have hlow : ∀ z ∈ Metric.ball w (δ / L), c1 / 2 * L ^ m ≤ f z := by
    intro z hz
    rw [Metric.mem_ball] at hz
    have h1 : dist z w ≤ 1 / L := hz.le.trans (by gcongr; exact min_le_left _ _)
    have h2 := hlip L hL z w w h1
    rw [pow_zero, div_one] at h2
    have h3 : L * dist z w ≤ c1 / (2 * C) := by
      have h4 : L * dist z w ≤ δ := by
        rw [lt_div_iff₀ hL0] at hz
        linarith
      exact h4.trans (min_le_right _ _)
    have h5 : C * L ^ m * (L * dist z w) ≤ c1 / 2 * L ^ m := by
      refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
      field_simp
    have h6 := (abs_le.1 (h2.trans h5)).1
    have h7 := hdiag β hβ L hL w
    have h8 : f z = S.kernel β L z w := S.kernel_comm β L w z
    linarith
  have hint : ∫ y, f y ^ 2 ∂μ ≤ C2 * L ^ m := by
    rw [hf, S.integral_kernel_sq]
    exact (S.kernel_le_K hβ.sq w).trans (hK L hL w).2
  set T : Finset (Fin (Z.card L)) :=
    Finset.univ.filter fun j ↦ Z.pt L j ∈ Metric.ball w (δ / L)
  have hcard : Nat.card {j // Z.pt L j ∈ Metric.ball w (δ / L)} = T.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard]
  have h9 : (T.card : ℝ) * (c1 / 2 * L ^ m) ^ 2 ≤ ∑ j, f (Z.pt L j) ^ 2 := by
    rw [← nsmul_eq_mul]
    refine (Finset.card_nsmul_le_sum T (fun j ↦ f (Z.pt L j) ^ 2) _ fun j hj ↦ ?_).trans
      (Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg _)
    exact pow_le_pow_left₀ (by positivity) (hlow _ (Finset.mem_filter.1 hj).2) 2
  have h10 := hZ L hL f hfE
  rw [one_div_mul_eq_div, div_le_iff₀ hkpos] at h10
  have h11 : (T.card : ℝ) * (c1 / 2) ^ 2 * (L ^ m) ^ 2 ≤ C3 * CZ * C2 * (L ^ m) ^ 2 := by
    calc (T.card : ℝ) * (c1 / 2) ^ 2 * (L ^ m) ^ 2 = T.card * (c1 / 2 * L ^ m) ^ 2 := by ring
      _ ≤ CZ * (∫ y, f y ^ 2 ∂μ) * finrank ℝ (S.E L) := h9.trans h10
      _ ≤ CZ * (C2 * L ^ m) * (C3 * L ^ m) := by
          gcongr
          exact (hk L hL).2
      _ = C3 * CZ * C2 * (L ^ m) ^ 2 := by ring
  have h12 : (T.card : ℝ) ≤ C3 * CZ * C2 / (c1 / 2) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    exact le_of_mul_le_mul_right h11 (by positivity)
  exact_mod_cast h12.trans (Nat.le_ceil _)

/-- `exists_sum_osc_le` for a family that is coloured with `K` colours such that the points of each
colour are separated by `s/L`. -/
theorem exists_sum_osc_le_colour (h : S.IsLocalized m) {s : ℝ} (hs : 0 < s) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ (n : ℕ) (x x' : Fin n → M) (col : Fin n → Fin K),
      (∀ i j, i ≠ j → col i = col j → s / L ≤ dist (x i) (x j)) → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        (∀ j, dist (x j) (x' j) ≤ δ / L) →
        ∀ f ∈ S.E L, (1 / (finrank ℝ (S.E L) : ℝ)) * ∑ j,
          (f (x j) - f (x' j)) ^ 2 ≤ C * δ ^ 2 * ∫ y, f y ^ 2 ∂μ := by
  obtain ⟨C, hC, hosc⟩ := h.exists_sum_osc_le hs
  refine ⟨K * C + 1, by positivity, fun L hL n x x' col hsep δ hδ0 hδ1 hxx' f hf ↦ ?_⟩
  have hI : 0 ≤ ∫ y, f y ^ 2 ∂μ := integral_nonneg fun y ↦ sq_nonneg _
  have h1 := mul_sum_le_of_colouring col (fun j ↦ (f (x j) - f (x' j)) ^ 2)
    (1 / (finrank ℝ (S.E L) : ℝ)) (C * δ ^ 2 * ∫ y, f y ^ 2 ∂μ) fun c _ e he hc ↦
      hosc L hL _ (fun i ↦ x (e i)) (fun i ↦ x' (e i))
        (fun i j hij ↦ hsep _ _ (he.ne hij) ((hc i).trans (hc j).symm)) δ hδ0 hδ1
        (fun i ↦ hxx' _) f hf
  refine h1.trans ?_
  have h3 : 0 ≤ δ ^ 2 * ∫ y, f y ^ 2 ∂μ := mul_nonneg (sq_nonneg _) hI
  linear_combination h3

/-- **Theorem 3** (Plancherel–Pólya). -/
theorem theorem3 (h : S.IsLocalized m) (Z : TriangularFamily M) :
    Z.FiniteUnionSeparated ↔ PlancherelPolya μ S.E Z := by
  constructor
  · rintro ⟨N, s, hs, hcol⟩
    obtain ⟨C, hC, hsum⟩ := h.exists_sum_sq_le hs
    refine ⟨N * C + 1, by positivity, fun L hL f hf ↦ ?_⟩
    obtain ⟨col, hsep⟩ := hcol L hL
    have hI : 0 ≤ ∫ y, f y ^ 2 ∂μ := integral_nonneg fun y ↦ sq_nonneg _
    refine (mul_sum_le_of_colouring col (fun j ↦ f (Z.pt L j) ^ 2) _ (C * ∫ y, f y ^ 2 ∂μ)
      fun c _ e he hc ↦ hsum L hL _ (fun i ↦ Z.pt L (e i))
        (fun i j hij ↦ hsep _ _ (he.ne hij) ((hc i).trans (hc j).symm)) f hf).trans ?_
    linear_combination hI
  · classical
    intro hZ
    obtain ⟨N, δ, hδ, hball⟩ := h.exists_card_ball_le_of_plancherelPolya hZ
    refine ⟨N + 1, δ, hδ, fun L hL ↦ ?_⟩
    obtain ⟨col, hcol⟩ := exists_colouring (N := N) (Z.card L)
      (fun i j ↦ dist (Z.pt L i) (Z.pt L j) < δ / L)
      (fun i j hij ↦ by rwa [dist_comm]) (fun j ↦ by
        have h1 := hball L hL (Z.pt L j)
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
        simpa only [Metric.mem_ball] using h1)
    exact ⟨col, fun i j hij heq ↦ not_lt.1 fun hlt ↦ hcol i j hij hlt heq⟩

end SpectralSystem.IsLocalized

end BL
