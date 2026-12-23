/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.PlancherelPolya

/-!
# Interpolating families

Section 3.1: stable interpolation (Lemma 2), interpolating families are uniformly separated
(Proposition 1), stability under small perturbations (Theorem 4) and very sparse families are
interpolating (Proposition 2).

## Implementation notes

In Lemma 2 the closed graph theorem of the paper is replaced by its elementary proof: a sequence of
worst data. The interpolants of least norm are the ones orthogonal, for `∫ f g`, to the functions of
`E_L` that vanish on the points.

NOTEBOOK (A.1): in Proposition 2 the paper uses the Bochner–Riesz kernel `S_L^N` with `N + 1 > m`
and the estimate (1), which is false for `N > m`. We use the kernel of a smooth cut-off.

Proposition 2 uses the Schur test (`sum_sq_le_of_schur`) for the matrix of the normalized kernels
and bounds the norm of the interpolant in `integral_sq_sum_kernel_le`.
-/

@[expose] public section

open MeasureTheory Module Filter
open scoped ContDiff ENNReal Topology

namespace BL

section

variable {M : Type*} [MeasurableSpace M] {μ : Measure M} {E : ℝ → Submodule ℝ (M → ℝ)}

/-- A family is interpolating if at each `L ≥ 1` every sequence has an interpolant, with a norm that
is controlled uniformly in `L`. -/
theorem isInterpolating_of_uniform {Z : TriangularFamily M}
    (hcard : ∀ L : ℝ, 1 ≤ L → Z.card L ≤ finrank ℝ (E L)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ L : ℝ, 1 ≤ L → ∀ c : Fin (Z.card L) → ℝ, ∃ f ∈ E L, (∀ j, f (Z.pt L j) = c j) ∧
      ∫ x, f x ^ 2 ∂μ ≤ C / (finrank ℝ (E L) : ℝ) * ∑ j, c j ^ 2) :
    IsInterpolating μ E Z := by
  refine ⟨hcard, fun c ⟨B, hB⟩ ↦ ?_⟩
  have h' : ∀ L : ℝ, ∃ f : M → ℝ, 1 ≤ L → f ∈ E L ∧ (∀ j, f (Z.pt L j) = c L j) ∧
      ∫ x, f x ^ 2 ∂μ ≤ C * B := by
    intro L
    by_cases hL : 1 ≤ L
    · obtain ⟨f, hf, hfc, hfi⟩ := h L hL (c L)
      refine ⟨f, fun _ ↦ ⟨hf, hfc, hfi.trans ?_⟩⟩
      refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_left (hB L hL) hC)
      ring
    · exact ⟨0, fun h ↦ absurd h hL⟩
  choose f hf using h'
  exact ⟨f, fun L hL ↦ (hf L hL).1, ⟨C * B, fun L hL ↦ (hf L hL).2.2⟩,
    fun L hL ↦ (hf L hL).2.1⟩

/-- Interpolation is possible at each `L`, with a constant that depends on `L`. -/
private theorem IsInterpolating.exists_bound_at
    (hint : ∀ L, ∀ f ∈ E L, ∀ g ∈ E L, Integrable (fun x ↦ f x * g x) μ)
    {Z : TriangularFamily M} (hZ : IsInterpolating μ E Z) (L : ℝ) (hL : 1 ≤ L) :
    ∃ D : ℝ, ∀ c : Fin (Z.card L) → ℝ, ∃ f ∈ E L,
      (∀ j, f (Z.pt L j) = c j) ∧ ∫ x, f x ^ 2 ∂μ ≤ D * ∑ j, c j ^ 2 := by
  -- interpolation is possible at each `L`
  have hsurj : ∀ L : ℝ, 1 ≤ L → ∀ c : Fin (Z.card L) → ℝ, ∃ f ∈ E L,
      ∀ j, f (Z.pt L j) = c j := by
    intro L hL c
    set c' : (L' : ℝ) → Fin (Z.card L') → ℝ := Function.update (fun _ _ ↦ 0) L c with hc'
    obtain ⟨f, hf, -, hfc⟩ := hZ.2 c' ⟨max 0 ((1 / (finrank ℝ (E L) : ℝ)) * ∑ j, c j ^ 2),
      fun L' _ ↦ by
        by_cases h : L' = L
        · subst h
          simp [hc']
        · simp [hc', Function.update_of_ne h]⟩
    exact ⟨f L, hf L hL, fun j ↦ by rw [hfc L hL j, hc', Function.update_self]⟩
  let ev : E L →ₗ[ℝ] (Fin (Z.card L) → ℝ) :=
    LinearMap.pi fun j ↦ (LinearMap.proj (Z.pt L j)).comp (E L).subtype
  have hev : LinearMap.range ev = ⊤ := by
    refine LinearMap.range_eq_top.2 fun c ↦ ?_
    obtain ⟨f, hf, hfc⟩ := hsurj L hL c
    exact ⟨⟨f, hf⟩, funext hfc⟩
  obtain ⟨P, hP⟩ := ev.exists_rightInverse_of_surjective hev
  set u : Fin (Z.card L) → M → ℝ := fun j ↦ (P (Pi.single j 1) : M → ℝ) with hu
  refine ⟨∑ j, ∫ x, u j x ^ 2 ∂μ, fun c ↦ ⟨P c, (P c).property, fun j ↦ ?_, ?_⟩⟩
  · exact congrFun (LinearMap.congr_fun hP c) j
  have hPc : ∀ x, (P c : M → ℝ) x = ∑ j, c j * u j x := by
    intro x
    conv_lhs => rw [pi_eq_sum_univ' c]
    simp [hu, map_sum]
  have hint2 : ∀ j, Integrable (fun x ↦ u j x ^ 2) μ := fun j ↦ by
    simpa only [sq] using hint L (u j)
      (P (Pi.single j 1)).property (u j) (P (Pi.single j 1)).property
  rw [mul_comm, ← integral_finsetSum _ (fun j _ ↦ hint2 j), ← integral_const_mul]
  refine integral_mono ?_ ((integrable_finsetSum _ fun j _ ↦ hint2 j).const_mul _) fun x ↦ ?_
  · simpa only [sq] using hint L _ (P c).property _ (P c).property
  · rw [hPc]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- **Lemma 2.** Interpolation can be done with control of the norm, uniformly in `L`. -/
theorem IsInterpolating.lemma2
    (hint : ∀ L, ∀ f ∈ E L, ∀ g ∈ E L, Integrable (fun x ↦ f x * g x) μ)
    {Z : TriangularFamily M} (hZ : IsInterpolating μ E Z) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ c : Fin (Z.card L) → ℝ,
      ∃ f ∈ E L, (∀ j, f (Z.pt L j) = c j) ∧
      ∫ x, f x ^ 2 ∂μ ≤ C / (finrank ℝ (E L) : ℝ) * ∑ j, f (Z.pt L j) ^ 2 := by
  have hL_bound := hZ.exists_bound_at hint
  by_contra hcon
  push Not at hcon
  have hbad : ∀ n : ℕ, ∃ L : ℝ, 1 ≤ L ∧ ∃ d : Fin (Z.card L) → ℝ,
      (1 / (finrank ℝ (E L) : ℝ)) * ∑ j, d j ^ 2 ≤ 1 ∧
      ∀ f ∈ E L, (∀ j, f (Z.pt L j) = d j) → (n : ℝ) < ∫ x, f x ^ 2 ∂μ := by
    intro n
    obtain ⟨L, hL, c, hc⟩ := hcon (n + 1) (by positivity)
    set k : ℝ := (finrank ℝ (E L) : ℝ) with hk
    have hbig : ∀ f ∈ E L, (∀ j, f (Z.pt L j) = c j) →
        (n + 1) / k * ∑ j, c j ^ 2 < ∫ x, f x ^ 2 ∂μ := by
      intro f hf hfc
      have := hc f hf hfc
      simpa only [hfc] using this
    have hk0 : 0 < k := by
      refine lt_of_le_of_ne (Nat.cast_nonneg _) fun hk0 ↦ ?_
      have h0 : finrank ℝ (E L) = 0 := by
        rw [hk] at hk0
        exact_mod_cast hk0.symm
      have hm : Z.card L = 0 := Nat.le_zero.1 (h0 ▸ hZ.1 L hL)
      have : IsEmpty (Fin (Z.card L)) := by rw [hm]; infer_instance
      have := hbig 0 (zero_mem _) fun j ↦ isEmptyElim j
      simp [← hk0] at this
    have hS : 0 < ∑ j, c j ^ 2 := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ sq_nonneg _) fun hS ↦ ?_
      have hc0 : ∀ j, c j = 0 := fun j ↦ by
        have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (c j)).1 hS.symm j
          (Finset.mem_univ j)
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      have := hbig 0 (zero_mem _) fun j ↦ (hc0 j).symm
      rw [← hS] at this
      simp at this
    set t : ℝ := Real.sqrt (k / ∑ j, c j ^ 2)
    have ht0 : 0 < t := Real.sqrt_pos.2 (div_pos hk0 hS)
    have ht2 : t ^ 2 = k / ∑ j, c j ^ 2 := Real.sq_sqrt (div_pos hk0 hS).le
    have hsum : ∑ j, (t * c j) ^ 2 = k := by
      simp only [mul_pow]
      rw [← Finset.mul_sum, ht2, div_mul_cancel₀ _ hS.ne']
    refine ⟨L, hL, fun j ↦ t * c j, ?_, fun f hf hfc ↦ ?_⟩
    · rw [hsum, one_div_mul_cancel hk0.ne']
    have h1 := hbig (t⁻¹ • f) (Submodule.smul_mem _ _ hf) fun j ↦ by
      simp [hfc j, ht0.ne']
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow] at h1
    rw [integral_const_mul, inv_pow, inv_mul_eq_div, lt_div_iff₀ (by positivity), ht2] at h1
    have h2 : (n + 1) / k * (∑ j, c j ^ 2) * (k / ∑ j, c j ^ 2) = n + 1 := by
      field_simp
    linarith
  choose Ln hLn d hd hbad' using hbad
  -- the sequence that takes the worst data at each `L`
  have hdata : ∀ L : ℝ, ∃ c : Fin (Z.card L) → ℝ,
      (1 / (finrank ℝ (E L) : ℝ)) * ∑ j, c j ^ 2 ≤ 1 ∧
      ∀ n, Ln n = L → ∃ n' : ℕ, n ≤ n' ∧
        ∀ f ∈ E L, (∀ j, f (Z.pt L j) = c j) → (n' : ℝ) < ∫ x, f x ^ 2 ∂μ := by
    intro L
    by_cases hex : ∃ n, Ln n = L
    swap
    · exact ⟨0, by simp, fun n hn ↦ absurd ⟨n, hn⟩ hex⟩
    have hfin : {n | Ln n = L}.Finite := by
      obtain ⟨n₀, hn₀⟩ := hex
      have hL : 1 ≤ L := hn₀ ▸ hLn n₀
      obtain ⟨D, hD⟩ := hL_bound L hL
      refine (Set.finite_Iio ⌈max D 0 * (finrank ℝ (E L) : ℝ)⌉₊).subset fun n hn ↦ ?_
      obtain rfl : Ln n = L := hn
      obtain ⟨f, hf, hfc, hfi⟩ := hD (d n)
      have h1 := hbad' n f hf hfc
      have h2 : ∑ j, d n j ^ 2 ≤ (finrank ℝ (E (Ln n)) : ℝ) := by
        rcases Nat.eq_zero_or_pos (finrank ℝ (E (Ln n))) with h0 | h0
        · have hm : Z.card (Ln n) = 0 := Nat.le_zero.1 (h0 ▸ hZ.1 _ hL)
          have : IsEmpty (Fin (Z.card (Ln n))) := by rw [hm]; infer_instance
          simp
        · have := hd n
          rwa [one_div_mul_eq_div, div_le_one (by exact_mod_cast h0)] at this
      have h3 : (n : ℝ) < max D 0 * (finrank ℝ (E (Ln n)) : ℝ) :=
        h1.trans_le (hfi.trans (mul_le_mul (le_max_left _ _) h2
          (Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (le_max_right _ _)))
      exact Nat.lt_ceil.2 h3
    obtain ⟨n', hn', hmax⟩ := Set.exists_max_image _ id hfin hex
    obtain rfl : Ln n' = L := hn'
    exact ⟨d n', hd n', fun n hn ↦ ⟨n', hmax n hn, hbad' n'⟩⟩
  choose c hc1 hc2 using hdata
  obtain ⟨f, hf, ⟨B, hB⟩, hfc⟩ := hZ.2 c ⟨1, fun L _ ↦ hc1 L⟩
  obtain ⟨n, hn⟩ := exists_nat_gt B
  obtain ⟨n', hnn', h1⟩ := hc2 (Ln n) n rfl
  have h2 := h1 (f (Ln n)) (hf _ (hLn n)) (hfc _ (hLn n))
  have h3 : (n : ℝ) ≤ n' := by exact_mod_cast hnn'
  have h4 := hB (Ln n) (hLn n)
  linarith

end

/-- A linear map with `∑ c² ≤ C ∑ (T c)²` is injective. -/
private theorem injective_of_sum_sq_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) {C : ℝ} (h : ∀ c, ∑ j, c j ^ 2 ≤ C * ∑ j, T c j ^ 2) :
    Function.Injective T := by
  refine (injective_iff_map_eq_zero _).2 fun c hc ↦ funext fun j ↦ ?_
  have h1 := h c
  simp only [hc, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, mul_zero] at h1
  have h2 : ∑ j, c j ^ 2 = 0 := le_antisymm h1 (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  exact pow_eq_zero_iff two_ne_zero |>.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).1 h2 j (Finset.mem_univ j))

/-- If `w = v + a v` with a matrix `a` whose rows and columns have `ℓ¹` norm at most `θ ≤ 1/2`, then
`‖v‖² ≤ 4 ‖w‖²`. -/
private theorem sum_sq_le_of_schur {ι : Type*} [Fintype ι] (a : ι → ι → ℝ) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ ≤ 1 / 2) (hrow : ∀ k, ∑ j, |a k j| ≤ θ) (hcol : ∀ j, ∑ k, |a k j| ≤ θ) (w v : ι → ℝ)
    (hw : ∀ k, w k = v k + ∑ j, a k j * v j) : ∑ j, v j ^ 2 ≤ 4 * ∑ j, w j ^ 2 := by
  let _ : MeasurableSpace ι := ⊤
  have e := (Fintype.equivFin ι).symm
  have h1 := integral_sq_sum_le (ν := Measure.count) (a := fun k j ↦ a k (e j)) (A := θ) (B := θ)
    (fun j ↦ Integrable.of_finite) hθ0
    (fun k ↦ (e.sum_comp fun j ↦ |a k j|).trans_le (hrow k))
    (fun j ↦ by
      rw [integral_fintype Integrable.of_finite]
      simpa [Measure.real] using hcol (e j)) (fun j ↦ v (e j))
  rw [integral_fintype Integrable.of_finite, e.sum_comp fun j ↦ v j ^ 2] at h1
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul] at h1
  have e2 : ∀ k, ∑ j, a k (e j) * v (e j) = ∑ j, a k j * v j := fun k ↦
    e.sum_comp fun j ↦ a k j * v j
  simp only [e2] at h1
  have hS : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have h2 : θ * θ ≤ 1 / 2 * (1 / 2) := mul_le_mul hθ hθ hθ0 (by norm_num)
  have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 hS)
  have h4 : ∑ j, v j ^ 2 ≤ 2 * ∑ k, (∑ j, a k j * v j) ^ 2 + 2 * ∑ j, w j ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [hw]
    nlinarith [sq_nonneg (v k + 2 * ∑ j, a k j * v j)]
  have : 0 ≤ ∑ j, w j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  linarith

namespace SpectralSystem.IsLocalized

variable {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M] [MeasurableSpace M]
  [BorelSpace M]
  {μ : Measure M} [IsFiniteMeasure μ] {S : SpectralSystem M μ} {m : ℕ}

/-- **Proposition 1.** Interpolating families are uniformly separated. -/
theorem proposition1 (h : S.IsLocalized m) {Z : TriangularFamily M} (hZ : IsInterpolating μ S.E Z) :
    Z.UniformlySeparated := by
  obtain ⟨C, hC, h2⟩ := hZ.lemma2 S.integrable_mul_of_mem_E
  obtain ⟨C', hC', hb⟩ := h.exists_bernstein_L2
  set s : ℝ := Real.sqrt (1 / (C' * C)) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  refine ⟨s, hs0, fun L hL j k hjk ↦ ?_⟩
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  obtain ⟨f, hf, hfc, hfi⟩ := h2 L hL (Pi.single j 1)
  have hkpos : 0 < (finrank ℝ (S.E L) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (Fin.pos j) (hZ.1 L hL)
  have hsum : ∑ i, f (Z.pt L i) ^ 2 = 1 := by
    simp only [hfc]
    rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi]) (by simp)]
    simp
  rw [hsum, mul_one] at hfi
  have h1 := hb L hL f hf (Z.pt L j) (Z.pt L k)
  rw [hfc j, hfc k, Pi.single_eq_same, Pi.single_eq_of_ne hjk.symm, sub_zero, one_pow] at h1
  have h3 : 1 ≤ C' * C * (L * dist (Z.pt L j) (Z.pt L k)) ^ 2 := by
    refine h1.trans ((mul_le_mul_of_nonneg_left hfi (by positivity)).trans_eq ?_)
    field_simp
  have h4 : s ^ 2 ≤ (L * dist (Z.pt L j) (Z.pt L k)) ^ 2 := by
    rw [hs, Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity), mul_comm]
    exact h3
  have h5 := le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hL0.le dist_nonneg) h4
  rw [div_le_iff₀ hL0, mul_comm]
  exact h5

omit [Nonempty M] in
/-- Interpolation with a linear operator of bounded norm (the interpolants of least norm). -/
theorem exists_linear_interpolation {Z : TriangularFamily M} (hZ : IsInterpolating μ S.E Z) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∃ P : (Fin (Z.card L) → ℝ) →ₗ[ℝ] S.E L,
      ∀ c, (∀ j, (P c : M → ℝ) (Z.pt L j) = c j) ∧
        ∫ x, (P c : M → ℝ) x ^ 2 ∂μ ≤ C / (finrank ℝ (S.E L) : ℝ) * ∑ j, c j ^ 2 := by
  obtain ⟨C, hC, h2⟩ := hZ.lemma2 S.integrable_mul_of_mem_E
  refine ⟨C, hC, fun L hL ↦ ?_⟩
  have i : ∀ f g : S.E L, Integrable (fun x ↦ (f : M → ℝ) x * (g : M → ℝ) x) μ :=
    fun f g ↦ S.integrable_mul_of_mem_E L f f.property g g.property
  let B : LinearMap.BilinForm ℝ (S.E L) :=
    LinearMap.mk₂ ℝ (fun f g ↦ ∫ x, (f : M → ℝ) x * (g : M → ℝ) x ∂μ)
      (fun f₁ f₂ g ↦ by
        simp only [Submodule.coe_add, Pi.add_apply, add_mul]
        exact integral_add (i f₁ g) (i f₂ g))
      (fun a f g ↦ by
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
        exact integral_const_mul _ _)
      (fun f g₁ g₂ ↦ by
        simp only [Submodule.coe_add, Pi.add_apply, mul_add]
        exact integral_add (i f g₁) (i f g₂))
      (fun a f g ↦ by
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ a]
        exact integral_const_mul _ _)
  have hB : ∀ f g : S.E L, B f g = ∫ x, (f : M → ℝ) x * (g : M → ℝ) x ∂μ := fun _ _ ↦ rfl
  have hsymm : ∀ f g : S.E L, B f g = B g f := fun f g ↦ by simp only [hB, mul_comm]
  have hdef : ∀ f : S.E L, B f f = 0 → f = 0 := fun f hf ↦
    Subtype.ext (S.eq_zero_of_integral_sq_nonpos f.property (by simp only [sq, ← hB, hf, le_refl]))
  let ev : S.E L →ₗ[ℝ] (Fin (Z.card L) → ℝ) :=
    LinearMap.pi fun j ↦ (LinearMap.proj (Z.pt L j)).comp (S.E L).subtype
  set W : Submodule ℝ (S.E L) := LinearMap.ker ev with hW
  set V : Submodule ℝ (S.E L) := B.orthogonal W
  have hcompl : IsCompl W V := by
    refine B.isCompl_orthogonal_of_restrict_nondegenerate (fun f g hfg ↦ by rwa [hsymm])
      ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · exact Subtype.ext (hdef w (hw w))
    · exact Subtype.ext (hdef w (hw w))
  let T : V →ₗ[ℝ] (Fin (Z.card L) → ℝ) := ev.comp V.subtype
  have hTinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    have : (v : S.E L) ∈ W ⊓ V := ⟨hv, v.property⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at this
    exact Subtype.ext this
  have hTsurj : Function.Surjective T := by
    intro c
    obtain ⟨f, hf, hfc, -⟩ := h2 L hL c
    obtain ⟨w, hw, v, hv, hwv⟩ := Submodule.mem_sup.1
      (hcompl.sup_eq_top ▸ Submodule.mem_top : (⟨f, hf⟩ : S.E L) ∈ W ⊔ V)
    refine ⟨⟨v, hv⟩, ?_⟩
    have h1 : ev ⟨f, hf⟩ = c := funext hfc
    rw [← hwv, map_add, LinearMap.mem_ker.1 hw, zero_add] at h1
    exact h1
  let e := LinearEquiv.ofBijective T ⟨hTinj, hTsurj⟩
  refine ⟨V.subtype.comp e.symm.toLinearMap, fun c ↦ ?_⟩
  have hev : ev (e.symm c : S.E L) = c := e.apply_symm_apply c
  refine ⟨fun j ↦ congrFun hev j, ?_⟩
  obtain ⟨f, hf, hfc, hfi⟩ := h2 L hL c
  simp only [hfc] at hfi
  refine le_trans ?_ hfi
  set v : S.E L := (e.symm c : S.E L)
  set w : S.E L := ⟨f, hf⟩ - v with hw
  have hwW : w ∈ W := by
    rw [hW, LinearMap.mem_ker, hw, map_sub, hev, sub_eq_zero]
    exact funext hfc
  have horth : B w v = 0 := (e.symm c).property w hwW
  have hfv : (⟨f, hf⟩ : S.E L) = v + w := by rw [hw, add_sub_cancel]
  have h1 : B ⟨f, hf⟩ ⟨f, hf⟩ = B v v + B w w := by
    rw [hfv]
    simp only [map_add, LinearMap.add_apply]
    rw [hsymm v w, horth, add_zero, zero_add]
  have h3 : 0 ≤ B w w := by
    rw [hB]
    exact integral_nonneg fun x ↦ mul_self_nonneg _
  have h4 : B v v ≤ B ⟨f, hf⟩ ⟨f, hf⟩ := by linarith
  change ∫ x, (v : M → ℝ) x ^ 2 ∂μ ≤ ∫ x, f x ^ 2 ∂μ
  simpa only [hB, ← sq] using h4

/-- **Theorem 4.** A small perturbation of an interpolating family is interpolating. -/
theorem theorem4 (h : S.IsLocalized m) {Z : TriangularFamily M} (hZ : IsInterpolating μ S.E Z) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ z' : (L : ℝ) → Fin (Z.card L) → M,
      (∀ L : ℝ, 1 ≤ L → ∀ j, dist (z' L j) (Z.pt L j) < δ / L) →
        IsInterpolating μ S.E ⟨Z.card, z'⟩ := by
  obtain ⟨s, hs, hsep⟩ := h.proposition1 hZ
  obtain ⟨C1, hC1, hP⟩ := exists_linear_interpolation hZ
  obtain ⟨C2, hC2, hosc⟩ := h.exists_sum_osc_le hs
  set δ₀ : ℝ := min 1 (Real.sqrt (1 / (4 * C1 * C2)))
  have hδ₀0 : 0 < δ₀ := lt_min one_pos (Real.sqrt_pos.2 (by positivity))
  refine ⟨δ₀, hδ₀0, fun δ hδ hδle z' hz' ↦ ?_⟩
  have hδ1 : δ ≤ 1 := hδle.trans (min_le_left _ _)
  have hsmall : C2 * δ ^ 2 * C1 ≤ 1 / 4 := by
    have h1 := mul_sq_le_of_le_sqrt (A := C1 * C2) (mul_pos hC1 hC2) hδ.le
      (by rw [← mul_assoc]; exact hδle.trans (min_le_right _ _))
    linarith
  refine isInterpolating_of_uniform (Z := ⟨Z.card, z'⟩) hZ.1 (C := 4 * C1) (by positivity)
    fun L hL ↦ ?_
  change ∀ c : Fin (Z.card L) → ℝ, ∃ f ∈ S.E L, (∀ j, f (z' L j) = c j) ∧
    ∫ x, f x ^ 2 ∂μ ≤ 4 * C1 / (finrank ℝ (S.E L) : ℝ) * ∑ j, c j ^ 2
  obtain ⟨P, hP⟩ := hP L hL
  let T : (Fin (Z.card L) → ℝ) →ₗ[ℝ] (Fin (Z.card L) → ℝ) :=
    (LinearMap.pi fun j ↦ (LinearMap.proj (z' L j)).comp (S.E L).subtype).comp P
  have hT : ∀ c j, T c j = (P c : M → ℝ) (z' L j) := fun _ _ ↦ rfl
  have hkey : ∀ c, ∑ j, c j ^ 2 ≤ 4 * ∑ j, T c j ^ 2 := by
    intro c
    have hdiff : ∑ j, (c j - T c j) ^ 2 ≤ 1 / 4 * ∑ j, c j ^ 2 := by
      rcases Nat.eq_zero_or_pos (Z.card L) with hm | hm
      · have : IsEmpty (Fin (Z.card L)) := by rw [hm]; infer_instance
        simp
      have hkpos : 0 < (finrank ℝ (S.E L) : ℝ) := by
        exact_mod_cast lt_of_lt_of_le hm (hZ.1 L hL)
      have h1 := hosc L hL _ (Z.pt L) (z' L) (hsep L hL) δ hδ.le hδ1
        (fun j ↦ by rw [dist_comm]; exact (hz' L hL j).le) (P c) (P c).property
      simp only [(hP c).1] at h1
      have h2 := h1.trans (mul_le_mul_of_nonneg_left (hP c).2 (by positivity))
      have h3 : C2 * δ ^ 2 * (C1 / (finrank ℝ (S.E L) : ℝ) * ∑ j, c j ^ 2)
          = (C2 * δ ^ 2 * C1) * (∑ j, c j ^ 2) / finrank ℝ (S.E L) := by ring
      rw [h3, one_div_mul_eq_div, div_le_div_iff_of_pos_right hkpos] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right hsmall
        (Finset.sum_nonneg fun j _ ↦ sq_nonneg _))
    have h4 : ∑ j, c j ^ 2 ≤ 2 * ∑ j, (c j - T c j) ^ 2 + 2 * ∑ j, T c j ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      nlinarith [sq_nonneg (c j - 2 * T c j)]
    have : 0 ≤ ∑ j, T c j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    linarith
  have hinj : Function.Injective T := injective_of_sum_sq_le T hkey
  intro d
  obtain ⟨c, hc⟩ := LinearMap.injective_iff_surjective.1 hinj d
  refine ⟨P c, (P c).property, fun j ↦ by rw [← hT, hc], ?_⟩
  refine (hP c).2.trans ?_
  have h1 := hkey c
  rw [hc] at h1
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  ring

/-- The norm of the combination `∑_j v_j B_L(x_j, ·) / B_L(x_j, x_j)` of normalized kernels at
separated points. -/
private theorem integral_sq_sum_kernel_le (h : S.IsLocalized m) {β : ℝ → ℝ}
    (hβ : IsCutoff (1 / 2) β) {c Cu ck Ck : ℝ} (hc : 0 < c) (hCk : 0 < Ck)
    (hdiag : ∀ L : ℝ, 1 ≤ L → ∀ z : M, c * L ^ m ≤ S.kernel β L z z) {L : ℝ}
    (hup : ∀ (n : ℕ) (x : Fin n → M), (∀ i j, i ≠ j → 1 / L ≤ dist (x i) (x j)) → ∀ g ∈ S.E L,
      (1 / (finrank ℝ (S.E L) : ℝ)) * ∑ j, g (x j) ^ 2 ≤ Cu * ∫ y, g y ^ 2 ∂μ)
    (hk : ck * L ^ m ≤ (finrank ℝ (S.E L) : ℝ) ∧ (finrank ℝ (S.E L) : ℝ) ≤ Ck * L ^ m)
    (hL : 1 ≤ L) {n : ℕ} {x : Fin n → M} {R : ℝ}
    (hsep : ∀ i j, i ≠ j → R / L ≤ dist (x i) (x j)) (hR : 1 ≤ R) (v : Fin n → ℝ) {f : M → ℝ}
    (hfE : f ∈ S.E L)
    (hf : ∀ z, f z = ∑ j, v j / S.kernel β L (x j) (x j) * S.kernel β L (x j) z)
    (hCu : 0 < Cu) :
    ∫ y, f y ^ 2 ∂μ ≤ Cu * Ck ^ 2 / c ^ 2 / finrank ℝ (S.E L) * ∑ j, v j ^ 2 := by
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  have hLm : 0 < L ^ m := pow_pos hL0 m
  have hkpos := h.finrank_E_pos hL
  have hfc := S.continuous_of_mem_E hfE
  set σ : Fin n → ℝ := fun j ↦ S.kernel β L (x j) (x j)
  have hσc : ∀ j, c * L ^ m ≤ σ j := fun j ↦ hdiag L hL (x j)
  set D : ℝ := Cu * Ck ^ 2 / c ^ 2 with hD
  have : 0 < D := by positivity
  set I : ℝ := ∫ y, f y ^ 2 ∂μ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun y ↦ sq_nonneg _
  set Bf : M → ℝ := S.transform β L f with hBf
  have hBE : Bf ∈ S.E L := S.transform_mem_E β L (integrable_of_continuous_compact hfc)
  have hIsum : I = ∑ j, v j / σ j * Bf (x j) := by
    have h1 : ∀ j, Integrable (fun w ↦ v j / σ j * (S.kernel β L (x j) w * f w)) μ := fun j ↦
      integrable_of_continuous_compact (continuous_const.mul
        ((S.continuous_kernel_right β L (x j)).mul hfc))
    simp only [hBf, SpectralSystem.transform, ← integral_const_mul]
    rw [← integral_finsetSum _ (fun j _ ↦ h1 j), hI]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    change f w ^ 2 = ∑ j, v j / σ j * (S.kernel β L (x j) w * f w)
    rw [sq]
    conv_lhs => arg 1; rw [hf]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum1 : ∑ j, (v j / σ j) ^ 2 ≤ (∑ j, v j ^ 2) / (c * L ^ m) ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos (mul_pos hc hLm) 2)
      (pow_le_pow_left₀ (mul_pos hc hLm).le (hσc j) 2)
  have hsum2 : ∑ j, Bf (x j) ^ 2 ≤ Cu * I * finrank ℝ (S.E L) := by
    have h1 := hup _ x (fun i j hij ↦ le_trans (by gcongr) (hsep i j hij)) Bf hBE
    rw [one_div_mul_eq_div, div_le_iff₀ hkpos] at h1
    refine h1.trans ?_
    have h2 : ∫ y, Bf y ^ 2 ∂μ ≤ I := S.integral_transform_sq_le hβ.abs_le_one L hfE
    gcongr
  set V : ℝ := ∑ j, v j ^ 2
  have : 0 ≤ V := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hII : I * I ≤ (D / finrank ℝ (S.E L) * V) * I := by
    have h1 : I ^ 2 ≤ (∑ j, (v j / σ j) ^ 2) * ∑ j, Bf (x j) ^ 2 := by
      rw [hIsum]
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have h2 : (∑ j, (v j / σ j) ^ 2) * ∑ j, Bf (x j) ^ 2
        ≤ V / (c * L ^ m) ^ 2 * (Cu * I * finrank ℝ (S.E L)) :=
      mul_le_mul hsum1 hsum2 (Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (by positivity)
    have h3 : (finrank ℝ (S.E L) : ℝ) / (L ^ m) ^ 2 ≤ Ck ^ 2 / finrank ℝ (S.E L) := by
      rw [div_le_div_iff₀ (by positivity) hkpos, ← mul_pow, ← sq]
      exact pow_le_pow_left₀ hkpos.le hk.2 2
    have h4 : V / (c * L ^ m) ^ 2 * (Cu * I * finrank ℝ (S.E L))
        = V * Cu * I / c ^ 2 * ((finrank ℝ (S.E L) : ℝ) / (L ^ m) ^ 2) := by ring
    have h5 : V * Cu * I / c ^ 2 * (Ck ^ 2 / finrank ℝ (S.E L))
        = (D / finrank ℝ (S.E L) * V) * I := by rw [hD]; ring
    rw [← sq]
    refine (h1.trans h2).trans ?_
    rw [h4, ← h5]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  rcases hI0.lt_or_eq with h0 | h0
  · exact le_of_mul_le_mul_right hII h0
  · rw [← h0]; positivity

/-- **Proposition 2.** If the points are separated by `R / L` with `R` large, the family is
interpolating. -/
theorem proposition2 (h : S.IsLocalized m) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ Z : TriangularFamily M,
      (∀ L : ℝ, 1 ≤ L → Z.card L ≤ finrank ℝ (S.E L)) → Z.IsSeparated R →
        IsInterpolating μ S.E Z := by
  obtain ⟨β, hβ⟩ := exists_isCutoff (ε := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨c, hc, hdiag⟩ := h.exists_le_kernel_diag
  obtain ⟨Cd, hCd, hdec⟩ := h.kernel_decay β hβ.toIsMultiplier (m + 1)
  obtain ⟨Co, hCo, hoff⟩ := h.exists_sum_offDiag_le (Nat.lt_succ_self m)
  set Q : ℝ := Cd / c * Co with hQ
  have : 0 < Q := by positivity
  refine ⟨max 2 (2 * Q), lt_of_lt_of_le two_pos (le_max_left _ _), fun R hR Z hcard hsep ↦ ?_⟩
  have hR2 : 2 ≤ R := (le_max_left _ _).trans hR
  have hR0 : 0 < R := lt_of_lt_of_le two_pos hR2
  have hQR : Q / R ≤ 1 / 2 := by
    rw [div_le_iff₀ hR0]
    have := (le_max_right _ _).trans hR
    linarith
  obtain ⟨Cu, hCu, hup⟩ := h.exists_sum_sq_le one_pos
  obtain ⟨ck, Ck, hck, hCk, hk⟩ := h.exists_finrank_bounds
  set D : ℝ := Cu * Ck ^ 2 / c ^ 2 with hD
  have : 0 < D := by positivity
  refine isInterpolating_of_uniform hcard (C := 4 * D) (by positivity) fun L hL d ↦ ?_
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  have hLm : 0 < L ^ m := pow_pos hL0 m
  have hkpos : 0 < (finrank ℝ (S.E L) : ℝ) := lt_of_lt_of_le (mul_pos hck hLm) (hk L hL).1
  set x : Fin (Z.card L) → M := Z.pt L
  set σ : Fin (Z.card L) → ℝ := fun j ↦ S.kernel β L (x j) (x j)
  have hσc : ∀ j, c * L ^ m ≤ σ j := fun j ↦ hdiag β hβ L hL (x j)
  have hσ0 : ∀ j, 0 < σ j := fun j ↦ lt_of_lt_of_le (mul_pos hc hLm) (hσc j)
  -- the interpolation operator
  let F : (Fin (Z.card L) → ℝ) →ₗ[ℝ] S.E L :=
    ∑ j, (LinearMap.proj j).smulRight
      ((σ j)⁻¹ • (⟨S.kernel β L (x j), S.kernel_mem_E β L (x j)⟩ : S.E L))
  have hF : ∀ v z, (F v : M → ℝ) z = ∑ j, v j / σ j * S.kernel β L (x j) z := by
    intro v z
    simp [F, Finset.sum_apply, div_eq_mul_inv, mul_assoc]
  let T : (Fin (Z.card L) → ℝ) →ₗ[ℝ] (Fin (Z.card L) → ℝ) :=
    (LinearMap.pi fun j ↦ (LinearMap.proj (x j)).comp (S.E L).subtype).comp F
  have hT : ∀ v k, T v k = (F v : M → ℝ) (x k) := fun _ _ ↦ rfl
  set a : Fin (Z.card L) → Fin (Z.card L) → ℝ :=
    fun k j ↦ if j = k then 0 else S.kernel β L (x j) (x k) / σ j with ha
  have hTa : ∀ v k, T v k = v k + ∑ j, a k j * v j := by
    intro v k
    have h1 : ∀ j, v j / σ j * S.kernel β L (x j) (x k)
        = (if j = k then v k else 0) + a k j * v j := by
      intro j
      by_cases hjk : j = k
      · subst hjk
        simp only [ha, ite_true, zero_mul, add_zero]
        exact div_mul_cancel₀ _ (hσ0 j).ne'
      · simp only [ha, ite_eq_right hjk, zero_add]
        ring
    rw [hT, hF, Finset.sum_congr rfl fun j _ ↦ h1 j, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ k, ite_eq_left (Finset.mem_univ k)]
  have habs : ∀ k j, j ≠ k →
      |a k j| ≤ Cd / c * (1 / (1 + L * dist (x j) (x k)) ^ (m + 1)) := by
    intro k j hjk
    have : 0 ≤ L * dist (x j) (x k) := mul_nonneg hL0.le dist_nonneg
    have : 0 < (1 + L * dist (x j) (x k)) ^ (m + 1) := by positivity
    simp only [ha, ite_eq_right hjk, abs_div, abs_of_pos (hσ0 j)]
    refine (div_le_div₀ (by positivity) (hdec L hL (x j) (x k)) (mul_pos hc hLm)
      (hσc j)).trans_eq ?_
    field_simp
  have hoff' : ∀ k, ∑ j with j ≠ k, 1 / (1 + L * dist (x j) (x k)) ^ (m + 1) ≤ Co / R := by
    intro k
    have h1 := hoff L hL R hR2 _ x (hsep L hL) k
    rwa [show m + 1 - m = 1 by lia, pow_one] at h1
  have hrow : ∀ k, ∑ j, |a k j| ≤ Q / R := by
    intro k
    have h2 : ∑ j, |a k j| = ∑ j with j ≠ k, |a k j| := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjk : j = k <;> simp [ha, hjk]
    rw [h2, hQ, mul_div_assoc]
    refine (Finset.sum_le_sum fun j hj ↦ habs k j (Finset.mem_filter.1 hj).2).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hoff' k) (by positivity)
  have hcol : ∀ j, ∑ k, |a k j| ≤ Q / R := by
    intro j
    have h2 : ∑ k, |a k j| = ∑ k with k ≠ j, |a k j| := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hkj : k = j
      · simp [ha, hkj]
      · simp [hkj]
    rw [h2, hQ, mul_div_assoc]
    refine (Finset.sum_le_sum fun k hk ↦ habs k j (Finset.mem_filter.1 hk).2.symm).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa only [dist_comm (x j)] using hoff' j
  have hkey : ∀ v, ∑ j, v j ^ 2 ≤ 4 * ∑ j, T v j ^ 2 := fun v ↦
    sum_sq_le_of_schur a (by positivity) hQR hrow hcol (T v) v (hTa v)
  obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.1 (injective_of_sum_sq_le T hkey) d
  refine ⟨F v, (F v).property, fun j ↦ by rw [← hT, hv], ?_⟩
  have h6 := hv ▸ hkey v
  refine (integral_sq_sum_kernel_le h hβ hc hCk (fun L hL z ↦ hdiag β hβ L hL z) (hup L hL)
    (hk L hL) hL (hsep L hL) (by linarith) v (F v).property (hF v) hCu).trans ?_
  refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans_eq ?_
  rw [hD]
  ring

end SpectralSystem.IsLocalized

end BL
