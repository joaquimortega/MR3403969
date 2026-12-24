/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BoundedPolynomials.Defs

/-!
# Matrices with polynomial off-diagonal decay

The estimates behind Theorem 2.12 (Jaffard) of J. Marzo, J. Ortega-Cerdà, *Uniformly bounded
orthonormal polynomials on the sphere*, for the matrices of the operators of `ℓ²(X)` with decay
`(1 + d)^{-α}`: the Schur test in `ℓᵖ`, the decay of a product, the improved bound for a square,
obtained by cutting the rows at a suitable distance, and, by iterating it, the geometric decay of
the powers of a matrix of norm `< 1`. See `blueprint/M01_Jaffard.md`.

## Implementation notes

* SIMPLIFICATION: the Schur test uses `Real.inner_le_weight_mul_Lp_of_nonneg` (weighted Hölder for
  finite sums), which covers `p = 1` and `1 < p < ∞` at once, without `ℝ≥0∞` or a measure.
* SIMPLIFICATION: the recursion in `exists_hasDecay_pow` is solved in closed form:
  `log y_k / 2^k + λ = a / 2^k + q₀^k (u₀ - a)` with `a = -log K / γ`. The small powers `A^i` are
  bounded by `(D C)^i` and the powers `A^(M j)` by `(D y_k)^j`.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ComplexConjugate lp

namespace UBP

universe u

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type u}

/-- `entry` with any decidability instance on the index type. -/
theorem entry_eq [DecidableEq X] (A : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜)) (s t : X) :
    entry A s t = (A (lp.single 2 t (1 : 𝕜)) : X → 𝕜) s := by
  obtain rfl : ‹DecidableEq X› = fun a b ↦ Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  rfl

/-- The image of a multiple of a basis vector, in terms of the entries. -/
theorem apply_single_apply [DecidableEq X] (A : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜)) (s t : X) (c : 𝕜) :
    (A (lp.single 2 t c) : X → 𝕜) s = entry A s t * c := by
  have h : (lp.single 2 t c : ℓ²(X, 𝕜)) = c • lp.single 2 t 1 := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [h, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_comm, entry_eq]

/-- The entries of a product. -/
theorem hasSum_entry_mul (A B : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜)) (s t : X) :
    HasSum (fun u ↦ entry A s u * entry B u t) (entry (A * B) s t) := by
  classical
  have h := lp.hasSum_single (E := fun _ : X ↦ 𝕜) (p := 2) ENNReal.ofNat_ne_top
    (B (lp.single 2 t (1 : 𝕜)))
  have h' := h.mapL ((lp.evalCLM 𝕜 (fun _ : X ↦ 𝕜) 2 s).comp A)
  rw [entry_eq (A * B)]
  refine h'.congr_fun fun u ↦ ?_
  rw [entry_eq B]
  exact (apply_single_apply A s u _).symm

/-- An operator is determined by its entries. -/
theorem ext_entry {A B : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜)} (h : ∀ s t, entry A s t = entry B s t) :
    A = B := by
  classical
  refine lp.ext_continuousLinearMap ENNReal.ofNat_ne_top fun t ↦
    ContinuousLinearMap.ext_ring (lp.ext (funext fun s ↦ ?_))
  simpa only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply, entry_eq]
    using h s t

/-- The entries of the adjoint. -/
theorem entry_star (A : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜)) (s t : X) :
    entry (star A) s t = conj (entry A t s) := by
  classical
  have h : inner 𝕜 (lp.single 2 s (1 : 𝕜)) (ContinuousLinearMap.adjoint A (lp.single 2 t (1 : 𝕜)))
      = inner 𝕜 (A (lp.single 2 s (1 : 𝕜))) (lp.single 2 t (1 : 𝕜)) :=
    ContinuousLinearMap.adjoint_inner_right _ _ _
  rw [lp.inner_single_left, lp.inner_single_right] at h
  simp only [RCLike.inner_apply, map_one, mul_one, one_mul] at h
  rw [ContinuousLinearMap.star_eq_adjoint, entry_eq, entry_eq]
  exact h

/-- The rows and the columns of a bounded operator are in `ℓ²`. -/
theorem sum_norm_entry_sq_le (A : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜)) (s : X) (F : Finset X) :
    ∑ t ∈ F, ‖entry A s t‖ ^ 2 ≤ ‖A‖ ^ 2 ∧ ∑ t ∈ F, ‖entry A t s‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  classical
  have col : ∀ (T : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜)),
      ∑ t ∈ F, ‖entry T t s‖ ^ 2 ≤ ‖T‖ ^ 2 := by
    intro T
    have h := lp.sum_rpow_le_norm_rpow (p := 2) (E := fun _ : X ↦ 𝕜) (by norm_num)
      (T (lp.single 2 s (1 : 𝕜))) F
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    refine h.trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    refine (T.le_opNorm _).trans_eq ?_
    rw [lp.norm_single (by norm_num), norm_one, mul_one]
  refine ⟨?_, col A⟩
  have hadj : ∀ t, ‖entry A s t‖ = ‖entry (star A) t s‖ := fun t ↦ by
    rw [entry_star, RCLike.norm_conj]
  simp_rw [hadj]
  exact (col _).trans_eq (by rw [ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.norm_map])

variable [PseudoMetricSpace X]

/-- The finite sums of a function bounded by `C (1 + d(s, ·))^{-α}` are at most `B C`, if `N ≤ α`
and `DecaySummable X N B`: the row and column sums of a matrix with decay. -/
theorem DecaySummable.sum_le_of_le_div {N α B C : ℝ} (hX : DecaySummable X N B) (hα : N ≤ α)
    (hC : 0 ≤ C) {s : X} {a : X → ℝ} (ha : ∀ t, a t ≤ C / (1 + dist s t) ^ α)
    (F : Finset X) : ∑ t ∈ F, a t ≤ B * C := by
  have h : ∀ t ∈ F, a t ≤ C * (1 / (1 + dist s t) ^ N) := by
    intro t _
    have h1 : 1 ≤ 1 + dist s t := le_add_of_nonneg_right dist_nonneg
    refine (ha t).trans ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left hC (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_le_rpow_of_exponent_le h1 hα)
  refine (Finset.sum_le_sum h).trans ?_
  rw [← Finset.mul_sum, mul_comm B]
  exact mul_le_mul_of_nonneg_left (hX s F) hC

/-- A decay constant is nonnegative as soon as `X` has a point. -/
private theorem HasDecay.const_nonneg {k : X → X → 𝕜} {α C : ℝ} (hk : HasDecay k α C) (s : X) :
    0 ≤ C := by
  have h := (norm_nonneg _).trans (hk s s)
  simpa using h

/-- The constant of `DecaySummable` is at least `1` as soon as `X` has a point. -/
private theorem DecaySummable.one_le {N B : ℝ} (hX : DecaySummable X N B) (s : X) : 1 ≤ B := by
  simpa using hX s {s}

/-- Hölder's inequality for a series with weights of finite total mass at most `M`. -/
private theorem rpow_tsum_mul_le {ι : Type*} {q M : ℝ} (hq : 1 ≤ q) (hM : 0 ≤ M) {a b : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (haM : ∀ F : Finset ι, ∑ i ∈ F, a i ≤ M)
    (hab : Summable fun i ↦ a i * b i ^ q) :
    (∑' i, a i * b i) ^ q ≤ M ^ (q - 1) * ∑' i, a i * b i ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hterm : ∀ i, 0 ≤ a i * b i ^ q := fun i ↦ mul_nonneg (ha i) (Real.rpow_nonneg (hb i) _)
  set R := M ^ (q - 1) * ∑' i, a i * b i ^ q with hR
  have hR0 : 0 ≤ R := mul_nonneg (Real.rpow_nonneg hM _) (tsum_nonneg hterm)
  have h : ∑' i, a i * b i ≤ R ^ q⁻¹ := by
    refine Real.tsum_le_of_sum_le (fun i ↦ mul_nonneg (ha i) (hb i)) fun F ↦ ?_
    refine (Real.inner_le_weight_mul_Lp_of_nonneg F hq a b ha hb).trans ?_
    have he : M ^ (1 - q⁻¹) = (M ^ (q - 1)) ^ q⁻¹ := by
      rw [← Real.rpow_mul hM]
      congr 1
      field_simp
    rw [hR, Real.mul_rpow (Real.rpow_nonneg hM _) (tsum_nonneg hterm), ← he]
    exact mul_le_mul (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ ha i) (haM F)
        (sub_nonneg.2 (inv_le_one_of_one_le₀ hq)))
      (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ hterm i)
        (hab.sum_le_tsum F fun i _ ↦ hterm i) (inv_nonneg.2 hq0.le))
      (Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ hterm i) _) (Real.rpow_nonneg hM _)
  have := Real.rpow_le_rpow (tsum_nonneg fun i ↦ mul_nonneg (ha i) (hb i)) h hq0.le
  rwa [Real.rpow_inv_rpow hR0 hq0.ne'] at this

/-- A matrix with decay is bounded in `ℓᵖ`, `1 ≤ p ≤ ∞`. -/
theorem HasDecay.isLpBounded {N α B C : ℝ} (hα : N ≤ α) (hX : DecaySummable X N B)
    {k : X → X → 𝕜} (hk : HasDecay k α C) : IsLpBounded k (B * C) := by
  intro p _ f
  rcases isEmpty_or_nonempty X with hX0 | ⟨⟨x0⟩⟩
  · have hf : f = 0 := lp.ext (funext fun s ↦ (hX0.false s).elim)
    exact ⟨0, fun s ↦ (hX0.false s).elim, by simp [hf]⟩
  have hC : 0 ≤ C := hk.const_nonneg x0
  have hB : 0 ≤ B := zero_le_one.trans (hX.one_le x0)
  have hBC : 0 ≤ B * C := mul_nonneg hB hC
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one Fact.out).ne'
  have row : ∀ (s : X) (F : Finset X), ∑ t ∈ F, ‖k s t‖ ≤ B * C := fun s F ↦
    hX.sum_le_of_le_div hα hC (hk s) F
  have col : ∀ (t : X) (F : Finset X), ∑ s ∈ F, ‖k s t‖ ≤ B * C := fun t F ↦
    hX.sum_le_of_le_div hα hC (s := t) (a := fun s ↦ ‖k s t‖)
      (fun s ↦ by simpa only [dist_comm] using hk s t) F
  have rsum : ∀ s, Summable fun t ↦ ‖k s t‖ := fun s ↦
    summable_of_sum_le (fun _ ↦ norm_nonneg _) (row s)
  have hsum : ∀ s, Summable fun t ↦ ‖k s t‖ * ‖f t‖ := fun s ↦
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun t ↦ mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm hp0 f t) (norm_nonneg _))
      ((rsum s).mul_right ‖f‖)
  have hsum' : ∀ s, Summable fun t ↦ k s t * f t := fun s ↦
    Summable.of_norm (by simpa only [norm_mul] using hsum s)
  set g : X → 𝕜 := fun s ↦ ∑' t, k s t * f t with hg
  have hgle : ∀ s, ‖g s‖ ≤ ∑' t, ‖k s t‖ * ‖f t‖ := fun s ↦ by
    refine (norm_tsum_le_tsum_norm ?_).trans_eq ?_
    · simpa only [norm_mul] using hsum s
    · simp only [norm_mul]
  rcases eq_or_ne p ⊤ with rfl | hp
  · have hb : ∀ s, ‖g s‖ ≤ B * C * ‖f‖ := fun s ↦ by
      refine (hgle s).trans (Real.tsum_le_of_sum_le (fun _ ↦ by positivity) fun F ↦ ?_)
      refine (Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left
        (lp.norm_apply_le_norm hp0 f t) (norm_nonneg (k s t))).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (row s F) (norm_nonneg _)
    have hmem : Memℓp g ⊤ := memℓp_infty ⟨B * C * ‖f‖, by
      rintro _ ⟨s, rfl⟩; exact hb s⟩
    exact ⟨⟨g, hmem⟩, fun s ↦ (hsum' s).hasSum,
      lp.norm_le_of_forall_le (mul_nonneg hBC (norm_nonneg _)) hb⟩
  have hp1 : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp (Fact.out : (1 : ENNReal) ≤ p)
  have hpr : 0 < p.toReal := zero_lt_one.trans_le hp1
  set q := p.toReal
  have fsum : Summable fun t ↦ ‖f t‖ ^ q := (lp.memℓp f).summable hpr
  have hfq : ∑' t, ‖f t‖ ^ q = ‖f‖ ^ q := (lp.norm_rpow_eq_tsum hpr f).symm
  have psum : ∀ s, Summable fun t ↦ ‖k s t‖ * ‖f t‖ ^ q := fun s ↦
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun t ↦ mul_le_mul_of_nonneg_right
        (by simpa using row s {t}) (by positivity))
      (fsum.mul_left (B * C))
  have hb : ∀ s, ‖g s‖ ^ q ≤ (B * C) ^ (q - 1) * ∑' t, ‖k s t‖ * ‖f t‖ ^ q := fun s ↦
    (Real.rpow_le_rpow (norm_nonneg _) (hgle s) hpr.le).trans
      (rpow_tsum_mul_le hp1 hBC (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) (row s) (psum s))
  have hF : ∀ F : Finset X, ∑ s ∈ F, ‖g s‖ ^ q ≤ (B * C * ‖f‖) ^ q := by
    intro F
    refine (Finset.sum_le_sum fun s _ ↦ hb s).trans ?_
    rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun s _ ↦ psum s]
    have h : ∑' t, ∑ s ∈ F, ‖k s t‖ * ‖f t‖ ^ q ≤ ∑' t, B * C * ‖f t‖ ^ q := by
      refine Summable.tsum_le_tsum (fun t ↦ ?_) (summable_sum fun s _ ↦ psum s)
        (fsum.mul_left _)
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (col t F) (by positivity)
    rw [tsum_mul_left, hfq] at h
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    have he : (B * C) ^ (q - 1) * (B * C) = (B * C) ^ q := by
      conv_lhs => rw [show (B * C) ^ (q - 1) * (B * C) = (B * C) ^ (q - 1) * (B * C) ^ (1 : ℝ) by
        rw [Real.rpow_one]]
      rw [← Real.rpow_add' hBC (by linarith), sub_add_cancel]
    rw [← mul_assoc, he, Real.mul_rpow hBC (norm_nonneg _)]
  have hmem : Memℓp g p := memℓp_gen' hF
  exact ⟨⟨g, hmem⟩, fun s ↦ (hsum' s).hasSum,
    lp.norm_le_of_forall_sum_le hpr (mul_nonneg hBC (norm_nonneg _)) hF⟩

/-- A matrix with decay defines a bounded operator of `ℓ²`. -/
theorem HasDecay.exists_clm {N α B C : ℝ} (hα : N ≤ α) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hX : DecaySummable X N B) {k : X → X → 𝕜} (hk : HasDecay k α C) :
    ∃ A : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜), ‖A‖ ≤ B * C ∧ ∀ s t, entry A s t = k s t := by
  classical
  have h2 := hk.isLpBounded hα hX 2
  choose g hg hgn using h2
  let L : ℓ²(X, 𝕜) →ₗ[𝕜] ℓ²(X, 𝕜) :=
    { toFun := g
      map_add' := fun f f' ↦ lp.ext (funext fun s ↦ (hg (f + f') s).unique <| by
        simpa only [lp.coeFn_add, Pi.add_apply, mul_add] using (hg f s).add (hg f' s))
      map_smul' := fun c f ↦ lp.ext (funext fun s ↦ (hg (c • f) s).unique <| by
        simpa only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm, RingHom.id_apply]
          using (hg f s).mul_left c) }
  refine ⟨L.mkContinuous (B * C) hgn, L.mkContinuous_norm_le (mul_nonneg hB hC) hgn, fun s t ↦ ?_⟩
  refine (hg (lp.single 2 t 1) s).unique ?_
  have h := hasSum_single (f := fun u ↦ k s u * (lp.single 2 t (1 : 𝕜) : ℓ²(X, 𝕜)) u) t
    fun u hu ↦ by rw [lp.single_apply_ne _ _ _ hu, mul_zero]
  rwa [lp.single_apply_self, mul_one] at h

/-- The quasi-triangle inequality for the weights `(1 + d)^α`. -/
private theorem rpow_one_add_dist_le {α : ℝ} (hα : 0 ≤ α) (s u t : X) :
    (1 + dist s t) ^ α ≤ 2 ^ α * ((1 + dist s u) ^ α + (1 + dist u t) ^ α) := by
  have ha : 0 ≤ 1 + dist s u := add_nonneg zero_le_one dist_nonneg
  have h : 1 + dist s t ≤ 2 * max (1 + dist s u) (1 + dist u t) := by
    have := dist_triangle s u t
    have := le_max_left (1 + dist s u) (1 + dist u t)
    have := le_max_right (1 + dist s u) (1 + dist u t)
    linarith
  refine (Real.rpow_le_rpow (add_nonneg zero_le_one dist_nonneg) h hα).trans ?_
  rw [Real.mul_rpow zero_le_two (le_max_of_le_left ha)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total (1 + dist s u) (1 + dist u t) with hle | hle
  · rw [max_eq_right hle]; exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left hle]; exact le_add_of_nonneg_right (by positivity)

/-- The entries of a product are bounded by the row sums and the column sums of the factors. -/
private theorem norm_entry_mul_le {α C C' P Q : ℝ} (hα : 0 ≤ α)
    {A A' : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜)} (hA : HasDecay (entry A) α C)
    (hA' : HasDecay (entry A') α C') (s t : X)
    (hP : ∀ F : Finset X, ∑ u ∈ F, ‖entry A' u t‖ ≤ P)
    (hQ : ∀ F : Finset X, ∑ u ∈ F, ‖entry A s u‖ ≤ Q) :
    ‖entry (A * A') s t‖ ≤ 2 ^ α * (C * P + C' * Q) / (1 + dist s t) ^ α := by
  have hC : 0 ≤ C := hA.const_nonneg s
  have hC' : 0 ≤ C' := hA'.const_nonneg s
  have hw : ∀ x y : X, 0 < (1 + dist x y) ^ α := fun x y ↦
    Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg one_pos dist_nonneg) _
  have key : ∀ u, ‖entry A s u * entry A' u t‖ ≤
      2 ^ α / (1 + dist s t) ^ α * (C * ‖entry A' u t‖ + C' * ‖entry A s u‖) := by
    intro u
    have h1 := (le_div_iff₀ (hw s u)).1 (hA s u)
    have h2 := (le_div_iff₀ (hw u t)).1 (hA' u t)
    rw [norm_mul, div_mul_eq_mul_div, le_div_iff₀ (hw s t)]
    refine (mul_le_mul_of_nonneg_left (rpow_one_add_dist_le hα s u t)
      (by positivity)).trans ?_
    have e : ‖entry A s u‖ * ‖entry A' u t‖ *
        (2 ^ α * ((1 + dist s u) ^ α + (1 + dist u t) ^ α)) =
        2 ^ α * (‖entry A s u‖ * (1 + dist s u) ^ α * ‖entry A' u t‖ +
          ‖entry A' u t‖ * (1 + dist u t) ^ α * ‖entry A s u‖) := by ring
    rw [e]
    gcongr
  have hsum := hasSum_entry_mul A A' s t
  have hle : ∀ F : Finset X, ∑ u ∈ F, ‖entry A s u * entry A' u t‖ ≤
      2 ^ α * (C * P + C' * Q) / (1 + dist s t) ^ α := by
    intro F
    refine (Finset.sum_le_sum fun u _ ↦ key u).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (hP F) hC)
      (mul_le_mul_of_nonneg_left (hQ F) hC')) (div_nonneg (by positivity) (hw s t).le)
  have hn : Summable fun u ↦ ‖entry A s u * entry A' u t‖ :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) hle
  rw [← hsum.tsum_eq]
  exact (norm_tsum_le_tsum_norm hn).trans
    (Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) hle)

/-- The product of two matrices with decay. -/
theorem hasDecay_mul {N α B C C' : ℝ} (hN : 0 < N) (hα : N ≤ α) (hX : DecaySummable X N B)
    {A A' : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜)} (hA : HasDecay (entry A) α C)
    (hA' : HasDecay (entry A') α C') :
    HasDecay (entry (A * A')) α (2 ^ (α + 1) * B * C * C') := by
  intro s t
  have hC : 0 ≤ C := hA.const_nonneg s
  have hC' : 0 ≤ C' := hA'.const_nonneg s
  have h := norm_entry_mul_le (hN.le.trans hα) hA hA' s t (P := B * C') (Q := B * C)
    (fun F ↦ hX.sum_le_of_le_div hα hC' (s := t) (a := fun u ↦ ‖entry A' u t‖)
      (fun u ↦ by simpa only [dist_comm] using hA' u t) F)
    (fun F ↦ hX.sum_le_of_le_div hα hC (hA s) F)
  have e : (2 : ℝ) ^ α * (C * (B * C') + C' * (B * C)) = 2 ^ (α + 1) * B * C * C' := by
    rw [Real.rpow_add_one two_ne_zero]; ring
  rwa [e] at h

/-- A row sum of a matrix in terms of its `ℓ²` norm and of its decay, obtained by cutting the
row at the distance `(C / ν)^{1 / (α - N / 2)}`. -/
private theorem sum_le_of_sq_le_of_decay {N α B C ν : ℝ} (hN : 0 < N) (hα : N < α) (hB : 0 ≤ B)
    (hC : 0 < C) (hν : 0 < ν) (hX : DecaySummable X N B) {s : X} {a : X → ℝ}
    (ha : ∀ t, a t ≤ C / (1 + dist s t) ^ α)
    (ha2 : ∀ F : Finset X, ∑ t ∈ F, a t ^ 2 ≤ ν ^ 2) (F : Finset X) :
    ∑ t ∈ F, a t ≤ (√B + B) * (ν * (C / ν) ^ (N / (2 * α - N))) := by
  set τ := (C / ν) ^ (1 / (α - N / 2)) with hτ
  set γ := N / (2 * α - N) with hγ
  have hCν : 0 < C / ν := div_pos hC hν
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hCν _
  have h4 : α * 2 - N ≠ 0 := by linarith
  have hw : ∀ t, 0 < 1 + dist s t := fun t ↦ add_pos_of_pos_of_nonneg one_pos dist_nonneg
  have near : ∑ t ∈ F with 1 + dist s t ≤ τ, a t ≤ √B * (ν * (C / ν) ^ γ) := by
    set G := F.filter fun t ↦ 1 + dist s t ≤ τ
    have hcard : (G.card : ℝ) ≤ B * τ ^ N := by
      have h : ∑ t ∈ G, 1 / τ ^ N ≤ ∑ t ∈ G, 1 / (1 + dist s t) ^ N := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (hw t) _)
          (Real.rpow_le_rpow (hw t).le (Finset.mem_filter.1 ht).2 hN.le)
      have h' := h.trans (hX s G)
      rwa [Finset.sum_const, nsmul_eq_mul, mul_one_div,
        div_le_iff₀ (Real.rpow_pos_of_pos hτ0 _)] at h'
    have hsq : (∑ t ∈ G, a t) ^ 2 ≤ (√B * (ν * (C / ν) ^ γ)) ^ 2 := by
      refine (sq_sum_le_card_mul_sum_sq).trans ?_
      refine (mul_le_mul hcard (ha2 G) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (mul_nonneg hB (Real.rpow_nonneg hτ0.le _))).trans_eq ?_
      have e : τ ^ N = ((C / ν) ^ γ) ^ 2 := by
        rw [hτ, ← Real.rpow_mul hCν.le, ← Real.rpow_mul_natCast hCν.le]
        congr 1
        rw [hγ]
        push_cast
        field_simp
      rw [e, mul_pow, mul_pow, Real.sq_sqrt hB]
      ring
    exact le_of_sq_le_sq hsq (by positivity)
  have far : ∑ t ∈ F with ¬1 + dist s t ≤ τ, a t ≤ B * (ν * (C / ν) ^ γ) := by
    set G := F.filter fun t ↦ ¬1 + dist s t ≤ τ
    have h : ∀ t ∈ G, a t ≤ C / τ ^ (α - N) * (1 / (1 + dist s t) ^ N) := by
      intro t ht
      have hτt : τ ≤ 1 + dist s t := (not_le.1 (Finset.mem_filter.1 ht).2).le
      refine (ha t).trans ?_
      rw [div_mul_div_comm, mul_one]
      refine div_le_div_of_nonneg_left hC.le
        (mul_pos (Real.rpow_pos_of_pos hτ0 _) (Real.rpow_pos_of_pos (hw t) _)) ?_
      calc τ ^ (α - N) * (1 + dist s t) ^ N
          ≤ (1 + dist s t) ^ (α - N) * (1 + dist s t) ^ N :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hτ0.le hτt (by linarith))
              (Real.rpow_nonneg (hw t).le _)
        _ = (1 + dist s t) ^ α := by rw [← Real.rpow_add (hw t), sub_add_cancel]
    refine (Finset.sum_le_sum h).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (hX s G)
      (div_nonneg hC.le (Real.rpow_nonneg hτ0.le _))).trans_eq ?_
    have e : C / τ ^ (α - N) = ν * (C / ν) ^ γ := by
      have e1 : τ ^ (α - N) * (C / ν) ^ γ = C / ν := by
        rw [hτ, ← Real.rpow_mul hCν.le, ← Real.rpow_add hCν]
        conv_rhs => rw [← Real.rpow_one (C / ν)]
        congr 1
        rw [hγ]
        field_simp
        ring
      rw [div_eq_iff (Real.rpow_pos_of_pos hτ0 _).ne']
      calc C = ν * (C / ν) := by field_simp
        _ = ν * (C / ν) ^ γ * τ ^ (α - N) := by
          conv_lhs => rw [← e1]
          ring
    rw [e, mul_comm]
  rw [← Finset.sum_filter_add_sum_filter_not F (fun t ↦ 1 + dist s t ≤ τ), add_mul]
  exact add_le_add near far

/-- The improved bound for a square, `‖A²‖_α ≤ K ‖A‖_α^{1+γ} ‖A‖^{1-γ}` with
`γ = N / (2 α - N) < 1`. -/
theorem exists_hasDecay_sq {N α : ℝ} (hN : 0 < N) (hα : N < α) (B : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (X : Type u) [PseudoMetricSpace X], DecaySummable X N B →
      ∀ (A : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜)) (C ν : ℝ), 0 < C → 0 < ν → ‖A‖ ≤ ν →
        HasDecay (entry A) α C →
          HasDecay (entry (A * A)) α
            (K * C ^ (1 + N / (2 * α - N)) * ν ^ (1 - N / (2 * α - N))) := by
  set B' := max B 1
  have hB'0 : 0 ≤ B' := zero_le_one.trans (le_max_right _ _)
  refine ⟨2 ^ (α + 1) * (√B' + B') + 1, by positivity, ?_⟩
  intro X _ hX A C ν hC hν hAν hA s t
  have hX' : DecaySummable X N B' := fun x F ↦ (hX x F).trans (le_max_left _ _)
  set γ := N / (2 * α - N)
  have hsq : ‖A‖ ^ 2 ≤ ν ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hAν 2
  set S := (√B' + B') * (ν * (C / ν) ^ γ) with hS
  have h := norm_entry_mul_le (hN.le.trans hα.le) hA hA s t (P := S) (Q := S)
    (fun F ↦ sum_le_of_sq_le_of_decay (s := t) (a := fun u ↦ ‖entry A u t‖) hN hα hB'0 hC hν
      hX' (fun u ↦ by simpa only [dist_comm] using hA u t)
      (fun G ↦ (sum_norm_entry_sq_le A t G).2.trans hsq) F)
    (fun F ↦ sum_le_of_sq_le_of_decay (a := fun u ↦ ‖entry A s u‖) hN hα hB'0 hC hν
      hX' (hA s) (fun G ↦ (sum_norm_entry_sq_le A s G).1.trans hsq) F)
  refine h.trans (div_le_div_of_nonneg_right ?_
    (Real.rpow_nonneg (add_nonneg zero_le_one dist_nonneg) _))
  have e : C * (ν * (C / ν) ^ γ) = C ^ (1 + γ) * ν ^ (1 - γ) := by
    rw [Real.div_rpow hC.le hν.le, Real.rpow_add hC, Real.rpow_sub hν, Real.rpow_one,
      Real.rpow_one]
    ring
  calc (2 : ℝ) ^ α * (C * S + C * S)
      = 2 ^ (α + 1) * (√B' + B') * (C * (ν * (C / ν) ^ γ)) := by
        rw [Real.rpow_add_one two_ne_zero, hS]; ring
    _ ≤ (2 ^ (α + 1) * (√B' + B') + 1) * (C ^ (1 + γ) * ν ^ (1 - γ)) := by
        rw [e]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    _ = (2 ^ (α + 1) * (√B' + B') + 1) * C ^ (1 + γ) * ν ^ (1 - γ) := by ring

/-- The recursion `y_{k+1} = K y_k^{1 + γ} (r^{2^k})^{1 - γ}` tends to `0`. -/
private theorem tendsto_rec {K γ r : ℝ} (hK : 0 < K) (hγ : 0 < γ) (hγ1 : γ < 1) (hr : 0 < r)
    (hr1 : r < 1) {y : ℕ → ℝ} (hy0 : 0 < y 0)
    (hy : ∀ k, y (k + 1) = K * y k ^ (1 + γ) * (r ^ 2 ^ k) ^ (1 - γ)) :
    Filter.Tendsto y Filter.atTop (nhds 0) := by
  have hypos : ∀ k, 0 < y k := by
    intro k
    induction k with
    | zero => exact hy0
    | succ k ih =>
      rw [hy]
      exact mul_pos (mul_pos hK (Real.rpow_pos_of_pos ih _))
        (Real.rpow_pos_of_pos (pow_pos hr _) _)
  set L := -Real.log r with hL
  have hL0 : 0 < L := neg_pos.2 (Real.log_neg hr hr1)
  set a := -Real.log K / γ with ha
  set q := (1 + γ) / 2 with hq
  set u : ℕ → ℝ := fun k ↦ Real.log (y k) / 2 ^ k + L with hu
  have hrec : ∀ k, u (k + 1) - a / 2 ^ (k + 1) = q * (u k - a / 2 ^ k) := by
    intro k
    have hlog : Real.log (y (k + 1)) =
        Real.log K + (1 + γ) * Real.log (y k) + (1 - γ) * (2 ^ k * -L) := by
      rw [hy, Real.log_mul (mul_pos hK (Real.rpow_pos_of_pos (hypos k) _)).ne'
        (Real.rpow_pos_of_pos (pow_pos hr _) _).ne',
        Real.log_mul hK.ne' (Real.rpow_pos_of_pos (hypos k) _).ne', Real.log_rpow (hypos k),
        Real.log_rpow (pow_pos hr _), Real.log_pow, hL, neg_neg]
      push_cast
      ring
    have haK : Real.log K = -(a * γ) := by rw [ha]; field_simp
    simp only [hu, hlog, haK, hq, pow_succ]
    field_simp
    ring
  have hcl : ∀ k, u k = a * (1 / 2) ^ k + q ^ k * (u 0 - a) := by
    intro k
    have h : u k - a / 2 ^ k = q ^ k * (u 0 - a) := by
      induction k with
      | zero => simp
      | succ k ih => rw [hrec, ih, pow_succ]; ring
    rw [div_pow, one_pow, mul_one_div]
    linarith
  have hu0 : Filter.Tendsto u Filter.atTop (nhds 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul a
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := q) (by positivity)
      (by rw [hq]; linarith)).mul_const (u 0 - a)
    have h := h1.add h2
    rw [mul_zero, zero_mul, add_zero] at h
    exact h.congr fun k ↦ (hcl k).symm
  have hlogy : Filter.Tendsto (fun k ↦ Real.log (y k)) Filter.atTop Filter.atBot := by
    have h1 : Filter.Tendsto (fun k ↦ u k - L) Filter.atTop (nhds (-L)) := by
      simpa using hu0.sub_const L
    have h := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).atTop_mul_neg
      (neg_neg_of_pos hL0) h1
    refine h.congr fun k ↦ ?_
    simp only [hu, add_sub_cancel_right]
    field_simp
  exact (Real.tendsto_exp_atBot.comp hlogy).congr fun k ↦ Real.exp_log (hypos k)

/-- The identity has decay `1`. -/
theorem hasDecay_one (α : ℝ) : HasDecay (entry (1 : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜))) α 1 := by
  classical
  intro s t
  change ‖(lp.single 2 t (1 : 𝕜) : ℓ²(X, 𝕜)) s‖ ≤ _
  rcases eq_or_ne s t with rfl | h
  · simp
  · rw [lp.single_apply_ne _ _ _ h, norm_zero]
    exact div_nonneg zero_le_one
      (Real.rpow_nonneg (add_nonneg zero_le_one dist_nonneg) _)

/-- Enlarging the decay constant. -/
theorem HasDecay.mono {k : X → X → 𝕜} {α C C' : ℝ} (hk : HasDecay k α C) (h : C ≤ C') :
    HasDecay k α C' := fun s t ↦ (hk s t).trans <|
  div_le_div_of_nonneg_right h (Real.rpow_nonneg (add_nonneg zero_le_one dist_nonneg) _)

/-- One of the powers `A^(2^k)` of a matrix with decay and norm at most `r < 1` has a decay
constant at most `ε`, with `k` depending only on `N, α, B, C, r, ε`. -/
private theorem exists_hasDecay_two_pow_le {N α : ℝ} (hN : 0 < N) (hα : N < α) (B : ℝ) {C r ε : ℝ}
    (hC : 0 < C) (hr : 0 < r) (hr1 : r < 1) (hε : 0 < ε) :
    ∃ (k : ℕ) (y : ℝ), 0 ≤ y ∧ y ≤ ε ∧ ∀ (X : Type u) [PseudoMetricSpace X],
      DecaySummable X N B → ∀ A : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜), ‖A‖ ≤ r →
        HasDecay (entry A) α C → HasDecay (entry (A ^ 2 ^ k)) α y := by
  obtain ⟨K, hK, hsq⟩ := exists_hasDecay_sq.{u} (𝕜 := 𝕜) hN hα B
  set γ := N / (2 * α - N)
  have h2 : 0 < 2 * α - N := by linarith
  have hγ0 : 0 < γ := div_pos hN h2
  have hγ1 : γ < 1 := (div_lt_one h2).2 (by linarith)
  let y : ℕ → ℝ := Nat.rec C fun k yk ↦ K * yk ^ (1 + γ) * (r ^ 2 ^ k) ^ (1 - γ)
  have hy : ∀ k, y (k + 1) = K * y k ^ (1 + γ) * (r ^ 2 ^ k) ^ (1 - γ) := fun _ ↦ rfl
  have hypos : ∀ k, 0 < y k := by
    intro k
    induction k with
    | zero => exact hC
    | succ k ih =>
      rw [hy]
      exact mul_pos (mul_pos hK (Real.rpow_pos_of_pos ih _))
        (Real.rpow_pos_of_pos (pow_pos hr _) _)
  obtain ⟨k, hk⟩ : ∃ k, y k ≤ ε :=
    ((tendsto_rec hK hγ0 hγ1 hr hr1 (hypos 0) hy).eventually_le_const hε).exists
  refine ⟨k, y k, (hypos k).le, hk, fun X _ hX A hAr hA ↦ ?_⟩
  have hsquares : ∀ j, HasDecay (entry (A ^ 2 ^ j)) α (y j) := by
    intro j
    induction j with
    | zero => rw [pow_zero, pow_one]; exact hA
    | succ j ih =>
      have hn : ‖A ^ 2 ^ j‖ ≤ r ^ 2 ^ j :=
        (norm_pow_le' A (by positivity)).trans (pow_le_pow_left₀ (norm_nonneg _) hAr _)
      rw [pow_succ, pow_mul, pow_two, hy]
      exact hsq X hX (A ^ 2 ^ j) (y j) (r ^ 2 ^ j) (hypos j) (pow_pos hr _) hn ih
  exact hsquares k

/-- `x ^ (n / M) ≤ 2 (2^{-1/M})^n` for `0 ≤ x ≤ 1 / 2`, with the integer division. -/
private theorem pow_div_le_two_mul_pow {x : ℝ} (hx : 0 ≤ x) (hx2 : x ≤ 1 / 2) {M : ℕ} (hM : 0 < M)
    (n : ℕ) : x ^ (n / M) ≤ 2 * (2 ^ (-(1 / M : ℝ))) ^ n := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  refine (pow_le_pow_left₀ hx hx2 _).trans ?_
  set j := n / M
  set i := n % M
  have hn : M * j + i = n := Nat.div_add_mod n M
  have hiM : i < M := Nat.mod_lt _ hM
  have e : (2 ^ (-(1 / M : ℝ))) ^ n = (1 / 2 : ℝ) ^ j * 2 ^ (-(i / M : ℝ)) := by
    rw [← Real.rpow_mul_natCast zero_le_two, one_div_pow, one_div (2 ^ j : ℝ),
      ← Real.rpow_natCast 2 j, ← Real.rpow_neg zero_le_two, ← Real.rpow_add two_pos]
    congr 1
    rw [← hn]
    push_cast
    field_simp
    ring
  have h12 : (1 / 2 : ℝ) ≤ 2 ^ (-(i / M : ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg ?_)
    exact (div_le_one hM').2 (by exact_mod_cast hiM.le)
  rw [e]
  have := mul_le_mul_of_nonneg_left h12 (pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) j)
  linarith

/-- If `A` has decay `C` and `A^M` has decay `y` with `D y ≤ 1 / 2`, where `D` is the constant of
`hasDecay_mul`, then the powers of `A` decay geometrically. -/
private theorem hasDecay_pow_of_pow {N α B C y D : ℝ} (hN : 0 < N) (hα : N ≤ α)
    (hX : DecaySummable X N B) (hD : 2 ^ (α + 1) * B ≤ D) (hD1 : 1 ≤ D) (hC : 1 ≤ C) (hy : 0 ≤ y)
    (hDy : D * y ≤ 1 / 2) {A : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜)} (hA : HasDecay (entry A) α C) {M : ℕ}
    (hM : 0 < M) (hAM : HasDecay (entry (A ^ M)) α y) (n : ℕ) :
    HasDecay (entry (A ^ n)) α (2 * D * (D * C) ^ M * (2 ^ (-(1 / M : ℝ))) ^ n) := by
  have hD0 : 0 < D := zero_lt_one.trans_le hD1
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hDC : 1 ≤ D * C := one_le_mul_of_one_le_of_one_le hD1 hC
  have hmul : ∀ (S T : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜)) (a b : ℝ), 0 ≤ a → 0 ≤ b →
      HasDecay (entry S) α a → HasDecay (entry T) α b →
        HasDecay (entry (S * T)) α (D * a * b) := fun S T a b ha hb hS hT ↦
    (hasDecay_mul hN hα hX hS hT).mono (by gcongr)
  have hbig : ∀ j, HasDecay (entry (A ^ (M * j))) α ((D * y) ^ j) := by
    intro j
    induction j with
    | zero => simpa only [mul_zero, pow_zero] using hasDecay_one (𝕜 := 𝕜) (X := X) α
    | succ j ih =>
      rw [Nat.mul_succ, pow_add]
      refine (hmul _ _ _ _ (pow_nonneg (mul_nonneg hD0.le hy) _) hy ih hAM).mono ?_
      rw [pow_succ]
      exact le_of_eq (by ring)
  have hsmall : ∀ i, HasDecay (entry (A ^ i)) α ((D * C) ^ i) := by
    intro i
    induction i with
    | zero => simpa only [pow_zero] using hasDecay_one (𝕜 := 𝕜) (X := X) α
    | succ i ih =>
      rw [pow_succ A]
      refine (hmul _ _ _ _ (by positivity) hC0 ih hA).mono ?_
      rw [pow_succ]
      exact le_of_eq (by ring)
  have h := hmul _ _ _ _ (pow_nonneg (mul_nonneg hD0.le hy) _) (by positivity) (hbig (n / M))
    (hsmall (n % M))
  rw [← pow_add, Nat.div_add_mod n M] at h
  refine h.mono ?_
  calc D * (D * y) ^ (n / M) * (D * C) ^ (n % M)
      ≤ D * (2 * (2 ^ (-(1 / M : ℝ))) ^ n) * (D * C) ^ M :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_div_le_two_mul_pow (mul_nonneg hD0.le hy) hDy hM n) hD0.le)
          (pow_le_pow_right₀ hDC (Nat.mod_lt _ hM).le) (by positivity) (by positivity)
    _ = 2 * D * (D * C) ^ M * (2 ^ (-(1 / M : ℝ))) ^ n := by ring

/-- The powers of a matrix with decay and norm at most `r < 1` decay geometrically, with constants
that depend only on `N, α, B, C, r`. -/
theorem exists_hasDecay_pow {N α : ℝ} (hN : 0 < N) (hα : N < α) (B C : ℝ) {r : ℝ} (hr : r < 1) :
    ∃ K q : ℝ, 0 < K ∧ 0 < q ∧ q < 1 ∧ ∀ (X : Type u) [PseudoMetricSpace X],
      DecaySummable X N B → ∀ A : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜), ‖A‖ ≤ r →
        HasDecay (entry A) α C → ∀ n : ℕ, HasDecay (entry (A ^ n)) α (K * q ^ n) := by
  set B' := max B 1
  set C' := max C 1
  set r' := max r (1 / 2)
  set D := 2 ^ (α + 1) * B' + 1
  have hC'1 : 1 ≤ C' := le_max_right _ _
  have hr'0 : 0 < r' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hD1 : 1 ≤ D := le_add_of_nonneg_left (by positivity)
  have hD0 : 0 < D := zero_lt_one.trans_le hD1
  obtain ⟨k, y, hy0, hy, hsq⟩ := exists_hasDecay_two_pow_le.{u} (𝕜 := 𝕜) hN hα B'
    (C := C') (r := r') (ε := 1 / (2 * D)) (zero_lt_one.trans_le hC'1) hr'0
    (max_lt hr (by norm_num)) (by positivity)
  have hDy : D * y ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hy hD0.le).trans_eq (by field_simp)
  have hM : 0 < 2 ^ k := by positivity
  refine ⟨2 * D * (D * C') ^ 2 ^ k, 2 ^ (-(1 / (2 ^ k : ℕ) : ℝ)), by positivity,
    Real.rpow_pos_of_pos two_pos _,
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos (by positivity)),
    fun X _ hX A hAr hA n ↦ ?_⟩
  have hX' : DecaySummable X N B' := fun x F ↦ (hX x F).trans (le_max_left _ _)
  have hA' : HasDecay (entry A) α C' := hA.mono (le_max_left _ _)
  exact hasDecay_pow_of_pow hN hα.le hX' (le_add_of_nonneg_right zero_le_one) hD1 hC'1 hy0 hDy hA'
    hM (hsq X hX' A (hAr.trans (le_max_left _ _)) hA') n

end UBP
