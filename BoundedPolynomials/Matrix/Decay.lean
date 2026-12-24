/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BoundedPolynomials.Defs

/-!
# Matrices with polynomial off-diagonal decay

The weighted estimates behind Jaffard's theorem: the product of two matrices with decay
`(1 + d)^{-α}`, the Schur bounds, and the improved bound for the square of a matrix. See
`blueprint/M01_Jaffard.md`.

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

/-- The entries of a product. -/
theorem hasSum_entry_mul (A B : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜)) (s t : X) :
    HasSum (fun u ↦ entry A s u * entry B u t) (entry (A * B) s t) := by
  classical
  have h := lp.hasSum_single (E := fun _ : X ↦ 𝕜) (p := 2) ENNReal.ofNat_ne_top
    (B (lp.single 2 t (1 : 𝕜)))
  have h' := h.mapL ((lp.evalCLM 𝕜 (fun _ : X ↦ 𝕜) 2 s).comp A)
  refine h'.congr_fun fun u ↦ ?_
  have hu : (lp.single 2 u (entry B u t) : ℓ²(X, 𝕜)) = entry B u t • lp.single 2 u 1 := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  change entry A s u * entry B u t = (A (lp.single 2 u (entry B u t)) : X → 𝕜) s
  rw [hu, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- An operator is determined by its entries. -/
theorem ext_entry {A B : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜)} (h : ∀ s t, entry A s t = entry B s t) :
    A = B := by
  classical
  have he : ∀ t, A (lp.single 2 t (1 : 𝕜)) = B (lp.single 2 t (1 : 𝕜)) := fun t ↦
    lp.ext (funext fun s ↦ h s t)
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have hf := lp.hasSum_single (E := fun _ : X ↦ 𝕜) (p := 2) ENNReal.ofNat_ne_top f
  refine (hf.mapL A).unique ((hf.mapL B).congr_fun fun t ↦ ?_)
  have ht : (lp.single 2 t (f t) : ℓ²(X, 𝕜)) = f t • lp.single 2 t 1 := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [ht, map_smul, map_smul, he t]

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
  have hadj : ∀ t, ‖entry A s t‖ = ‖entry (ContinuousLinearMap.adjoint A) t s‖ := by
    intro t
    have h : inner 𝕜 (ContinuousLinearMap.adjoint A (lp.single 2 s (1 : 𝕜)))
        (lp.single 2 t (1 : 𝕜)) = inner 𝕜 (lp.single 2 s (1 : 𝕜)) (A (lp.single 2 t (1 : 𝕜))) :=
      ContinuousLinearMap.adjoint_inner_left _ _ _
    rw [lp.inner_single_left, lp.inner_single_right] at h
    simp only [RCLike.inner_apply, map_one, mul_one, one_mul] at h
    change ‖(A (lp.single 2 t (1 : 𝕜)) : X → 𝕜) s‖ = _
    rw [← h, RCLike.norm_conj]
    rfl
  simp_rw [hadj]
  refine (col _).trans_eq ?_
  rw [LinearIsometryEquiv.norm_map]

variable [PseudoMetricSpace X]


/-- A bound for the finite row and column sums of a matrix with decay. -/
private theorem sum_norm_le_of_decay {N α B C : ℝ} (hα : N ≤ α) (hC : 0 ≤ C)
    (hX : DecaySummable X N B) {s : X} {a : X → ℝ} (ha : ∀ t, a t ≤ C / (1 + dist s t) ^ α)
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
    sum_norm_le_of_decay hα hC hX (hk s) F
  have col : ∀ (t : X) (F : Finset X), ∑ s ∈ F, ‖k s t‖ ≤ B * C := fun t F ↦
    sum_norm_le_of_decay (s := t) (a := fun s ↦ ‖k s t‖) hα hC hX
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
  have hb : ∀ s, ‖g s‖ ^ q ≤ (B * C) ^ (q - 1) * ∑' t, ‖k s t‖ * ‖f t‖ ^ q := by
    intro s
    set R := (B * C) ^ (q - 1) * ∑' t, ‖k s t‖ * ‖f t‖ ^ q with hR
    have hR0 : 0 ≤ R := mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)
    have h : ∑' t, ‖k s t‖ * ‖f t‖ ≤ R ^ q⁻¹ := by
      refine Real.tsum_le_of_sum_le (fun _ ↦ by positivity) fun F ↦ ?_
      refine (Real.inner_le_weight_mul_Lp_of_nonneg F hp1 (fun t ↦ ‖k s t‖) (fun t ↦ ‖f t‖)
        (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).trans ?_
      have he : (B * C) ^ (1 - q⁻¹) = ((B * C) ^ (q - 1)) ^ q⁻¹ := by
        rw [← Real.rpow_mul hBC]
        congr 1
        field_simp
      rw [hR, Real.mul_rpow (by positivity) (tsum_nonneg fun _ ↦ by positivity), ← he]
      refine mul_le_mul (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (row s F)
          (sub_nonneg.2 (inv_le_one_of_one_le₀ hp1)))
        (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
          ((psum s).sum_le_tsum F fun _ _ ↦ by positivity) (by positivity))
        (by positivity) (by positivity)
    have := Real.rpow_le_rpow (norm_nonneg _) ((hgle s).trans h) hpr.le
    rwa [Real.rpow_inv_rpow hR0 hpr.ne'] at this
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
  have : 0 ≤ 1 + dist u t := add_nonneg zero_le_one dist_nonneg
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
    (fun F ↦ sum_norm_le_of_decay (s := t) (a := fun u ↦ ‖entry A' u t‖) hα hC' hX
      (fun u ↦ by simpa only [dist_comm] using hA' u t) F)
    (fun F ↦ sum_norm_le_of_decay hα hC hX (hA s) F)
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
  have : 2 * α - N ≠ 0 := by linarith
  have : α - N / 2 ≠ 0 := by linarith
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

/-- The powers of a matrix with decay and norm at most `r < 1` decay geometrically, with constants
that depend only on `N, α, B, C, r`. -/
theorem exists_hasDecay_pow {N α : ℝ} (hN : 0 < N) (hα : N < α) (B C : ℝ) {r : ℝ} (hr : r < 1) :
    ∃ K q : ℝ, 0 < K ∧ 0 < q ∧ q < 1 ∧ ∀ (X : Type u) [PseudoMetricSpace X],
      DecaySummable X N B → ∀ A : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜), ‖A‖ ≤ r →
        HasDecay (entry A) α C → ∀ n : ℕ, HasDecay (entry (A ^ n)) α (K * q ^ n) := by
  set B' := max B 1
  set C' := max C 1
  set r' := max r (1 / 2)
  have : 0 ≤ B' := zero_le_one.trans (le_max_right _ _)
  have hC'1 : 1 ≤ C' := le_max_right _ _
  have hr'0 : 0 < r' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr'1 : r' < 1 := max_lt hr (by norm_num)
  obtain ⟨K, hK, hsq⟩ := exists_hasDecay_sq.{u} (𝕜 := 𝕜) hN hα B'
  set γ := N / (2 * α - N)
  have h2 : 0 < 2 * α - N := by linarith
  have hγ0 : 0 < γ := div_pos hN h2
  have hγ1 : γ < 1 := (div_lt_one h2).2 (by linarith)
  let y : ℕ → ℝ := Nat.rec C' fun k yk ↦ K * yk ^ (1 + γ) * (r' ^ 2 ^ k) ^ (1 - γ)
  have hy : ∀ k, y (k + 1) = K * y k ^ (1 + γ) * (r' ^ 2 ^ k) ^ (1 - γ) := fun _ ↦ rfl
  have hypos : ∀ k, 0 < y k := by
    intro k
    induction k with
    | zero => exact zero_lt_one.trans_le hC'1
    | succ k ih =>
      rw [hy]
      exact mul_pos (mul_pos hK (Real.rpow_pos_of_pos ih _))
        (Real.rpow_pos_of_pos (pow_pos hr'0 _) _)
  set D := 2 ^ (α + 1) * B' + 1
  have hD1 : 1 ≤ D := le_add_of_nonneg_left (by positivity)
  have hD0 : 0 < D := zero_lt_one.trans_le hD1
  obtain ⟨k, hk⟩ : ∃ k, y k ≤ 1 / (2 * D) :=
    ((tendsto_rec hK hγ0 hγ1 hr'0 hr'1 (hypos 0) hy).eventually_le_const
      (by positivity)).exists
  have hDy : D * y k ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left hk hD0.le).trans_eq ?_
    field_simp
  set M := 2 ^ k
  have hM0 : 0 < M := by positivity
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM0
  set K1 := (D * C') ^ M
  have hDC : 1 ≤ D * C' := one_le_mul_of_one_le_of_one_le hD1 hC'1
  set q : ℝ := 2 ^ (-(1 / M : ℝ)) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos two_pos _
  have hq1 : q < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos (by positivity))
  refine ⟨2 * D * K1, q, by positivity, hq0, hq1, ?_⟩
  intro X _ hX A hAr hA n
  have hX' : DecaySummable X N B' := fun x F ↦ (hX x F).trans (le_max_left _ _)
  have hAr' : ‖A‖ ≤ r' := hAr.trans (le_max_left _ _)
  have hmul : ∀ (S T : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜)) (a b : ℝ), 0 ≤ a → 0 ≤ b →
      HasDecay (entry S) α a → HasDecay (entry T) α b →
        HasDecay (entry (S * T)) α (D * a * b) := by
    intro S T a b ha hb hS hT
    refine (hasDecay_mul hN hα.le hX' hS hT).mono ?_
    gcongr
    exact le_add_of_nonneg_right zero_le_one
  have hA' : HasDecay (entry A) α C' := hA.mono (le_max_left _ _)
  have hsquares : ∀ j, HasDecay (entry (A ^ 2 ^ j)) α (y j) := by
    intro j
    induction j with
    | zero => rw [pow_zero, pow_one]; exact hA'
    | succ j ih =>
      have hn : ‖A ^ 2 ^ j‖ ≤ r' ^ 2 ^ j :=
        (norm_pow_le' A (by positivity)).trans (pow_le_pow_left₀ (norm_nonneg _) hAr' _)
      rw [pow_succ, pow_mul, pow_two, hy]
      exact hsq X hX' (A ^ 2 ^ j) (y j) (r' ^ 2 ^ j) (hypos j) (pow_pos hr'0 _) hn ih
  have hbig : ∀ j, HasDecay (entry (A ^ (M * j))) α ((D * y k) ^ j) := by
    intro j
    induction j with
    | zero => simpa only [mul_zero, pow_zero] using hasDecay_one (𝕜 := 𝕜) (X := X) α
    | succ j ih =>
      have hDyk : 0 ≤ D * y k := (mul_pos hD0 (hypos k)).le
      rw [Nat.mul_succ, pow_add]
      refine (hmul _ _ _ _ (pow_nonneg hDyk _) (hypos k).le ih (hsquares k)).mono ?_
      rw [pow_succ]
      exact le_of_eq (by ring)
  have hsmall : ∀ i, HasDecay (entry (A ^ i)) α ((D * C') ^ i) := by
    intro i
    induction i with
    | zero => simpa only [pow_zero] using hasDecay_one (𝕜 := 𝕜) (X := X) α
    | succ i ih =>
      rw [pow_succ A]
      refine (hmul _ _ _ _ (by positivity) (zero_le_one.trans hC'1) ih hA').mono ?_
      rw [pow_succ]
      exact le_of_eq (by ring)
  set j := n / M
  set i := n % M
  have hn : M * j + i = n := Nat.div_add_mod n M
  have hiM : i < M := Nat.mod_lt _ hM0
  have h2j : (D * y k) ^ j ≤ 2 * q ^ n := by
    refine (pow_le_pow_left₀ (mul_pos hD0 (hypos k)).le hDy j).trans ?_
    have e : q ^ n = (1 / 2) ^ j * 2 ^ (-(i / M : ℝ)) := by
      rw [hq, ← Real.rpow_mul_natCast zero_le_two, one_div_pow, one_div (2 ^ j : ℝ),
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
  have h := hmul _ _ _ _ (pow_nonneg (mul_pos hD0 (hypos k)).le _) (by positivity) (hbig j)
    (hsmall i)
  rw [← pow_add, hn] at h
  refine h.mono ?_
  calc D * (D * y k) ^ j * (D * C') ^ i ≤ D * (2 * q ^ n) * K1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2j hD0.le) (pow_le_pow_right₀ hDC hiM.le)
          (by positivity) (by positivity)
    _ = 2 * D * K1 * q ^ n := by ring

end UBP
