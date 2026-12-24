/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BoundedPolynomials.Matrix.Decay
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Analysis.InnerProductSpace.Positive.Basic
public import TauCeti.RingTheory.Binomial
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RealAlgebra

/-!
# Jaffard's theorem (Theorem 2.12)

If a matrix with decay `(1 + d)^{-α}` is invertible in `ℓ²`, its inverse has the same decay, and so
has the inverse square root if the matrix is positive. The constants depend also on the norm of
the inverse; the printed statement omits this dependence (NOTEBOOK.md).

## Implementation notes

* NOTEBOOK: Theorem 2.12 as printed omits that the constant depends on `‖A⁻¹‖` (and on `α`, `N`).
* SIMPLIFICATION: the exponential hypothesis of the paper is not used (Brandenburg's trick).
* SIMPLIFICATION: the coercivity `‖x‖² ≤ ‖A⁻¹‖ re⟪A x, x⟫` of a positive invertible `A` comes from
  `CFC.sqrt A` and the C⋆-identity, instead of the Cauchy–Schwarz inequality for `⟪A ·, ·⟫`.
* The bound `‖1 - A / b‖ ≤ 1 - 1 / (b ‖A⁻¹‖)` is read off the Rayleigh quotient.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ComplexConjugate lp ComplexOrder

namespace UBP

universe u

variable {𝕜 : Type*} [RCLike 𝕜]

/-- `∑_{i + j = n} C(2i, i) C(2j, j) = 4ⁿ`. -/
theorem sum_centralBinom_mul (n : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, p.1.centralBinom * p.2.centralBinom = 4 ^ n := by
  have h := TauCeti.Ring.add_multichoose_eq (R := ℚ) (r := 2⁻¹) (s := 2⁻¹) n (Commute.all _ _)
  rw [show (2⁻¹ : ℚ) + 2⁻¹ = 1 by norm_num, Ring.multichoose_one] at h
  simp only [TauCeti.Ring.multichoose_inv_two] at h
  have h2 : ((∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      p.1.centralBinom * p.2.centralBinom : ℕ) : ℚ) = 4 ^ n := by
    have : (4 : ℚ) ^ n * 1 = 4 ^ n * _ := congrArg (4 ^ n * ·) h
    rw [mul_one] at this
    rw [this, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, pow_add]
    field_simp
  exact_mod_cast h2

section SquareRoot

attribute [local instance] ContinuousLinearMap.realAlgebra ContinuousLinearMap.realIsScalarTower

/-- A positive invertible operator has a unique positive inverse square root. -/
theorem existsUnique_invSqrt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {A A' : H →L[𝕜] H} (hA : A.IsPositive) (h1 : A * A' = 1) (h2 : A' * A = 1) :
    ∃! T : H →L[𝕜] H, T.IsPositive ∧ T * T * A = 1 := by
  have hs : star A' = A' := by
    have h3 := congrArg star h1
    rw [star_mul, star_one, (show star A = A from hA.isSelfAdjoint)] at h3
    calc star A' = star A' * (A * A') := by rw [h1, mul_one]
      _ = A' := by rw [← mul_assoc, h3, one_mul]
  have hA' : 0 ≤ A' := by
    have := star_left_conjugate_nonneg ((ContinuousLinearMap.nonneg_iff_isPositive).2 hA) A'
    rwa [hs, h2, one_mul] at this
  refine ⟨CFC.sqrt A', ⟨(ContinuousLinearMap.nonneg_iff_isPositive).1 (CFC.sqrt_nonneg _), ?_⟩, ?_⟩
  · rw [CFC.sqrt_mul_sqrt_self A' hA', h2]
  · rintro T ⟨hT, h⟩
    have : T * T = A' := by
      calc T * T = T * T * (A * A') := by rw [h1, mul_one]
        _ = A' := by rw [← mul_assoc, h, one_mul]
    exact (CFC.sqrt_unique this ((ContinuousLinearMap.nonneg_iff_isPositive).2 hT)).symm

end SquareRoot

/-! ### Auxiliary results -/

section Aux

variable {X : Type u}

/-- `entry` with any decidability instance on the index type. -/
private theorem entry_eq [DecidableEq X] (A : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜)) (s t : X) :
    entry A s t = (A (lp.single 2 t (1 : 𝕜)) : X → 𝕜) s := by
  obtain rfl : ‹DecidableEq X› = fun a b ↦ Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  rfl

/-- The entries of the adjoint. -/
private theorem entry_star (A : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜)) (s t : X) :
    entry (star A) s t = conj (entry A t s) := by
  classical
  have h : inner 𝕜 (lp.single 2 s (1 : 𝕜)) (ContinuousLinearMap.adjoint A (lp.single 2 t (1 : 𝕜)))
      = inner 𝕜 (A (lp.single 2 s (1 : 𝕜))) (lp.single 2 t (1 : 𝕜)) :=
    ContinuousLinearMap.adjoint_inner_right _ _ _
  rw [lp.inner_single_left, lp.inner_single_right] at h
  simp only [RCLike.inner_apply, map_one, mul_one, one_mul] at h
  rw [ContinuousLinearMap.star_eq_adjoint]
  exact h

/-- The entry `(s, t)` as a continuous linear functional of the operator. -/
private def entryCLM (s t : X) : (ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜)) →L[𝕜] 𝕜 :=
  (lp.evalCLM 𝕜 (fun _ : X ↦ 𝕜) 2 s).comp
    (open Classical in ContinuousLinearMap.apply 𝕜 (ℓ²(X, 𝕜)) (lp.single 2 t (1 : 𝕜)))

private theorem entryCLM_apply (s t : X) (A : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜)) :
    entryCLM s t A = entry A s t := rfl

/-- The central binomial coefficients `c_n = C(2n, n) / 4ⁿ` of the series of `(1 - x)^{-1/2}`. -/
private def binomCoeff (n : ℕ) : ℝ := n.centralBinom / 4 ^ n

private theorem binomCoeff_nonneg (n : ℕ) : 0 ≤ binomCoeff n := by
  unfold binomCoeff; positivity

private theorem binomCoeff_le_one (n : ℕ) : binomCoeff n ≤ 1 := by
  unfold binomCoeff
  rw [div_le_one (by positivity)]
  have h : n.centralBinom ≤ 4 ^ n := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    refine (Nat.choose_le_two_pow _ _).trans_eq ?_
    rw [pow_mul]; norm_num
  exact_mod_cast h

private theorem sum_binomCoeff_mul (n : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, binomCoeff p.1 * binomCoeff p.2 = 1 := by
  have h : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      binomCoeff p.1 * binomCoeff p.2 = (p.1.centralBinom * p.2.centralBinom : ℕ) / 4 ^ n := by
    intro p hp
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp]
    unfold binomCoeff
    rw [pow_add, div_mul_div_comm, Nat.cast_mul]
  rw [Finset.sum_congr rfl h, ← Finset.sum_div, ← Nat.cast_sum, sum_centralBinom_mul]
  push_cast
  exact div_self (by positivity)

/-- The series `∑ c_n R^n` is a positive square root of `∑ R^n` if `R` is a positive contraction
of norm `< 1`. -/
private theorem exists_series_sqrt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {R : H →L[𝕜] H} (hR : R.IsPositive) (h1 : ‖R‖ < 1) :
    ∃ S : H →L[𝕜] H, HasSum (fun n ↦ (binomCoeff n : 𝕜) • R ^ n) S ∧ S.IsPositive ∧
      S * S * (1 - R) = 1 := by
  have hgeo : Summable fun n ↦ ‖R‖ ^ n := summable_geometric_of_lt_one (norm_nonneg _) h1
  have hle : ∀ n, ‖(binomCoeff n : 𝕜) • R ^ n‖ ≤ ‖R‖ ^ n := by
    intro n
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (binomCoeff_nonneg n)]
    rcases n.eq_zero_or_pos with rfl | hn
    · rw [pow_zero, pow_zero]
      exact (mul_le_mul (binomCoeff_le_one 0) ContinuousLinearMap.norm_id_le (norm_nonneg _)
        zero_le_one).trans_eq (one_mul 1)
    · exact (mul_le_of_le_one_left (norm_nonneg _) (binomCoeff_le_one n)).trans
        (norm_pow_le' R hn)
  have hnorm : Summable fun n ↦ ‖(binomCoeff n : 𝕜) • R ^ n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hgeo
  have hS := hnorm.of_norm.hasSum
  set S := ∑' n, (binomCoeff n : 𝕜) • R ^ n with hSdef
  refine ⟨S, hS, ?_, ?_⟩
  · rw [ContinuousLinearMap.isPositive_def]
    have hsa : IsSelfAdjoint S := by
      refine (hS.star.unique (hS.congr_fun fun n ↦ ?_))
      rw [star_smul, star_pow, (show star R = R from hR.isSelfAdjoint), RCLike.star_def,
        RCLike.conj_ofReal]
    refine ⟨hsa.isSymmetric, fun x ↦ ?_⟩
    have h := (RCLike.reCLM (K := 𝕜)).hasSum
      ((innerSL 𝕜 x).hasSum ((ContinuousLinearMap.apply 𝕜 H x).hasSum hS))
    have h0 : 0 ≤ RCLike.re (inner 𝕜 x (S x)) := by
      refine h.nonneg fun n ↦ ?_
      change 0 ≤ RCLike.re (inner 𝕜 x ((binomCoeff n : 𝕜) • (R ^ n) x))
      rw [inner_smul_right, RCLike.re_ofReal_mul]
      exact mul_nonneg (binomCoeff_nonneg n)
        ((ContinuousLinearMap.IsPositive.pow hR n).re_inner_nonneg_right x)
    rwa [ContinuousLinearMap.reApplyInnerSelf_apply, inner_re_symm]
  · have hsq : S * S = ∑' n, R ^ n := by
      rw [hSdef, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnorm hnorm]
      refine tsum_congr fun n ↦ ?_
      have h : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          ((binomCoeff p.1 : 𝕜) • R ^ p.1) * ((binomCoeff p.2 : 𝕜) • R ^ p.2) =
            ((binomCoeff p.1 * binomCoeff p.2 : ℝ) : 𝕜) • R ^ n := by
        intro p hp
        rw [smul_mul_smul_comm, ← pow_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hp,
          RCLike.ofReal_mul]
      rw [Finset.sum_congr rfl h, ← Finset.sum_smul, ← RCLike.ofReal_sum, sum_binomCoeff_mul,
        RCLike.ofReal_one, one_smul]
    rw [hsq]
    exact geom_series_mul_neg R h1

section SquareRoot

attribute [local instance] ContinuousLinearMap.realAlgebra ContinuousLinearMap.realIsScalarTower

/-- A positive invertible operator with `‖A⁻¹‖ ≤ κ` satisfies `⟪Ax, x⟫ ≥ κ⁻¹ ‖x‖²`. -/
private theorem norm_sq_le_mul_re_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {A A' : H →L[𝕜] H} (hA : A.IsPositive) (h2 : A' * A = 1) {κ : ℝ}
    (hκ : ‖A'‖ ≤ κ) (x : H) : ‖x‖ ^ 2 ≤ κ * RCLike.re (inner 𝕜 (A x) x) := by
  have hA0 : 0 ≤ A := (ContinuousLinearMap.nonneg_iff_isPositive).2 hA
  set S := CFC.sqrt A
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA0
  have hS : star S = S := ((ContinuousLinearMap.nonneg_iff_isPositive).1
    (CFC.sqrt_nonneg _)).isSelfAdjoint
  have hSx : ‖S x‖ ^ 2 = RCLike.re (inner 𝕜 (A x) x) := by
    have h : inner 𝕜 (S x) (S x) = inner 𝕜 (S (S x)) x := by
      have := ContinuousLinearMap.adjoint_inner_left S x (S x)
      rw [← ContinuousLinearMap.star_eq_adjoint, hS] at this
      exact this.symm
    rw [← hSS, @norm_sq_eq_re_inner 𝕜, h]
    rfl
  have hA' : star A' = A' := by
    have h1 : A * star A' = 1 := by
      have := congrArg star h2
      rwa [star_mul, star_one, (show star A = A from hA.isSelfAdjoint)] at this
    exact (left_inv_eq_right_inv h2 h1).symm
  have hAA' : A * A' = 1 := by
    have := congrArg star h2
    rwa [star_mul, star_one, (show star A = A from hA.isSelfAdjoint), hA'] at this
  have hT : ‖A' * S‖ * ‖A' * S‖ = ‖A'‖ := by
    rw [← CStarRing.norm_self_mul_star, star_mul, hS, hA', mul_assoc, ← mul_assoc S, hSS,
      hAA', mul_one]
  have hx : x = (A' * S) (S x) := by
    change x = A' (S (S x))
    have : (A' * (S * S)) x = x := by rw [hSS, h2]; rfl
    exact this.symm
  have h : ‖x‖ ≤ ‖A' * S‖ * ‖S x‖ := by
    conv_lhs => rw [hx]
    exact (A' * S).le_opNorm _
  calc ‖x‖ ^ 2 ≤ (‖A' * S‖ * ‖S x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = ‖A'‖ * ‖S x‖ ^ 2 := by rw [mul_pow, sq ‖A' * S‖, hT]
    _ ≤ κ * RCLike.re (inner 𝕜 (A x) x) := by
      rw [← hSx]; exact mul_le_mul_of_nonneg_right hκ (sq_nonneg _)

end SquareRoot

/-- For a positive invertible `A` with `‖A‖ ≤ b` and `‖A⁻¹‖ ≤ κ`, the operator `1 - A / b` is
positive of norm at most `1 - 1 / (b κ)`. -/
private theorem isPositive_one_sub_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {A A' : H →L[𝕜] H} (hA : A.IsPositive) (h2 : A' * A = 1) {b κ : ℝ}
    (hb : 1 ≤ b) (hκ1 : 1 ≤ κ) (hκ : ‖A'‖ ≤ κ) (hAb : ‖A‖ ≤ b) :
    (1 - ((b⁻¹ : ℝ) : 𝕜) • A).IsPositive ∧ ‖1 - ((b⁻¹ : ℝ) : 𝕜) • A‖ ≤ 1 - 1 / (b * κ) := by
  set R := 1 - ((b⁻¹ : ℝ) : 𝕜) • A
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ1
  have hsa : IsSelfAdjoint R := by
    refine (IsSelfAdjoint.one _).sub (IsSelfAdjoint.smul ?_ hA.isSelfAdjoint)
    exact RCLike.conj_ofReal _
  have hre : ∀ x, RCLike.re (inner 𝕜 (R x) x) =
      ‖x‖ ^ 2 - b⁻¹ * RCLike.re (inner 𝕜 (A x) x) := by
    intro x
    change RCLike.re (inner 𝕜 (x - ((b⁻¹ : ℝ) : 𝕜) • A x) x) = _
    rw [inner_sub_left, inner_smul_left, map_sub, RCLike.conj_ofReal, RCLike.re_ofReal_mul,
      ← norm_sq_eq_re_inner]
  have hup : ∀ x, RCLike.re (inner 𝕜 (A x) x) ≤ b * ‖x‖ ^ 2 := by
    intro x
    refine (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (A.le_of_opNorm_le hAb x) (norm_nonneg _)
  have hR0 : R.IsPositive := by
    rw [ContinuousLinearMap.isPositive_def]
    refine ⟨hsa.isSymmetric, fun x ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, hre, sub_nonneg, inv_mul_le_iff₀ hb0]
    exact hup x
  refine ⟨hR0, ?_⟩
  have hr : 0 ≤ 1 - 1 / (b * κ) := by
    rw [sub_nonneg, div_le_one (mul_pos hb0 hκ0)]
    exact one_le_mul_of_one_le_of_one_le hb hκ1
  have hquad : ∀ x, RCLike.re (inner 𝕜 (R x) x) ≤ (1 - 1 / (b * κ)) * ‖x‖ ^ 2 := by
    intro x
    have h := norm_sq_le_mul_re_inner hA h2 hκ x
    have h' : 1 / (b * κ) * ‖x‖ ^ 2 ≤ b⁻¹ * RCLike.re (inner 𝕜 (A x) x) := by
      rw [one_div, mul_inv, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ hκ0).2 h) (by positivity)
    rw [hre]
    linarith
  -- the norm of a symmetric operator is the supremum of its Rayleigh quotient
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient R hsa.isSymmetric]
  refine ciSup_le fun x ↦ ?_
  have h0 : 0 ≤ RCLike.re (inner 𝕜 (R x) x) := hR0.re_inner_nonneg_left x
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    abs_of_nonneg (div_nonneg h0 (sq_nonneg _))]
  exact div_le_of_le_mul₀ (sq_nonneg _) hr (hquad x)

/-- The decay of the inverse square root, when `‖A‖ ≤ b` and `‖A⁻¹‖ ≤ κ`. -/
private theorem exists_sqrt_hasDecay {N α : ℝ} (hN : 0 < N) (hα : N < α) (B C : ℝ) {b κ : ℝ}
    (hb : 1 ≤ b) (hκ : 1 ≤ κ) :
    ∃ K : ℝ, ∀ (X : Type u) [PseudoMetricSpace X], DecaySummable X N B →
      ∀ A A' : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜), A.IsPositive → HasDecay (entry A) α C →
        A' * A = 1 → ‖A'‖ ≤ κ → ‖A‖ ≤ b →
          ∃ T : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜), T.IsPositive ∧ T * T * A = 1 ∧
            HasDecay (entry T) α K := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hbκ : 0 < b * κ := mul_pos hb0 (zero_lt_one.trans_le hκ)
  have hr1 : 1 - 1 / (b * κ) < 1 := sub_lt_self _ (one_div_pos.2 hbκ)
  obtain ⟨K, q, -, hq0, hq1, hpow⟩ :=
    exists_hasDecay_pow.{u} (𝕜 := 𝕜) hN hα B (1 + C / b) hr1
  refine ⟨K / (1 - q), fun X _ hX A A' hA hAd h2 hκ' hAb ↦ ?_⟩
  obtain ⟨hR, hRn⟩ := isPositive_one_sub_smul hA h2 hb hκ hκ' hAb
  set R := 1 - ((b⁻¹ : ℝ) : 𝕜) • A
  obtain ⟨S, hS, hSpos, hSS⟩ := exists_series_sqrt hR (hRn.trans_lt hr1)
  have hRd : HasDecay (entry R) α (1 + C / b) := by
    intro s t
    have e : entry R s t = entry (1 : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜)) s t -
        ((b⁻¹ : ℝ) : 𝕜) * entry A s t := rfl
    rw [e, add_div]
    refine (norm_sub_le _ _).trans (add_le_add (hasDecay_one α s t) ?_)
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hb0.le), div_eq_inv_mul C,
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hAd s t) (inv_nonneg.2 hb0.le)
  have hRpow := hpow X hX R hRn hRd
  refine ⟨((√b⁻¹ : ℝ) : 𝕜) • S, ?_, ?_, ?_⟩
  · exact hSpos.smul_of_nonneg (RCLike.ofReal_nonneg.2 (Real.sqrt_nonneg _))
  · have h1R : 1 - R = ((b⁻¹ : ℝ) : 𝕜) • A := sub_sub_cancel _ _
    rw [h1R] at hSS
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul] at hSS ⊢
    rw [smul_smul, ← RCLike.ofReal_mul, Real.mul_self_sqrt (inv_nonneg.2 hb0.le)]
    exact hSS
  · intro s t
    have hsum := (entryCLM s t).hasSum hS
    have hgeo := ((hasSum_geometric_of_lt_one hq0.le hq1).mul_left K).div_const
      ((1 + dist s t) ^ α)
    have hSd : ‖entry S s t‖ ≤ K * (1 - q)⁻¹ / (1 + dist s t) ^ α := by
      rw [← entryCLM_apply, ← hsum.tsum_eq]
      refine tsum_of_norm_bounded hgeo fun n ↦ ?_
      rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (binomCoeff_nonneg n),
        entryCLM_apply]
      exact (mul_le_of_le_one_left (norm_nonneg _) (binomCoeff_le_one n)).trans (hRpow n s t)
    change ‖((√b⁻¹ : ℝ) : 𝕜) * entry S s t‖ ≤ _
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv K]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans hSd
    exact Real.sqrt_le_one.2 (inv_le_one_of_one_le₀ hb)

/-- A matrix with decay has norm at most `B C`. -/
private theorem norm_le_of_hasDecay {X : Type u} [PseudoMetricSpace X] {N α B C : ℝ}
    (hα : N ≤ α) (hB : 0 ≤ B) (hC : 0 ≤ C) (hX : DecaySummable X N B)
    {A : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜)} (hA : HasDecay (entry A) α C) : ‖A‖ ≤ B * C := by
  obtain ⟨A₀, h₀, he⟩ := HasDecay.exists_clm hα hB hC hX hA
  rwa [ext_entry he] at h₀

end Aux

/-- **Theorem 2.12**, the inverse square root of a positive matrix. -/
theorem exists_hasDecay_invSqrt {N α : ℝ} (hN : 0 < N) (hα : N < α) (B C κ : ℝ) :
    ∃ K : ℝ, ∀ (X : Type u) [PseudoMetricSpace X], DecaySummable X N B →
      ∀ A T : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜), A.IsPositive → HasDecay (entry A) α C →
        T.IsPositive → T * T * A = 1 → ‖T * T‖ ≤ κ → HasDecay (entry T) α K := by
  set B' := max B 1
  set C' := max C 1
  set κ' := max κ 1
  have hB'0 : 0 ≤ B' := zero_le_one.trans (le_max_right _ _)
  have hC'0 : 0 ≤ C' := zero_le_one.trans (le_max_right _ _)
  have hb : 1 ≤ B' * C' + 1 := le_add_of_nonneg_left (mul_nonneg hB'0 hC'0)
  obtain ⟨K, hK⟩ := exists_sqrt_hasDecay.{u} (𝕜 := 𝕜) hN hα B' C' hb (le_max_right κ 1)
  refine ⟨K, fun X _ hX A T hA hAd hT h1 hTT ↦ ?_⟩
  have hX' : DecaySummable X N B' := fun x F ↦ (hX x F).trans (le_max_left _ _)
  have hAd' : HasDecay (entry A) α C' := hAd.mono (le_max_left _ _)
  have hAn : ‖A‖ ≤ B' * C' + 1 :=
    (norm_le_of_hasDecay hα.le hB'0 hC'0 hX' hAd').trans (le_add_of_nonneg_right zero_le_one)
  have h2 : A * (T * T) = 1 := by
    have := congrArg star h1
    rwa [star_mul, star_mul, star_one, (show star A = A from hA.isSelfAdjoint),
      (show star T = T from hT.isSelfAdjoint)] at this
  obtain ⟨T₀, hT₀, h₀, hd⟩ := hK X hX' A (T * T) hA hAd' h1 (hTT.trans (le_max_left _ _)) hAn
  have : T = T₀ := (existsUnique_invSqrt hA h2 h1).unique ⟨hT, h1⟩ ⟨hT₀, h₀⟩
  rwa [this]

/-- **Theorem 2.12**, the inverse matrix. -/
theorem exists_hasDecay_inverse {N α : ℝ} (hN : 0 < N) (hα : N < α) (B C κ : ℝ) :
    ∃ K : ℝ, ∀ (X : Type u) [PseudoMetricSpace X], DecaySummable X N B →
      ∀ A A' : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜), HasDecay (entry A) α C →
        A * A' = 1 → A' * A = 1 → ‖A'‖ ≤ κ → HasDecay (entry A') α K := by
  set B' := max B 1
  set C' := max C 1
  set κ' := max κ 1
  have hB'0 : 0 ≤ B' := zero_le_one.trans (le_max_right _ _)
  have hC'0 : 0 ≤ C' := zero_le_one.trans (le_max_right _ _)
  have hκ'1 : 1 ≤ κ' := le_max_right _ _
  set CP := 2 ^ (α + 1) * B' * C' * C'
  set b := (B' * C') ^ 2 + 1
  have hb : 1 ≤ b := le_add_of_nonneg_left (sq_nonneg _)
  obtain ⟨K, hK⟩ := exists_sqrt_hasDecay.{u} (𝕜 := 𝕜) hN hα B' CP hb
    (one_le_pow₀ (n := 2) hκ'1)
  refine ⟨2 ^ (α + 1) * B' * (2 ^ (α + 1) * B' * K * K) * C', fun X _ hX A A' hAd h1 h2 hκA ↦ ?_⟩
  have hX' : DecaySummable X N B' := fun x F ↦ (hX x F).trans (le_max_left _ _)
  have hAd' : HasDecay (entry A) α C' := hAd.mono (le_max_left _ _)
  have hAs : HasDecay (entry (star A)) α C' := fun s t ↦ by
    rw [entry_star, RCLike.norm_conj, dist_comm]
    exact hAd' t s
  have hAn := norm_le_of_hasDecay hα.le hB'0 hC'0 hX' hAd'
  set P := star A * A with hPdef
  set P' := A' * star A' with hP'def
  have hP : P.IsPositive := ContinuousLinearMap.isPositive_adjoint_comp_self A
  have h1' : star A' * star A = 1 := by rw [← star_mul, h1, star_one]
  have h2' : star A * star A' = 1 := by rw [← star_mul, h2, star_one]
  have hP'P : P' * P = 1 := by
    rw [hP'def, hPdef, mul_assoc, ← mul_assoc (star A'), h1', one_mul, h2]
  have hPn : ‖P‖ ≤ b := by
    refine (CStarRing.norm_star_mul_self (x := A)).trans_le ?_
    rw [← sq]
    exact (pow_le_pow_left₀ (norm_nonneg _) hAn 2).trans (le_add_of_nonneg_right zero_le_one)
  have hP'n : ‖P'‖ ≤ κ' ^ 2 := by
    refine (CStarRing.norm_self_mul_star (x := A')).trans_le ?_
    rw [← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hκA.trans (le_max_left _ _)) 2
  have hPd : HasDecay (entry P) α CP := hasDecay_mul hN hα.le hX' hAs hAd'
  obtain ⟨T, -, hT, hTd⟩ := hK X hX' P P' hP hPd hP'P hP'n hPn
  have hPP' : P * P' = 1 := by
    rw [hPdef, hP'def, mul_assoc, ← mul_assoc A, h1, one_mul, h2']
  have hTP : T * T = P' := left_inv_eq_right_inv hT hPP'
  have hP'd : HasDecay (entry P') α (2 ^ (α + 1) * B' * K * K) :=
    hTP ▸ hasDecay_mul hN hα.le hX' hTd hTd
  have hA' : P' * star A = A' := by
    rw [hP'def, mul_assoc, h1', mul_one]
  exact hA' ▸ hasDecay_mul hN hα.le hX' hP'd hAs

/-- **Theorem 2.12 (Jaffard).** The inverse of a matrix with decay, and its inverse square root if
it is positive definite, have the same decay and are bounded in `ℓᵖ` for `1 ≤ p ≤ ∞`. The constant
depends only on `N`, `α`, `B`, `C` and the norm `κ` of the inverse in `ℓ²`. -/
theorem theorem2_12 {N α : ℝ} (hN : 0 < N) (hα : N < α) (B C κ : ℝ) :
    ∃ K : ℝ, ∀ (X : Type u) [PseudoMetricSpace X], DecaySummable X N B →
      ∀ A A' : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜), HasDecay (entry A) α C →
        A * A' = 1 → A' * A = 1 → ‖A'‖ ≤ κ →
          HasDecay (entry A') α K ∧ IsLpBounded (entry A') K ∧
          (A.IsPositive → ∃ T : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜), T.IsPositive ∧ T * T = A' ∧
            HasDecay (entry T) α K ∧ IsLpBounded (entry T) K) := by
  set B' := max B 1
  obtain ⟨K₁, hK₁⟩ := exists_hasDecay_inverse.{u} (𝕜 := 𝕜) hN hα B C κ
  obtain ⟨K₂, hK₂⟩ := exists_hasDecay_invSqrt.{u} (𝕜 := 𝕜) hN hα B C κ
  set K := max (max K₁ K₂) (max (B' * K₁) (B' * K₂))
  refine ⟨K, fun X _ hX A A' hAd h1 h2 hκ ↦ ?_⟩
  have hX' : DecaySummable X N B' := fun x F ↦ (hX x F).trans (le_max_left _ _)
  have lpb : ∀ (S : ℓ²(X, 𝕜) →L[𝕜] ℓ²(X, 𝕜)) (L : ℝ), HasDecay (entry S) α L → B' * L ≤ K →
      IsLpBounded (entry S) K := by
    intro S L hS hL p _ f
    obtain ⟨g, hg, hgn⟩ := hS.isLpBounded hα.le hX' p f
    exact ⟨g, hg, hgn.trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))⟩
  have hd := hK₁ X hX A A' hAd h1 h2 hκ
  refine ⟨hd.mono ((le_max_left _ _).trans (le_max_left _ _)),
    lpb A' K₁ hd ((le_max_left _ _).trans (le_max_right _ _)), fun hA ↦ ?_⟩
  obtain ⟨T, ⟨hT, hTA⟩, -⟩ := existsUnique_invSqrt hA h1 h2
  have hTT : T * T = A' := left_inv_eq_right_inv hTA h1
  have hTd := hK₂ X hX A T hA hAd hT hTA (hTT ▸ hκ)
  exact ⟨T, hT, hTT, hTd.mono ((le_max_right _ _).trans (le_max_left _ _)),
    lpb T K₂ hTd ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- The inverse square root of a finite Gram matrix `G ≥ c`, with decay. -/
theorem exists_matrix_invSqrt {N α : ℝ} (hN : 0 < N) (hα : N < α) (B C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, ∀ (n : ℕ) [PseudoMetricSpace (Fin n)], DecaySummable (Fin n) N B →
      ∀ G : Matrix (Fin n) (Fin n) 𝕜, G.IsHermitian →
        (∀ a : Fin n → 𝕜, c * ∑ j, ‖a j‖ ^ 2 ≤ RCLike.re (star a ⬝ᵥ G.mulVec a)) →
        HasDecay (fun i j ↦ G i j) α C →
          ∃ T : Matrix (Fin n) (Fin n) 𝕜, T.IsHermitian ∧ T * G * T = 1 ∧
            HasDecay (fun i j ↦ T i j) α K := by
  set B' := max B 1
  set C' := max C 1
  have hB'0 : 0 ≤ B' := zero_le_one.trans (le_max_right _ _)
  have hC'0 : 0 ≤ C' := zero_le_one.trans (le_max_right _ _)
  obtain ⟨K, hK⟩ := exists_hasDecay_invSqrt.{0} (𝕜 := 𝕜) hN hα B' C' (1 / c)
  refine ⟨K, fun n _ hX G hG hco hGd ↦ ?_⟩
  have hX' : DecaySummable (Fin n) N B' := fun x F ↦ (hX x F).trans (le_max_left _ _)
  have hGd' : HasDecay (fun i j ↦ G i j) α C' := hGd.mono (le_max_left _ _)
  obtain ⟨A, -, hAe⟩ := HasDecay.exists_clm hα.le hB'0 hC'0 hX' hGd'
  have hAG : ∀ (f : ℓ²(Fin n, 𝕜)) (i : Fin n), A f i = G.mulVec (fun j ↦ f j) i := by
    intro f i
    have hf := lp.hasSum_single (E := fun _ : Fin n ↦ 𝕜) (p := 2) ENNReal.ofNat_ne_top f
    have h := (hf.mapL A).mapL (lp.evalCLM 𝕜 (fun _ : Fin n ↦ 𝕜) 2 i)
    refine h.unique ((hasSum_fintype _).congr_fun fun j ↦ ?_) |>.trans rfl
    have hj : (lp.single 2 j (f j) : ℓ²(Fin n, 𝕜)) = f j • lp.single 2 j 1 := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    change (A (lp.single 2 j (f j)) : Fin n → 𝕜) i = G i j * f j
    rw [hj, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_comm, ← entry_eq, hAe i j]
  have hAs : star A = A := by
    refine ext_entry fun s t ↦ ?_
    rw [entry_star, hAe, hAe]
    exact hG.apply s t
  have hco' : ∀ f : ℓ²(Fin n, 𝕜), c * ‖f‖ ^ 2 ≤ RCLike.re (inner 𝕜 (A f) f) := by
    intro f
    have hn : ‖f‖ ^ 2 = ∑ j, ‖f j‖ ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) f
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, tsum_fintype] using h
    have hi : inner 𝕜 f (A f) = star (fun j ↦ f j) ⬝ᵥ G.mulVec (fun j ↦ f j) := by
      rw [lp.inner_eq_tsum, tsum_fintype]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, hAG, mul_comm]
      rfl
    rw [hn, inner_re_symm, hi]
    exact hco _
  have hApos : A.IsPositive := by
    rw [ContinuousLinearMap.isPositive_def]
    refine ⟨(show IsSelfAdjoint A from hAs).isSymmetric, fun f ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply]
    exact (mul_nonneg hc.le (sq_nonneg _)).trans (hco' f)
  have hunit : IsUnit A := by
    refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map A (c := ⟨c, hc.le⟩) hc
      fun f ↦ ?_
    rw [mul_comm]
    exact (hco' f).trans (RCLike.re_le_norm _)
  obtain ⟨u, hu⟩ := hunit
  set A' : ℓ²(Fin n, 𝕜) →L[𝕜] ℓ²(Fin n, 𝕜) := ↑u⁻¹ with hA'def
  have h1 : A * A' = 1 := by rw [← hu, hA'def, Units.mul_inv]
  have h2 : A' * A = 1 := by rw [← hu, hA'def, Units.inv_mul]
  have hA'n : ‖A'‖ ≤ 1 / c := by
    refine A'.opNorm_le_bound (by positivity) fun g ↦ ?_
    have hg : A (A' g) = g := by
      change (A * A') g = g
      rw [h1]; rfl
    have h := (hco' (A' g)).trans ((RCLike.re_le_norm _).trans (norm_inner_le_norm _ _))
    rw [hg] at h
    rcases (norm_nonneg (A' g)).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · rw [one_div, inv_mul_eq_div, le_div_iff₀ hc]
      refine le_of_mul_le_mul_right ?_ h0
      calc ‖A' g‖ * c * ‖A' g‖ = c * ‖A' g‖ ^ 2 := by ring
        _ ≤ ‖g‖ * ‖A' g‖ := h
  obtain ⟨T, ⟨hT, hTA⟩, -⟩ := existsUnique_invSqrt hApos h1 h2
  have hTT : T * T = A' := left_inv_eq_right_inv hTA h1
  have hTd := hK (Fin n) hX' A T hApos (fun s t ↦ by rw [hAe]; exact hGd' s t) hT hTA
    (hTT ▸ hA'n)
  have hAT : A * T = T * A := by
    have hl : A * T * T = 1 := by rw [mul_assoc, hTT, h1]
    have hr : T * (T * A) = 1 := by rw [← mul_assoc, hTA]
    exact left_inv_eq_right_inv hl hr
  have hTAT : T * A * T = 1 := by rw [mul_assoc, hAT, ← mul_assoc, hTA]
  refine ⟨Matrix.of fun i j ↦ entry T i j, ?_, ?_, hTd⟩
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    change conj (entry T j i) = entry T i j
    rw [← entry_star, (show star T = T from hT.isSelfAdjoint)]
  · have hmul : ∀ (S S' : ℓ²(Fin n, 𝕜) →L[𝕜] ℓ²(Fin n, 𝕜)),
        Matrix.of (fun i j ↦ entry S i j) * Matrix.of (fun i j ↦ entry S' i j) =
          Matrix.of fun i j ↦ entry (S * S') i j := by
      intro S S'
      ext i j
      exact (hasSum_fintype _).unique (hasSum_entry_mul S S' i j)
    have hGA : G = Matrix.of fun i j ↦ entry A i j := by
      ext i j
      exact (hAe i j).symm
    rw [hGA, hmul, hmul, hTAT]
    ext i j
    rw [Matrix.one_apply]
    rw [Matrix.of_apply, entry_eq, one_apply_eq_self]
    rw [lp.single_apply, Pi.single_apply]

end UBP
