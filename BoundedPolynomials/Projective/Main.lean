/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BoundedPolynomials.Complex.Main
public import BoundedPolynomials.Projective.Hyperplane
public import BoundedPolynomials.Projective.Volume
public import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Corollary 2.2

Homogeneous holomorphic polynomials on `ℂᵐ`, with the scalar product of `H²(𝔹_m)`: Corollary 2.2
of J. Marzo and J. Ortega-Cerdà, *Uniformly bounded orthonormal polynomials on the sphere*,
Bull. London Math. Soc. 47 (2015).

For `m = n + 1 ≥ 2` one applies Theorem 2.1 to the powers of the hyperplane bundle on `ℂℙⁿ` with
the Fubini–Study volume, identifies the sections with homogeneous polynomials and pulls the
orthonormality back to the sphere by the Hopf map.

## Implementation notes

* For `m = 1` (dimension `0`, not covered by `theorem2_1`) the single polynomial `z ^ k` is used.
* To transport the orthonormality one needs that `val s_i * conj (val s_j)` is measurable; it is
  continuous because the Hopf map is a quotient map (CORRECTION).
* NOTEBOOK: the paper's Corollary 2.2 says "for all `m, k ≥ 1` there is a constant `C_ε`"; the
  constant depends on `m` and `ε` but not on `k`.
-/

@[expose] public noncomputable section

open MeasureTheory Module Bundle FM
open scoped ContDiff Manifold LinearAlgebra.Projectivization ComplexConjugate

namespace UBP

private theorem continuous_eval_sphere {m : ℕ} (P : MvPolynomial (Fin m) ℂ) :
    Continuous fun v : CSph m ↦ P.eval (v : EuclideanSpace ℂ (Fin m)) :=
  (MvPolynomial.continuous_eval P).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal)

private theorem sum_norm_sq_sphere {m : ℕ} (v : CSph m) :
    ∑ j, ‖WithLp.ofLp (v : EuclideanSpace ℂ (Fin m)) j‖ ^ 2 = 1 := by
  rw [← EuclideanSpace.norm_sq_eq (v : EuclideanSpace ℂ (Fin m)),
    mem_sphere_zero_iff_norm.1 v.property, one_pow]

/-- Corollary 2.2 for `m ≥ 2`, from Theorem 2.1 on `ℂℙⁿ`. -/
private theorem corollary2_2_of_pos {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ k : ℕ, ∃ (r : ℕ) (p : Fin r → MvPolynomial (Fin (n + 1)) ℂ),
      (∀ i, (p i).IsHomogeneous k) ∧
      IsOrthonormal (sphereMeasure (n + 1))
        (fun i (z : CSph (n + 1)) ↦ (p i).eval (z : EuclideanSpace ℂ (Fin (n + 1)))) ∧
      (1 - ε) * finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ k) ≤ r ∧
      ∀ i (z : CSph (n + 1)), ‖(p i).eval (z : EuclideanSpace ℂ (Fin (n + 1)))‖ ≤ C := by
  obtain ⟨g, c, hc, hV⟩ := exists_metric n
  let _ : RiemannianBundle (fun x : CPn n ↦ TangentSpace 𝓘(ℝ, Cn n) x) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨C, h⟩ := theorem2_1 hn hV (isPositive_hyperplaneBundle n) hε
  refine ⟨√c * C, fun k ↦ ?_⟩
  obtain ⟨r, s, hs, ho, hr, hb⟩ := h k
  obtain ⟨e, he⟩ := exists_polyEquiv n k
  let P : Fin r → MvPolynomial (Fin (n + 1)) ℂ := fun i ↦ (e ⟨s i, hs i⟩).val
  have hval : ∀ i j (v : CSph (n + 1)),
      ((hyperplaneBundle n).pow k).val (s i) (hopf n v) *
        conj (((hyperplaneBundle n).pow k).val (s j) (hopf n v)) =
      (P i).eval (v : EuclideanSpace ℂ (Fin (n + 1))) *
        conj ((P j).eval (v : EuclideanSpace ℂ (Fin (n + 1)))) := fun i j v ↦
    val_mul_conj_val (fun l w hw hl ↦ he ⟨s i, hs i⟩ l w hw hl)
      (fun l w hw hl ↦ he ⟨s j, hs j⟩ l w hw hl) _ (ofLp_sphere_ne_zero v) (sum_norm_sq_sphere v)
  have hnorm : ∀ i (v : CSph (n + 1)), ‖(P i).eval (v : EuclideanSpace ℂ (Fin (n + 1)))‖ =
      ‖((hyperplaneBundle n).pow k).val (s i) (hopf n v)‖ := fun i v ↦ by
    have h := congrArg (‖·‖) (hval i i v)
    simp only [norm_mul, RCLike.norm_conj] at h
    exact ((mul_self_inj (norm_nonneg _) (norm_nonneg _)).1 h).symm
  -- the products are continuous since the Hopf map is a quotient map
  have hmeas : ∀ i j, AEStronglyMeasurable
      (fun x ↦ ((hyperplaneBundle n).pow k).val (s i) x *
        conj (((hyperplaneBundle n).pow k).val (s j) x))
      ((sphereMeasure (n + 1)).map (hopf n)) := fun i j ↦ by
    refine Continuous.aestronglyMeasurable ((isQuotientMap_hopf n).continuous_iff.2 ?_)
    exact ((continuous_eval_sphere (P i)).mul
      (Complex.continuous_conj.comp (continuous_eval_sphere (P j)))).congr
        fun v ↦ (hval i j v).symm
  refine ⟨r, fun i ↦ (√c : ℂ) • P i, fun i ↦ ?_, fun i j ↦ ?_, ?_, fun i z ↦ ?_⟩
  · exact (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ k).smul_mem _
      (e ⟨s i, hs i⟩).property
  · have h := ho i j
    rw [integral_smul_measure, integral_map (continuous_hopf n).measurable.aemeasurable
      (hmeas i j)] at h
    simp only [hval] at h
    rw [← h, ENNReal.toReal_ofReal hc.le, ← integral_smul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    have hsq : ((√c : ℝ) : ℂ) * ((√c : ℝ) : ℂ) = c := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc.le]
    simp only [MvPolynomial.smul_eval, map_mul, Complex.conj_ofReal, Complex.real_smul]
    rw [← hsq]
    ring
  · rw [← e.finrank_eq]
    exact hr
  · rw [MvPolynomial.smul_eval, norm_mul, hnorm, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hb i _) (Real.sqrt_nonneg _)

/-- Corollary 2.2 for `m = 1`: the polynomial `z ^ k`. -/
private theorem corollary2_2_one {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ k : ℕ, ∃ (r : ℕ) (p : Fin r → MvPolynomial (Fin 1) ℂ),
      (∀ i, (p i).IsHomogeneous k) ∧
      IsOrthonormal (sphereMeasure 1)
        (fun i (z : CSph 1) ↦ (p i).eval (z : EuclideanSpace ℂ (Fin 1))) ∧
      (1 - ε) * finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin 1) ℂ k) ≤ r ∧
      ∀ i (z : CSph 1), ‖(p i).eval (z : EuclideanSpace ℂ (Fin 1))‖ ≤ C := by
  have hz : ∀ z : CSph 1, ‖(z : EuclideanSpace ℂ (Fin 1)) 0‖ = 1 := fun z ↦ by
    have h := sum_norm_sq_sphere z
    rw [Fin.sum_univ_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  refine ⟨1, fun k ↦ ⟨1, fun _ ↦ MvPolynomial.X 0 ^ k,
    fun _ ↦ MvPolynomial.isHomogeneous_X_pow 0 k, fun i j ↦ ?_, ?_, fun i z ↦ ?_⟩⟩
  · have h : ∀ z : CSph 1,
        MvPolynomial.eval (z : EuclideanSpace ℂ (Fin 1)) (MvPolynomial.X 0 ^ k) *
          conj (MvPolynomial.eval (z : EuclideanSpace ℂ (Fin 1)) (MvPolynomial.X 0 ^ k)) = 1 :=
      fun z ↦ by
        rw [Complex.mul_conj']
        simp [hz z]
    simp only [h]
    simp [Subsingleton.elim i j]
  · rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose]
    simp [hε.le]
  · simp [hz z]

/-- **Corollary 2.2.** Orthonormal homogeneous polynomials of degree `k` in `m` complex variables,
uniformly bounded on the sphere, and in number at least `(1 - ε)` times the dimension. -/
theorem corollary2_2 {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ k : ℕ, ∃ (n : ℕ) (p : Fin n → MvPolynomial (Fin m) ℂ),
      (∀ i, (p i).IsHomogeneous k) ∧
      IsOrthonormal (sphereMeasure m)
        (fun i (z : CSph m) ↦ (p i).eval (z : EuclideanSpace ℂ (Fin m))) ∧
      (1 - ε) * finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin m) ℂ k) ≤ n ∧
      ∀ i (z : CSph m), ‖(p i).eval (z : EuclideanSpace ℂ (Fin m))‖ ≤ C := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact corollary2_2_one hε
  · exact corollary2_2_of_pos hn hε

end UBP
