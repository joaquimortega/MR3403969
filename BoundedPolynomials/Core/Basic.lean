/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BoundedPolynomials.Core.Unitary
public import BoundedPolynomials.Matrix.Jaffard

/-!
# From localized Riesz sequences to bounded orthonormal systems

The last step of the paper (pp. 890–891): if the normalized kernels `b_j` are a Riesz sequence with
a localized Gram matrix `Δ`, then the functions `s_i = ∑_j U_ij ∑_l (Δ^{-1/2})_jl b_l` are
orthonormal and uniformly bounded.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ComplexConjugate Matrix

namespace UBP

universe v

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The quadratic form of the Gram matrix. -/
theorem integral_norm_sum_sq {X ι : Type*} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
    {b : ι → X → 𝕜} (hb : ∀ i j, Integrable (fun x ↦ b i x * conj (b j x)) μ) (a : ι → 𝕜) :
    ((∫ x, ‖∑ j, a j * b j x‖ ^ 2 ∂μ : ℝ) : 𝕜) = a ⬝ᵥ (gramMatrix μ b).mulVec (star a) := by
  have h : ∀ x, ((‖∑ j, a j * b j x‖ ^ 2 : ℝ) : 𝕜) =
      ∑ i, ∑ j, a i * conj (a j) * (b i x * conj (b j x)) := by
    intro x
    rw [RCLike.ofReal_pow, ← RCLike.mul_conj, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul]
    ring
  rw [← integral_ofReal]
  simp only [h]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hb i j).const_mul _]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hb i j).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul]
  simp only [gramMatrix, Matrix.of_apply, Pi.star_apply, RCLike.star_def]
  ring

private theorem isHermitian_gramMatrix {X ι : Type*} [MeasurableSpace X] (μ : Measure X)
    (b : ι → X → 𝕜) : (gramMatrix μ b).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  simp only [gramMatrix, Matrix.of_apply, RCLike.star_def]
  rw [← integral_conj]
  simp only [map_mul, RCLike.conj_conj, mul_comm]

/-- For a positive operator with an orthonormal basis of eigenvectors, bounds of the quadratic
form and bounds of the norm are equivalent: both say that the eigenvalues are in `[c, C]`. -/
private theorem forall_quadratic_iff_forall_norm {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (e : OrthonormalBasis ι 𝕜 E) (ev : ι → ℝ) (he : ∀ i, T (e i) = (ev i : 𝕜) • e i)
    (hev : ∀ i, 0 ≤ ev i) {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) :
    (∀ x, c * ‖x‖ ^ 2 ≤ RCLike.re (inner 𝕜 x (T x)) ∧
        RCLike.re (inner 𝕜 x (T x)) ≤ C * ‖x‖ ^ 2) ↔
      ∀ x, c * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ C * ‖x‖ := by
  have hrepr : ∀ x i, e.repr (T x) i = ev i * e.repr x i := by
    intro x i
    rw [e.repr_apply_apply, e.repr_apply_apply, ← hT, he, inner_smul_left, RCLike.conj_ofReal]
  have hsq : ∀ x, ‖x‖ ^ 2 = ∑ i, ‖e.repr x i‖ ^ 2 := by
    intro x
    rw [← e.repr.norm_map, EuclideanSpace.norm_sq_eq]
  have hq : ∀ x, RCLike.re (inner 𝕜 x (T x)) = ∑ i, ev i * ‖e.repr x i‖ ^ 2 := by
    intro x
    rw [← e.repr.inner_map_map, PiLp.inner_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hrepr, RCLike.inner_apply, mul_assoc, RCLike.mul_conj, ← RCLike.ofReal_pow,
      ← RCLike.ofReal_mul, RCLike.ofReal_re]
  have hTsq : ∀ x, ‖T x‖ ^ 2 = ∑ i, ev i ^ 2 * ‖e.repr x i‖ ^ 2 := by
    intro x
    rw [hsq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hrepr, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs]
  have hnorm : ∀ i, ‖e i‖ = 1 := e.orthonormal.1
  have hle : ∀ (f g : ι → ℝ), (∀ i, f i ≤ g i) → ∀ x : E,
      ∑ i, f i * ‖e.repr x i‖ ^ 2 ≤ ∑ i, g i * ‖e.repr x i‖ ^ 2 := fun f g h x ↦
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)
  have key : ∀ i, (c ≤ ev i ∧ ev i ≤ C) → c ^ 2 ≤ ev i ^ 2 ∧ ev i ^ 2 ≤ C ^ 2 := fun i h ↦
    ⟨pow_le_pow_left₀ hc h.1 2, pow_le_pow_left₀ (hev i) h.2 2⟩
  constructor
  · intro h x
    have hb : ∀ i, c ≤ ev i ∧ ev i ≤ C := by
      intro i
      have := h (e i)
      simpa [he, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm] using this
    constructor
    · refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
      rw [mul_pow, hTsq, hsq, Finset.mul_sum]
      exact hle _ _ (fun i ↦ (key i (hb i)).1) x
    · refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hC (norm_nonneg _)) ?_
      rw [mul_pow, hTsq, hsq, Finset.mul_sum]
      exact hle _ _ (fun i ↦ (key i (hb i)).2) x
  · intro h x
    have hb : ∀ i, c ≤ ev i ∧ ev i ≤ C := by
      intro i
      have := h (e i)
      rwa [he, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hev i), hnorm, mul_one, mul_one,
        mul_one] at this
    rw [hq, hsq, Finset.mul_sum, Finset.mul_sum]
    exact ⟨hle _ _ (fun i ↦ (hb i).1) x, hle _ _ (fun i ↦ (hb i).2) x⟩

/-- The Riesz inequalities say that the Gram matrix is bounded and bounded below in `ℓ²`
(the remark after (2.2)). -/
theorem isRiesz_iff_gramMatrix {X ι : Type*} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
    {b : ι → X → 𝕜} (hb : ∀ i j, Integrable (fun x ↦ b i x * conj (b j x)) μ) {C : ℝ}
    (hC : 0 < C) :
    IsRiesz μ b C ↔ ∀ a : ι → 𝕜,
      C⁻¹ * √(∑ i, ‖a i‖ ^ 2) ≤ √(∑ i, ‖(gramMatrix μ b).mulVec a i‖ ^ 2) ∧
        √(∑ i, ‖(gramMatrix μ b).mulVec a i‖ ^ 2) ≤ C * √(∑ i, ‖a i‖ ^ 2) := by
  classical
  have hG := isHermitian_gramMatrix μ b
  set T := Matrix.toEuclideanLin (gramMatrix μ b) with hTdef
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.2 hG
  have hquad : ∀ a : ι → 𝕜, RCLike.re (inner 𝕜 (WithLp.toLp 2 (star a))
      (T (WithLp.toLp 2 (star a)))) = ∫ x, ‖∑ j, a j * b j x‖ ^ 2 ∂μ := by
    intro a
    rw [hTdef, Matrix.toLpLin_toLp, EuclideanSpace.inner_toLp_toLp, star_star,
      dotProduct_comm, ← integral_norm_sum_sq hb, RCLike.ofReal_re]
  have hnorm : ∀ v : ι → 𝕜, √(∑ i, ‖v i‖ ^ 2) = ‖WithLp.toLp 2 v‖ := fun v ↦ by
    rw [EuclideanSpace.norm_eq]
  have hstar : ∀ a : ι → 𝕜, ∑ j, ‖a j‖ ^ 2 = ‖WithLp.toLp 2 (star a)‖ ^ 2 := fun a ↦ by
    simp only [EuclideanSpace.norm_sq_eq, Pi.star_apply, norm_star]
  set e := hG.eigenvectorBasis
  have he : ∀ i, T (e i) = (hG.eigenvalues i : 𝕜) • e i := by
    intro i
    apply WithLp.ofLp_injective 2
    rw [hTdef, Matrix.toLpLin_apply]
    simp only [e, WithLp.ofLp_smul]
    rw [hG.mulVec_eigenvectorBasis, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  have hev : ∀ i, 0 ≤ hG.eigenvalues i := by
    intro i
    have h := hquad (star (e i).ofLp)
    have h' : hG.eigenvalues i = ∫ x, ‖∑ j, star (e i).ofLp j * b j x‖ ^ 2 ∂μ := by
      rw [star_star, WithLp.toLp_ofLp, he, inner_smul_right, inner_self_eq_norm_sq_to_K,
        e.orthonormal.1] at h
      simpa using h
    rw [h']
    exact integral_nonneg fun x ↦ sq_nonneg _
  have main := forall_quadratic_iff_forall_norm hT e _ he hev (inv_nonneg.2 hC.le) hC.le
  have h1 : IsRiesz μ b C ↔ ∀ x, C⁻¹ * ‖x‖ ^ 2 ≤ RCLike.re (inner 𝕜 x (T x)) ∧
      RCLike.re (inner 𝕜 x (T x)) ≤ C * ‖x‖ ^ 2 := by
    constructor
    · intro h x
      have := h (star x.ofLp)
      rwa [← hquad, hstar, star_star, WithLp.toLp_ofLp] at this
    · intro h a
      rw [← hquad, hstar]
      exact h _
  have h2 : (∀ x, C⁻¹ * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ C * ‖x‖) ↔ ∀ a : ι → 𝕜,
      C⁻¹ * √(∑ i, ‖a i‖ ^ 2) ≤ √(∑ i, ‖(gramMatrix μ b).mulVec a i‖ ^ 2) ∧
        √(∑ i, ‖(gramMatrix μ b).mulVec a i‖ ^ 2) ≤ C * √(∑ i, ‖a i‖ ^ 2) := by
    simp only [hnorm]
    exact ⟨fun h a ↦ h (WithLp.toLp 2 a), fun h x ↦ h x.ofLp⟩
  exact h1.trans (main.trans h2)

/-- The bounded orthonormal system, with a constant that depends only on those of the
hypotheses. The matrix `U` is unitary with entries at most `u / √n`. -/
theorem exists_bounded_orthonormal {N α : ℝ} (hN : 0 < N) (hα : N < α) (A B u : ℝ) {c : ℝ}
    (hc : 0 < c) :
    ∃ K : ℝ, ∀ (X : Type v) [PseudoMetricSpace X] [MeasurableSpace X] (μ : Measure X) (ρ : ℝ),
      0 ≤ ρ → ∀ (n : ℕ) (z : Fin n → X) (b : Fin n → X → 𝕜) (U : Matrix (Fin n) (Fin n) 𝕜),
      U * Uᴴ = 1 → (∀ i j, ‖U i j‖ ≤ u / √n) →
      (∀ i j, Integrable (fun x ↦ b i x * conj (b j x)) μ) →
      (∀ a : Fin n → 𝕜, c * ∑ j, ‖a j‖ ^ 2 ≤ ∫ x, ‖∑ j, a j * b j x‖ ^ 2 ∂μ) →
      (∀ i j, ‖gramMatrix μ b i j‖ ≤ A / (1 + ρ * dist (z i) (z j)) ^ α) →
      (∀ x, ∑ j, 1 / (1 + ρ * dist x (z j)) ^ N ≤ B) →
      (∀ j x, ‖b j x‖ ≤ A * √n / (1 + ρ * dist x (z j)) ^ N) →
      ∃ s : Fin n → X → 𝕜, (∀ i, s i ∈ Submodule.span 𝕜 (Set.range b)) ∧ IsOrthonormal μ s ∧
        ∀ i x, ‖s i x‖ ≤ K := by
  obtain ⟨K₁, hK₁⟩ := exists_matrix_invSqrt (𝕜 := 𝕜) hN hα B A hc
  refine ⟨u * K₁ * A * B ^ 2, ?_⟩
  intro X _ _ μ ρ hρ n z b U hU hUle hint hlow hdec hsum hbd
  let : PseudoMetricSpace (Fin n) :=
    { dist := fun i j ↦ ρ * dist (z i) (z j)
      dist_self := fun i ↦ by simp
      dist_comm := fun i j ↦ by rw [dist_comm]
      dist_triangle := fun i j k ↦ by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) hρ }
  have hX : DecaySummable (Fin n) N B := fun i F ↦
    (Finset.sum_le_univ_sum_of_nonneg (f := fun j ↦ 1 / (1 + ρ * dist (z i) (z j)) ^ N)
      fun j ↦ by positivity).trans (hsum (z i))
  have hquad : ∀ a : Fin n → 𝕜,
      c * ∑ j, ‖a j‖ ^ 2 ≤ RCLike.re (star a ⬝ᵥ (gramMatrix μ b).mulVec a) := by
    intro a
    have h := integral_norm_sum_sq hint (star a)
    rw [star_star] at h
    rw [← h, RCLike.ofReal_re]
    simpa only [Pi.star_apply, norm_star] using hlow (star a)
  obtain ⟨T, hT, hTGT, hTdec⟩ := hK₁ n hX _ (isHermitian_gramMatrix μ b) hquad hdec
  set V := U * T with hV
  have hVG : V * gramMatrix μ b * Vᴴ = 1 := by
    rw [hV, Matrix.conjTranspose_mul, hT.eq]
    calc U * T * gramMatrix μ b * (T * Uᴴ) = U * (T * gramMatrix μ b * T) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hTGT, Matrix.mul_one, hU]
  refine ⟨fun i x ↦ ∑ j, V i j * b j x, fun i ↦ ?_, fun i k ↦ ?_, fun i x ↦ ?_⟩
  · change (fun x ↦ ∑ j, V i j * b j x) ∈ _
    have : (fun x ↦ ∑ j, V i j * b j x) = ∑ j, V i j • b j := by
      ext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [this]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  · have h : ∀ x, (∑ j, V i j * b j x) * conj (∑ l, V k l * b l x) =
        ∑ j, ∑ l, V i j * conj (V k l) * (b j x * conj (b l x)) := by
      intro x
      rw [map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_mul]
      ring
    have h2 : ∫ x, (∑ j, V i j * b j x) * conj (∑ l, V k l * b l x) ∂μ =
        (V * gramMatrix μ b * Vᴴ) i k := by
      simp only [h]
      rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun l _ ↦ (hint j l).const_mul _]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
      rw [Finset.sum_comm (f := fun l j ↦ V i j * gramMatrix μ b j l * star (V k l))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum _ fun l _ ↦ (hint j l).const_mul _]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [integral_const_mul]
      simp only [gramMatrix, Matrix.of_apply, RCLike.star_def]
      ring
    rw [h2, hVG, Matrix.one_apply]
    congr
  · have hn : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast i.pos)
    have hpos : ∀ (y : X) (j : Fin n), 0 < 1 + ρ * dist y (z j) := fun y j ↦ by positivity
    have hu : 0 ≤ u := by
      have := (norm_nonneg _).trans (hUle i i)
      rwa [le_div_iff₀ hn, zero_mul] at this
    have hA : 0 ≤ A := by
      have := (norm_nonneg _).trans (hbd i (z i))
      rw [le_div_iff₀ (Real.rpow_pos_of_pos (hpos _ _) _), zero_mul] at this
      exact nonneg_of_mul_nonneg_left this hn
    have hB : 0 ≤ B := le_trans (Finset.sum_nonneg fun j _ ↦
      div_nonneg zero_le_one (Real.rpow_nonneg (hpos x j).le _)) (hsum x)
    have hK : 0 ≤ K₁ := by
      have := (norm_nonneg _).trans (hTdec i i)
      rwa [dist_self, add_zero, Real.one_rpow, div_one] at this
    have hcol : ∀ l, ∑ j, ‖T j l‖ ≤ K₁ * B := by
      intro l
      refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_) (le_trans (le_of_eq
        (Finset.mul_sum Finset.univ (fun j ↦ 1 / (1 + ρ * dist (z l) (z j)) ^ N) K₁).symm)
        (mul_le_mul_of_nonneg_left (hsum (z l)) hK))
      refine (hTdec j l).trans ?_
      change K₁ / (1 + ρ * dist (z j) (z l)) ^ α ≤ K₁ * (1 / (1 + ρ * dist (z l) (z j)) ^ N)
      rw [dist_comm, mul_one_div]
      refine div_le_div_of_nonneg_left hK (Real.rpow_pos_of_pos (hpos _ _) _) ?_
      exact Real.rpow_le_rpow_of_exponent_le
        (le_add_of_nonneg_right (mul_nonneg hρ dist_nonneg)) hα.le
    have hVle : ∀ l, ‖V i l‖ ≤ u / √n * (K₁ * B) := by
      intro l
      rw [hV, Matrix.mul_apply]
      calc ‖∑ j, U i j * T j l‖ ≤ ∑ j, u / √n * ‖T j l‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hUle i j) (norm_nonneg _)
        _ ≤ u / √n * (K₁ * B) := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (hcol l) (div_nonneg hu hn.le)
    have hbsum : ∑ l, ‖b l x‖ ≤ A * √n * B := by
      refine le_trans (Finset.sum_le_sum fun l _ ↦ (hbd l x).trans_eq (mul_one_div _ _).symm) ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum x) (mul_nonneg hA hn.le)
    calc ‖∑ l, V i l * b l x‖ ≤ ∑ l, u / √n * (K₁ * B) * ‖b l x‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hVle l) (norm_nonneg _)
      _ ≤ u / √n * (K₁ * B) * (A * √n * B) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hbsum
            (mul_nonneg (div_nonneg hu hn.le) (mul_nonneg hK hB))
      _ = u * K₁ * A * B ^ 2 := by
          field_simp

end UBP
