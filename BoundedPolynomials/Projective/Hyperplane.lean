/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BoundedPolynomials.Projective.Space
public import FeketeManifolds.Geometry.Curvature
public import FeketeManifolds.Geometry.Positive.Basic
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Sections

/-!
# The hyperplane bundle `𝒪(1)` with the Fubini–Study metric

The transition functions are `v_j / v_i` and the weights `φ_i = log (∑ |v_j|² / |v_i|²)`. The
sections of the `k`-th power are the homogeneous polynomials of degree `k`.

The file constructs `hyperplaneBundle n`, proves that its curvature is positive, identifies the
sections of its `k`-th power with the homogeneous polynomials (`exists_polyEquiv`) and computes the
pointwise scalar product of two sections on unit vectors (`val_mul_conj_val`). These are the facts
needed to apply Theorem 2.1 in the proof of Corollary 2.2 of J. Marzo and J. Ortega-Cerdà,
*Uniformly bounded orthonormal polynomials on the sphere*, Bull. London Math. Soc. 47 (2015).

## Implementation notes

* The curvature of the Fubini–Study weight is computed directly from the second derivative of
  `log (1 + ‖z‖²)`, without restriction to real lines (SIMPLIFICATION).
* `exists_polyEquiv` goes through Tau Ceti's `Projectivization.holomorphicTwistSectionsEquiv`
  (SIMPLIFICATION). The inverse direction puts the value `0` outside the chart with an explicit
  `if`, because for `k = 0` the quotient `P / v_i ^ 0` is not `0` (CORRECTION).
-/

@[expose] public noncomputable section

open Bundle FM Module
open scoped ContDiff Manifold LinearAlgebra.Projectivization ComplexConjugate Topology

namespace UBP

/-- The quotient of two homogeneous coordinates does not depend on the representative. -/
private theorem mk_rep_div {n : ℕ} (i j : Fin (n + 1)) (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) :
    (Projectivization.mk ℂ v hv).rep j / (Projectivization.mk ℂ v hv).rep i = v j / v i := by
  simp

private theorem rep_div_eq_twistTransition {n : ℕ} (i j : Fin (n + 1)) (x : CPn n) :
    x.rep j / x.rep i = Projectivization.twistTransition 1 j i x := by
  simp [Projectivization.twistTransition_def]

/-- The quotient `v_j / v_i` is holomorphic where both coordinates do not vanish. -/
theorem mdifferentiableOn_rep_div {n : ℕ} (i j : Fin (n + 1)) :
    MDifferentiableOn 𝓘(ℂ, Cn n) 𝓘(ℂ) (fun x : CPn n ↦ x.rep j / x.rep i)
      (Projectivization.affineOpen i ∩ Projectivization.affineOpen j) := by
  rw [mdifferentiableOn_iff ((Projectivization.isOpen_affineOpen i).inter
    (Projectivization.isOpen_affineOpen j)), Set.inter_comm]
  simp only [rep_div_eq_twistTransition]
  exact (Projectivization.contMDiffOn_twistTransition 1 j i 1).mdifferentiableOn one_ne_zero

/-- The weight `log (∑ |v_j|² / |v_i|²)` is smooth on the `i`-th affine open set. -/
theorem contMDiffOn_log_sum {n : ℕ} (i : Fin (n + 1)) :
    ContMDiffOn 𝓘(ℝ, Cn n) 𝓘(ℝ) ∞
      (fun x : CPn n ↦ Real.log (∑ j, ‖x.rep j / x.rep i‖ ^ 2))
      (Projectivization.affineOpen i) := by
  have hc (k : Fin (n + 1)) : ContDiffOn ℝ ∞ (fun v : Fin (n + 1) → ℂ ↦ v k) {v | v i ≠ 0} :=
    (contDiff_apply ℝ (fun _ : Fin (n + 1) ↦ ℂ) k).contDiffOn
  refine contMDiffOn_of_mk (g := fun v ↦ Real.log (∑ j, ‖v j / v i‖ ^ 2)) ?_
    fun v hv _ ↦ by simp only [mk_rep_div]
  refine ContDiffOn.log (ContDiffOn.sum fun j _ ↦ ContDiffOn.norm_sq ℂ
    (f := fun v : Fin (n + 1) → ℂ ↦ v j / v i) ?_) fun v hv ↦ ?_
  · simp only [div_eq_mul_inv]
    exact (hc j).mul ((hc i).inv fun _ hv ↦ hv)
  · have h : ‖v i / v i‖ ^ 2 ≤ ∑ j, ‖v j / v i‖ ^ 2 :=
      Finset.single_le_sum (f := fun j ↦ ‖v j / v i‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i)
    rw [div_self hv, norm_one, one_pow] at h
    exact (zero_lt_one.trans_le h).ne'

/-- The change of weight between two affine open sets. -/
theorem log_sum_sub_log_sum {n : ℕ} (i j : Fin (n + 1)) (x : CPn n)
    (hi : x.rep i ≠ 0) (hj : x.rep j ≠ 0) :
    Real.log (∑ l, ‖x.rep l / x.rep i‖ ^ 2) - Real.log (∑ l, ‖x.rep l / x.rep j‖ ^ 2) =
      Real.log (‖x.rep j / x.rep i‖ ^ 2) := by
  have hs : 0 < ∑ l, ‖x.rep l‖ ^ 2 := lt_of_lt_of_le (by positivity : 0 < ‖x.rep i‖ ^ 2)
    (Finset.single_le_sum (f := fun l ↦ ‖x.rep l‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i))
  simp only [norm_div, div_pow, ← Finset.sum_div]
  rw [Real.log_div hs.ne' (by positivity), Real.log_div hs.ne' (by positivity),
    Real.log_div (by positivity) (by positivity)]
  ring

/-- The bundle `𝒪(1)` on `ℂℙⁿ` with the Fubini–Study metric. -/
def hyperplaneBundle (n : ℕ) : HermitianLineBundle n (CPn n) where
  ι := Fin (n + 1)
  U i := Projectivization.affineOpen i
  g i j x := x.rep j / x.rep i
  φ i x := Real.log (∑ j, ‖x.rep j / x.rep i‖ ^ 2)
  isOpen_U := Projectivization.isOpen_affineOpen
  exists_mem_U := Projectivization.exists_mem_affineOpen
  mdifferentiableOn_g i j := mdifferentiableOn_rep_div i j
  g_self i x hx := div_self ((Projectivization.mem_affineOpen_iff i x).1 hx)
  g_mul i j k x hx := by
    have hi := (Projectivization.mem_affineOpen_iff i x).1 hx.left.left
    have hj := (Projectivization.mem_affineOpen_iff j x).1 hx.left.right
    field_simp
  contMDiffOn_φ i := contMDiffOn_log_sum i
  φ_sub i j x hx := log_sum_sub_log_sum i j x ((Projectivization.mem_affineOpen_iff i x).1 hx.left)
    ((Projectivization.mem_affineOpen_iff j x).1 hx.right)

variable {n : ℕ}

/-- The Levi form at `z` only depends on the germ at `z`. Copied from the private lemma of
`FeketeManifolds/Dbar/Local.lean`. -/
private theorem levi_congr {u v : Cn n → ℝ} {z : Cn n} (h : u =ᶠ[𝓝 z] v) (w : Cn n) :
    levi u z w = levi v z w := by
  unfold levi hess
  rw [h.fderiv.fderiv_eq]

/-- The second derivative of `log (1 + ‖z‖²)` in the direction `w`. -/
private theorem hess_log_one_add_norm_sq (z w : Cn n) :
    hess (fun z ↦ Real.log (1 + ‖z‖ ^ 2)) z w w =
      2 * ‖w‖ ^ 2 / (1 + ‖z‖ ^ 2) - (2 * inner ℝ z w) ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 := by
  have hf : ∀ z : Cn n, HasFDerivAt (fun z : Cn n ↦ 1 + ‖z‖ ^ 2) (2 • (innerSL ℝ z)) z :=
    fun z ↦ (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add 1
  have h2 : fderiv ℝ (fun z : Cn n ↦ Real.log (1 + ‖z‖ ^ 2)) =
      fun z ↦ (1 + ‖z‖ ^ 2)⁻¹ • (2 • (innerSL ℝ z)) :=
    funext fun z ↦ ((hf z).log (by positivity)).fderiv
  have hq : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have h3 : HasFDerivAt (fun z : Cn n ↦ (1 + ‖z‖ ^ 2)⁻¹ • (2 • (innerSL ℝ z))) _ z :=
    ((hasDerivAt_inv hq.ne').comp_hasFDerivAt z (hf z)).smul
      ((innerSL ℝ : Cn n →L[ℝ] Cn n →L[ℝ] ℝ).hasFDerivAt.const_smul (2 : ℕ))
  have h9 : (innerSL ℝ : Cn n →L[ℝ] Cn n →L[ℝ] ℝ) w w = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
  unfold hess
  rw [h2, h3.fderiv]
  simp only [Function.comp_apply, neg_smul, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, neg_apply, coe_innerSL_apply, nsmul_eq_mul,
    Nat.cast_ofNat, smul_eq_mul, h9]
  field_simp
  ring

/-- The Levi form of the Fubini–Study weight `log (1 + ‖z‖²)` is positive. -/
private theorem levi_log_one_add_norm_sq_pos (z v : Cn n) (hv : v ≠ 0) :
    0 < levi (fun z ↦ Real.log (1 + ‖z‖ ^ 2)) z v := by
  have h5 : ∀ w : Cn n, inner ℝ z w = (inner ℂ z w).re := fun w ↦ by
    simp [PiLp.inner_apply, Complex.inner, Complex.re_sum]
  have h6 : (inner ℂ z (Complex.I • v)).re = -(inner ℂ z v).im := by simp [inner_smul_right]
  have h7 : (inner ℂ z v).re ^ 2 + (inner ℂ z v).im ^ 2 ≤ (‖z‖ * ‖v‖) ^ 2 :=
    calc _ = ‖(inner ℂ z v : ℂ)‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) z v) 2
  have h8 : 0 < ‖v‖ := norm_pos_iff.2 hv
  unfold levi
  rw [hess_log_one_add_norm_sq, hess_log_one_add_norm_sq, h5, h5, h6, norm_smul, Complex.norm_I,
    one_mul]
  set q := 1 + ‖z‖ ^ 2 with hq
  have hq0 : 0 < q := by positivity
  have : (2 * ‖v‖ ^ 2 / q - (2 * (inner ℂ z v).re) ^ 2 / q ^ 2 +
      (2 * ‖v‖ ^ 2 / q - (2 * -(inner ℂ z v).im) ^ 2 / q ^ 2)) / 4 =
      (q * ‖v‖ ^ 2 - ((inner ℂ z v).re ^ 2 + (inner ℂ z v).im ^ 2)) / q ^ 2 := by
    field_simp
    ring
  rw [this]
  refine div_pos ?_ (by positivity)
  rw [hq]
  nlinarith [sq_nonneg (‖z‖ * ‖v‖), pow_pos h8 2]

/-- The curvature of `𝒪(1)` is positive. -/
theorem isPositive_hyperplaneBundle (n : ℕ) : (hyperplaneBundle n).IsPositive := by
  intro x i' hi v hv
  obtain ⟨i, rfl⟩ : ∃ i : Fin (n + 1), i = i' := ⟨i', rfl⟩
  change x ∈ Projectivization.affineOpen i at hi
  set j := (Projectivization.exists_mem_affineOpen x).choose with hj
  have hch : chartAt (Cn n) x = affineChartCn j := rfl
  -- `l z` is the `i`-th homogeneous coordinate of the point with chart coordinates `z`
  set w : Cn n → Fin (n + 1) → ℂ := fun z ↦
    Fin.insertNth (α := fun _ ↦ ℂ) j 1 (EuclideanSpace.equiv (Fin n) ℂ z) with hw
  set l : Cn n → ℂ := fun z ↦ w z i with hl
  have hsymm : ∀ z, (affineChartCn j).symm z =
      Projectivization.mk ℂ (w z) (Fin.insertNth_one_ne_zero j _) := fun z ↦ by
    simp [affineChartCn, hw]
  have hlC : ContDiff ℂ 2 l := contDiff_pi.1 ((contDiff_const (c := (1 : ℂ))).finInsertNth
    (F := fun _ ↦ ℂ) j (EuclideanSpace.equiv (Fin n) ℂ).contDiff) i
  have hld : Differentiable ℂ l := hlC.differentiable two_ne_zero
  have hφ : ∀ z, l z ≠ 0 → ((hyperplaneBundle n).φ i ∘ (affineChartCn j).symm) z =
      Real.log (1 + ‖z‖ ^ 2) + (-1) * Real.log (‖l z‖ ^ 2) := fun z hz ↦ by
    have h1 : ∑ k, ‖w z k‖ ^ 2 = 1 + ‖z‖ ^ 2 := by
      rw [Fin.sum_univ_succAbove _ j, EuclideanSpace.norm_sq_eq z]
      simp [hw]
    change Real.log (∑ k, ‖((affineChartCn j).symm z).rep k /
      ((affineChartCn j).symm z).rep i‖ ^ 2) = _
    simp only [hsymm, mk_rep_div]
    simp only [norm_div, div_pow, ← Finset.sum_div, h1]
    rw [Real.log_div (by positivity) (pow_ne_zero 2 (norm_ne_zero_iff.2 hz))]
    simp only [hl]
    ring
  have hl0 : l (affineChartCn j x) ≠ 0 := by
    have h1 : (affineChartCn j).symm (affineChartCn j x) = x :=
      (affineChartCn j).left_inv (mem_chart_source (Cn n) x)
    rw [← h1, hsymm] at hi
    exact (Projectivization.mk_mem_affineOpen_iff i _ (Fin.insertNth_one_ne_zero j _)).1 hi
  unfold HermitianLineBundle.curvature
  rw [hch]
  have hev : ∀ᶠ z in 𝓝 (affineChartCn j x), l z ≠ 0 :=
    hld.continuous.continuousAt.eventually_ne hl0
  rw [levi_congr (hev.mono fun z hz ↦ hφ z hz) v]
  have hc1 : ContDiffAt ℝ 2 (fun z : Cn n ↦ Real.log (1 + ‖z‖ ^ 2)) (affineChartCn j x) :=
    (contDiffAt_const.add (contDiff_norm_sq ℝ).contDiffAt).log (by positivity)
  have hc2 : ContDiffAt ℝ 2 (fun z ↦ Real.log (‖l z‖ ^ 2)) (affineChartCn j x) :=
    ((hlC.restrict_scalars ℝ).norm_sq ℂ).contDiffAt.log (pow_ne_zero 2 (norm_ne_zero_iff.2 hl0))
  rw [FM.levi_add hc1 (contDiffAt_const.mul hc2), FM.levi_const_mul hc2,
    FM.levi_log_norm_sq (.of_forall fun z ↦ hld z) hl0]
  simpa using levi_log_one_add_norm_sq_pos _ v hv

/-- A section of `𝒪(k)`, read in the frame of `twistCore`, is a holomorphic section in the sense
of Tau Ceti. -/
private def toTwist (n k : ℕ) : ((hyperplaneBundle n).pow k).sections →ₗ[ℂ]
    Projectivization.holomorphicTwistSections n (k : ℤ) where
  toFun s := ⟨fun x ↦ s.val ((Projectivization.twistCore (𝕜 := ℂ) (k : ℤ)).indexAt x) x, by
    rw [Projectivization.mem_holomorphicTwistSections,
      Projectivization.mdifferentiable_section_twistCore_iff]
    intro j
    have h := s.property.1 j
    rw [mdifferentiableOn_iff (((hyperplaneBundle n).pow k).isOpen_U j)] at h
    refine h.congr fun x hx ↦ ?_
    rw [s.property.2.1 j ((Projectivization.twistCore (𝕜 := ℂ) (k : ℤ)).indexAt x) x
      ⟨hx, Projectivization.mem_affineOpen_twistCore_indexAt (k : ℤ) x⟩,
      Projectivization.twistTransition_def, zpow_natCast]
    rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem toTwist_injective (n k : ℕ) : Function.Injective (toTwist n k) := by
  intro s t h
  refine Subtype.ext (funext fun j ↦ funext fun x ↦ ?_)
  have h1 := congrFun (congrArg Subtype.val h) x
  change s.val _ x = t.val _ x at h1
  by_cases hx : x ∈ Projectivization.affineOpen j
  · have hi := Projectivization.mem_affineOpen_twistCore_indexAt (𝕜 := ℂ) (k : ℤ) x
    rw [s.property.2.1 j _ x ⟨hx, hi⟩, t.property.2.1 j _ x ⟨hx, hi⟩, h1]
  · rw [s.property.2.2 j x hx, t.property.2.2 j x hx]

open Classical in
private theorem toTwist_surjective (n k : ℕ) : Function.Surjective (toTwist n k) := by
  intro σ
  have hσ := (Projectivization.mdifferentiable_section_twistCore_iff _ _).1
    (Projectivization.mem_holomorphicTwistSections.1 σ.property)
  refine ⟨⟨fun j x ↦ if x ∈ Projectivization.affineOpen j then
    Projectivization.twistTransition (k : ℤ)
      ((Projectivization.twistCore (𝕜 := ℂ) (k : ℤ)).indexAt x) j x * σ.val x else 0,
    ?_, ?_, ?_⟩, ?_⟩
  · intro j
    rw [mdifferentiableOn_iff (((hyperplaneBundle n).pow k).isOpen_U j)]
    exact (hσ j).congr fun x hx ↦ ite_eq_left hx
  · rintro i j x ⟨hi, hj⟩
    change x ∈ Projectivization.affineOpen i at hi
    change x ∈ Projectivization.affineOpen j at hj
    simp only [ite_eq_left hi, ite_eq_left hj, ← mul_assoc]
    congr 1
    refine (Projectivization.twistTransition_mul_twistTransition (k : ℤ)
      ((Projectivization.twistCore (𝕜 := ℂ) (k : ℤ)).indexAt x) i hj).symm.trans ?_
    congr 1
    exact (Projectivization.twistTransition_def _ _ _ _).trans (zpow_natCast _ _)
  · intro j x hx
    exact ite_eq_right hx
  · refine Subtype.ext (funext fun x ↦ ?_)
    have hi := Projectivization.mem_affineOpen_twistCore_indexAt (𝕜 := ℂ) (k : ℤ) x
    change (if _ then _ else _) = _
    refine (ite_eq_left hi).trans ?_
    exact (congrArg (· * σ.val x) (Projectivization.twistTransition_self _ hi)).trans (one_mul _)

/-- The sections of `𝒪(k)` are the homogeneous polynomials of degree `k`. -/
theorem exists_polyEquiv (n k : ℕ) :
    ∃ e : ((hyperplaneBundle n).pow k).sections ≃ₗ[ℂ]
        MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ k,
      ∀ (s : ((hyperplaneBundle n).pow k).sections) (i : Fin (n + 1)) (v : Fin (n + 1) → ℂ)
        (hv : v ≠ 0), v i ≠ 0 → s.val i (.mk ℂ v hv) =
          MvPolynomial.eval v (e s : MvPolynomial (Fin (n + 1)) ℂ) / v i ^ k := by
  refine ⟨(LinearEquiv.ofBijective (toTwist n k)
    ⟨toTwist_injective n k, toTwist_surjective n k⟩).trans
    (Projectivization.holomorphicTwistSectionsEquiv n k), fun s i v hv hi ↦ ?_⟩
  set P := Projectivization.holomorphicTwistSectionsEquiv n k (toTwist n k s) with hP
  change _ = MvPolynomial.eval v P.val / _
  set x := Projectivization.mk ℂ v hv
  have h1 : Projectivization.homogeneousSection k P.val x =
      s.val ((Projectivization.twistCore (𝕜 := ℂ) (k : ℤ)).indexAt x) x := by
    rw [hP, Projectivization.homogeneousSection_holomorphicTwistSectionsEquiv_apply]
    rfl
  have hxi : x ∈ Projectivization.affineOpen i :=
    (Projectivization.mk_mem_affineOpen_iff i v hv).2 hi
  rw [s.property.2.1 i ((Projectivization.twistCore (𝕜 := ℂ) (k : ℤ)).indexAt x) x
    ⟨hxi, Projectivization.mem_affineOpen_twistCore_indexAt (k : ℤ) x⟩, ← h1]
  have h2 := Projectivization.twistTransition_mul_homogeneousSection k P.val i x
  rw [Projectivization.twistTransition_def, zpow_natCast] at h2
  refine Eq.trans h2 ?_
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  have hhom : MvPolynomial.IsHomogeneous P.val k := P.property
  have h3 : MvPolynomial.eval (a • v) P.val = (a : ℂ) ^ k * MvPolynomial.eval v P.val :=
    hhom.eval_smul (a : ℂ) v
  rw [← ha, h3]
  change _ / ((a : ℂ) * v i) ^ k = _
  rw [mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ a.ne_zero)]

/-- The scalar product of the values of two sections, in homogeneous coordinates. -/
theorem val_mul_conj_val {k : ℕ} {s t : Fin (n + 1) → CPn n → ℂ}
    {P Q : MvPolynomial (Fin (n + 1)) ℂ}
    (hs : ∀ i (v : Fin (n + 1) → ℂ) (hv : v ≠ 0), v i ≠ 0 →
      s i (.mk ℂ v hv) = MvPolynomial.eval v P / v i ^ k)
    (ht : ∀ i (v : Fin (n + 1) → ℂ) (hv : v ≠ 0), v i ≠ 0 →
      t i (.mk ℂ v hv) = MvPolynomial.eval v Q / v i ^ k)
    (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) (hv1 : ∑ j, ‖v j‖ ^ 2 = 1) :
    ((hyperplaneBundle n).pow k).val s (.mk ℂ v hv) *
      conj (((hyperplaneBundle n).pow k).val t (.mk ℂ v hv)) =
        MvPolynomial.eval v P * conj (MvPolynomial.eval v Q) := by
  set x := Projectivization.mk ℂ v hv with hx
  obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), i = ((hyperplaneBundle n).pow k).idx x := ⟨_, rfl⟩
  have hxi : x ∈ Projectivization.affineOpen i :=
    hi ▸ (((hyperplaneBundle n).pow k).exists_mem_U x).choose_spec
  have hvi : v i ≠ 0 := (Projectivization.mk_mem_affineOpen_iff i v hv).1 hxi
  have hφ : ((hyperplaneBundle n).pow k).φ i x = -Real.log (‖v i‖ ^ 2) * k := by
    change (k : ℝ) * Real.log (∑ j, ‖x.rep j / x.rep i‖ ^ 2) = _
    simp only [hx, mk_rep_div, norm_div, div_pow, ← Finset.sum_div, hv1]
    rw [one_div, Real.log_inv]
    ring
  have he : Real.exp (-((hyperplaneBundle n).pow k).φ i x / 2) = ‖v i‖ ^ k := by
    have h : -(-Real.log (‖v i‖ ^ 2) * k) / 2 = k * Real.log ‖v i‖ := by
      rw [Real.log_pow]
      push_cast
      ring
    rw [hφ, h, Real.exp_natCast_mul, Real.exp_log (norm_pos_iff.2 hvi)]
  unfold HermitianLineBundle.val
  rw [← hi, he, hs i v hv hvi, ht i v hv hvi]
  have h1 : ((‖v i‖ : ℝ) : ℂ) ^ k * ((‖v i‖ : ℝ) : ℂ) ^ k = v i ^ k * conj (v i) ^ k := by
    rw [← mul_pow, ← mul_pow, Complex.mul_conj']
    ring
  have h2 : conj (v i) ≠ 0 := by simpa using hvi
  simp only [map_mul, map_div₀, map_pow, Complex.ofReal_pow, Complex.conj_ofReal]
  field_simp
  rw [sq, h1]
  ring

end UBP
