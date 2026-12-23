/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BoundedPolynomials.Projective.Space
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Sections

/-!
# The hyperplane bundle `𝒪(1)` with the Fubini–Study metric

The transition functions are `v_j / v_i` and the weights `φ_i = log (∑ |v_j|² / |v_i|²)`. The
sections of the `k`-th power are the homogeneous polynomials of degree `k`.
-/

@[expose] public noncomputable section

open Bundle FM Module
open scoped ContDiff Manifold LinearAlgebra.Projectivization ComplexConjugate

namespace UBP

/-- The bundle `𝒪(1)` on `ℂℙⁿ` with the Fubini–Study metric. -/
def hyperplaneBundle (n : ℕ) : HermitianLineBundle n (CPn n) where
  ι := Fin (n + 1)
  U i := Projectivization.affineOpen i
  g i j x := x.rep j / x.rep i
  φ i x := Real.log (∑ j, ‖x.rep j / x.rep i‖ ^ 2)
  isOpen_U := Projectivization.isOpen_affineOpen
  exists_mem_U := Projectivization.exists_mem_affineOpen
  mdifferentiableOn_g i j := by
    sorry
  g_self i x hx := by
    sorry
  g_mul i j k x hx := by
    sorry
  contMDiffOn_φ i := by
    sorry
  φ_sub i j x hx := by
    sorry

variable {n : ℕ}

/-- The curvature of `𝒪(1)` is positive. -/
theorem isPositive_hyperplaneBundle (n : ℕ) : (hyperplaneBundle n).IsPositive := by
  sorry

/-- The sections of `𝒪(k)` are the homogeneous polynomials of degree `k`. -/
theorem exists_polyEquiv (n k : ℕ) :
    ∃ e : ((hyperplaneBundle n).pow k).sections ≃ₗ[ℂ]
        MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ k,
      ∀ (s : ((hyperplaneBundle n).pow k).sections) (i : Fin (n + 1)) (v : Fin (n + 1) → ℂ)
        (hv : v ≠ 0), v i ≠ 0 → s.val i (.mk ℂ v hv) =
          MvPolynomial.eval v (e s : MvPolynomial (Fin (n + 1)) ℂ) / v i ^ k := by
  sorry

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
  sorry

end UBP
