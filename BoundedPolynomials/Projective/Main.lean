/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BoundedPolynomials.Complex.Main
public import BoundedPolynomials.Projective.Hyperplane
public import BoundedPolynomials.Projective.Volume

/-!
# Corollary 2.2

Homogeneous holomorphic polynomials on `ℂᵐ`, with the scalar product of `H²(𝔹_m)`.
-/

@[expose] public noncomputable section

open MeasureTheory Module

namespace UBP

/-- **Corollary 2.2.** Orthonormal homogeneous polynomials of degree `k` in `m` complex variables,
uniformly bounded on the sphere, and in number at least `(1 - ε)` times the dimension. -/
theorem corollary2_2 {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ k : ℕ, ∃ (n : ℕ) (p : Fin n → MvPolynomial (Fin m) ℂ),
      (∀ i, (p i).IsHomogeneous k) ∧
      IsOrthonormal (sphereMeasure m)
        (fun i (z : CSph m) ↦ (p i).eval (z : EuclideanSpace ℂ (Fin m))) ∧
      (1 - ε) * finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin m) ℂ k) ≤ n ∧
      ∀ i (z : CSph m), ‖(p i).eval (z : EuclideanSpace ℂ (Fin m))‖ ≤ C := by
  sorry

end UBP
