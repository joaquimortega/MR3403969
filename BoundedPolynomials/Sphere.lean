/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BoundedPolynomials.Riemannian.Main
public import BeurlingLandau.Examples.Sphere
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Volume

/-!
# Polynomials on the sphere

The main example of the paper: the restrictions to `𝕊ᵐ ⊂ ℝᵐ⁺¹` of the polynomials of degree at most
`k`, with the surface measure.
-/

@[expose] public noncomputable section

open MeasureTheory Module BL
open scoped Manifold ContDiff

namespace UBP

/-- The unit sphere of `ℝᵐ⁺¹`. -/
abbrev Sph (m : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1

/-- The space of the restrictions to the sphere of the real polynomials of degree at most `k`. -/
def spherePoly (m k : ℕ) : Submodule ℝ (Sph m → ℝ) :=
  Submodule.span ℝ {f | ∃ P : MvPolynomial (Fin (m + 1)) ℝ, P.totalDegree ≤ k ∧
    ∀ x : Sph m, f x = P.eval (x : EuclideanSpace ℝ (Fin (m + 1)))}

/-- The polynomials of degree at most `k` form the space `E_L` with `L = √(k (k + m - 1))`. (The
paper writes `E_{k(k+m-1)}`: NOTEBOOK.md.) -/
theorem eigenspaces_sphere {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    eigenspaces (𝓡 m) (Sph m) √(k * (k + m - 1)) = spherePoly m k := by
  sorry

/-- The Riemannian volume of the sphere is the surface measure. -/
theorem isVolume_toSphere (m : ℕ) :
    IsVolume (𝓡 m) ((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere) := by
  sorry

/-- The sphere is admissible, in the coordinates of `BL.eigenspaces`. -/
theorem isAdmissible_eigenspaces_sphere {m : ℕ} (hm : 1 ≤ m) :
    IsAdmissible (eigenspaces (𝓡 m) (Sph m)) := by
  sorry

/-- **The case of the sphere.** Real polynomials of degree at most `k`, orthonormal for the surface
measure of `𝕊ᵐ`, uniformly bounded, and in number at least `(1 - ε)` times the dimension. -/
theorem exists_bounded_polynomials {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ k : ℕ, ∃ (n : ℕ) (P : Fin n → MvPolynomial (Fin (m + 1)) ℝ),
      (∀ i, (P i).totalDegree ≤ k) ∧
      IsOrthonormal (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere
        (fun i (x : Sph m) ↦ (P i).eval (x : EuclideanSpace ℝ (Fin (m + 1)))) ∧
      (1 - ε) * finrank ℝ (spherePoly m k) ≤ n ∧
      ∀ i (x : Sph m), |(P i).eval (x : EuclideanSpace ℝ (Fin (m + 1)))| ≤ C := by
  sorry

end UBP
