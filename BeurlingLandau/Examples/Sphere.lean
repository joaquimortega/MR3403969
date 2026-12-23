/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Manifold.Admissible
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Harmonic
public import TauCeti.Geometry.Manifold.Riemannian.RealProjectiveSpace

/-!
# The sphere and the real projective space are admissible

On the sphere `E_L` consists of the spherical harmonics of the degrees `d` with
`d (d + n - 1) ≤ L²`, and the product of polynomials of degrees `d` and `d'` is a polynomial of
degree `d + d'`. The real projective space is a quotient of the sphere.

## Implementation notes

The harmonic analysis of `TauCeti` is stated for the unit sphere of `EuclideanSpace`, so
`isAdmissible_sphere_euclidean` is proved first and transported by a linear isometry. The constant
of the product property is `C = 1`.

For the projective space the paper identifies `E_L` with a space of polynomials through zonal
functions; here only the fact that the quotient map commutes with the Laplacians is used.
NOTEBOOK: see A.10 for the slips of the paper in that computation.
-/

@[expose] public section

open MeasureTheory Module Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold InnerProductSpace

namespace BL

/-- The dimension of `ℝᵈ⁺¹`, in the form used for the unit sphere. -/
local instance (d : ℕ) : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ} [Fact (finrank ℝ V =
  n + 1)]

/-- The unit sphere of `ℝⁿ⁺¹`, `n ≥ 1`, is admissible. -/
theorem isAdmissible_sphere_euclidean (hn : 1 ≤ n) :
    IsAdmissible (bandlimited (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
  -- the restriction of a harmonic polynomial of degree `d` is in `E_R` if `d (d + n - 1) ≤ R²`
  have harm : ∀ (d : ℕ) (R : ℝ), 0 ≤ R → (d : ℝ) * ((d : ℝ) + n - 1) ≤ R ^ 2 →
      ∀ h ∈ MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ d,
      (⇑(MvPolynomial.sphereEval h) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) ∈
        bandlimited (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) R := by
    intro d R hR hd h hh
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h0 : 0 ≤ (d : ℝ) * ((d : ℝ) + n - 1) :=
      mul_nonneg d.cast_nonneg (by have := d.cast_nonneg (α := ℝ); linarith)
    rw [← MvPolynomial.harmonicSphereRestriction_coe d ⟨h, hh⟩]
    refine mem_bandlimited_of_eigen (l := Real.sqrt ((d : ℝ) * ((d : ℝ) + n - 1)))
      (contMDiff_harmonicSphereRestriction d ⟨h, hh⟩) (Real.sqrt_nonneg _)
      (Real.sqrt_le_iff.2 ⟨hR, hd⟩) fun x ↦ ?_
    rw [laplaceBeltrami_harmonicSphereRestriction, Real.sq_sqrt h0]
    ring
  let gens : ℝ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) := fun L ↦
    {w | ∃ (d : ℕ) (P : MvPolynomial (Fin (n + 1)) ℝ),
      P ∈ MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ d ∧ (d : ℝ) * ((d : ℝ) + n - 1) ≤ L ^ 2 ∧
      w = ⇑(MvPolynomial.sphereEval P)}
  have span_gens : ∀ L,
      bandlimited (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) L ≤
        Submodule.span ℝ (gens L) := by
    intro L
    refine Submodule.span_le.2 fun f ⟨hf, l, hl, hlL, heq⟩ ↦ ?_
    rcases eq_or_ne f 0 with rfl | hf0
    · exact zero_mem _
    obtain ⟨d, hd, P, hP⟩ := eq_harmonicSphereRestriction_of_laplaceBeltrami_eq_neg_mul hn f
      (hf.of_le (by exact WithTop.coe_le_coe.2 le_top)) hf0 (lam := l ^ 2) fun x ↦ by rw [heq]
    refine Submodule.subset_span ⟨d, P, P.property, ?_, ?_⟩
    · rw [← hd]
      exact pow_le_pow_left₀ hl hlL 2
    · rw [← hP, MvPolynomial.harmonicSphereRestriction_coe d P]
  refine ⟨1, one_pos, fun ε hε _ L hL f hf g hg ↦ ?_⟩
  have key : Submodule.span ℝ (gens L) * Submodule.span ℝ (gens (ε * L)) ≤
      bandlimited (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
        (L * (1 + 1 * ε)) := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨d, P, hP, hd, rfl⟩, _, ⟨d', Q, hQ, hd', rfl⟩, rfl⟩
    have hR : 0 ≤ L * (1 + 1 * ε) := by positivity
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hdeg : ((d + d' : ℕ) : ℝ) * (((d + d' : ℕ) : ℝ) + n - 1) ≤ (L * (1 + 1 * ε)) ^ 2 := by
      have hx := d.cast_nonneg (α := ℝ)
      have hy := d'.cast_nonneg (α := ℝ)
      have : 0 ≤ L := by linarith
      have hmix : (d : ℝ) * d' ≤ L * (ε * L) := by
        refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
        have a1 : (d : ℝ) ^ 2 ≤ L ^ 2 :=
          le_trans (by rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) hx) hd
        have a2 : (d' : ℝ) ^ 2 ≤ (ε * L) ^ 2 :=
          le_trans (by rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) hy) hd'
        calc ((d : ℝ) * d') ^ 2 = (d : ℝ) ^ 2 * (d' : ℝ) ^ 2 := by ring
          _ ≤ L ^ 2 * (ε * L) ^ 2 := by gcongr
          _ = (L * (ε * L)) ^ 2 := by ring
      push_cast
      nlinarith only [hd, hd', hmix]
    let W : Submodule ℝ (MvPolynomial (Fin (n + 1)) ℝ) :=
      { carrier := {q | (⇑(MvPolynomial.sphereEval q) :
            Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) ∈
          bandlimited (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
            (L * (1 + 1 * ε))}
        zero_mem' := by
          rw [Set.mem_ofPred_eq, map_zero, FunLike.coe_zero]
          exact zero_mem _
        add_mem' := fun ha hb ↦ by
          rw [Set.mem_ofPred_eq, map_add, FunLike.coe_add]
          exact add_mem ha hb
        smul_mem' := fun c a ha ↦ by
          rw [Set.mem_ofPred_eq, map_smul, FunLike.coe_smul]
          exact Submodule.smul_mem _ c ha }
    have mem_W : ∀ q, q ∈ W ↔ (⇑(MvPolynomial.sphereEval q) :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) ∈
        bandlimited (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
          (L * (1 + 1 * ε)) := fun _ ↦ Iff.rfl
    have hW : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℝ (d + d') ≤ W := by
      rw [MvPolynomial.homogeneousSubmodule_eq_iSup_map_mulLeft_normSq_pow]
      refine iSup₂_le fun k _ ↦ Submodule.map_le_iff_le_comap.2 fun h hh ↦ ?_
      rw [Submodule.mem_comap, LinearMap.mulLeft_apply, mem_W, map_mul, map_pow,
        MvPolynomial.sphereEval_normSq, one_pow, one_mul (MvPolynomial.sphereEval h)]
      refine harm _ _ hR (le_trans ?_ hdeg) h hh
      have hle : (((d + d') - 2 * k : ℕ) : ℝ) ≤ ((d + d' : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_le _ _
      have := ((d + d') - 2 * k).cast_nonneg (α := ℝ)
      exact mul_le_mul hle (by linarith) (by linarith) (Nat.cast_nonneg _)
    have hPQ : P * Q ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℝ (d + d') :=
      (MvPolynomial.mem_harmonicSubmodule_iff.1 hP).1.mul
        (MvPolynomial.mem_harmonicSubmodule_iff.1 hQ).1
    have := (mem_W _).1 (hW hPQ)
    rwa [map_mul, FunLike.coe_mul] at this
  exact key (Submodule.mul_mem_mul (span_gens L hf) (span_gens (ε * L) hg))

/-- The sphere `𝕊ⁿ`, `n ≥ 1`, is admissible. -/
theorem isAdmissible_sphere (hn : 1 ≤ n) :
    IsAdmissible (bandlimited (𝓡 n) (Metric.sphere (0 : V) 1)) := by
  have h := isAdmissible_sphere_euclidean hn
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ n
  let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] V :=
    ((stdOrthonormalBasis ℝ V).reindex
      (finCongr (Fact.out (p := finrank ℝ V = n + 1)))).repr.symm
  have hi := e.isLocalRiemannianIsometry_unitSphereEquiv (n := n) (k := n)
  refine IsAdmissible.of_surjective (hi.contMDiff.of_le (by simp)) (Equiv.surjective _) ?_ h
  intro f hf x
  exact hi.laplaceBeltrami_comp ((hf _).of_le (by exact WithTop.coe_le_coe.2 le_top))

/-- The real projective space is admissible. -/
theorem isAdmissible_realProjectiveSpace (hn : 1 ≤ n) :
    IsAdmissible (bandlimited (𝓡 n) (RealProjectiveSpace n)) := by
  have hi := RealProjectiveSpace.isLocalRiemannianIsometry_mk n
  refine IsAdmissible.of_surjective (hi.contMDiff.of_le (by simp))
    (RealProjectiveSpace.mk_surjective n) ?_ (isAdmissible_sphere_euclidean hn)
  intro f hf x
  exact hi.laplaceBeltrami_comp ((hf _).of_le (by exact WithTop.coe_le_coe.2 le_top))

end BL
