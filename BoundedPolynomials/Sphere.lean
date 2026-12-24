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
`k`, with the surface measure, have uniformly bounded orthonormal systems of size at least
`(1 - ε)` times their dimension. Reference: J. Marzo, J. Ortega-Cerdà, *Uniformly bounded
orthonormal polynomials on the sphere*, Bull. London Math. Soc. 47 (2015), 883–891.

It is Theorem 2.4 for the sphere: these polynomials form the space `E_L` with
`L = √(k (k + m - 1))` (spherical harmonics), the sphere is admissible, and the Riemannian volume is
the surface measure.
-/

@[expose] public noncomputable section

open MeasureTheory Module BL
open scoped Manifold ContDiff Bundle

namespace UBP

/-- The unit sphere of `ℝᵐ⁺¹`. -/
abbrev Sph (m : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1

/-- The space of the restrictions to the sphere of the real polynomials of degree at most `k`. -/
def spherePoly (m k : ℕ) : Submodule ℝ (Sph m → ℝ) :=
  Submodule.span ℝ {f | ∃ P : MvPolynomial (Fin (m + 1)) ℝ, P.totalDegree ≤ k ∧
    ∀ x : Sph m, f x = P.eval (x : EuclideanSpace ℝ (Fin (m + 1)))}

/-- An element of `spherePoly m k` is the restriction of one polynomial of degree at most `k`. -/
private theorem exists_eq_eval_of_mem {m k : ℕ} {f : Sph m → ℝ} (hf : f ∈ spherePoly m k) :
    ∃ P : MvPolynomial (Fin (m + 1)) ℝ, P.totalDegree ≤ k ∧
      ∀ x : Sph m, f x = P.eval (x : EuclideanSpace ℝ (Fin (m + 1))) := by
  have hle : spherePoly m k ≤ (MvPolynomial.restrictTotalDegree (Fin (m + 1)) ℝ k).map
      (LinearMap.pi fun x : Sph m ↦ (MvPolynomial.aeval (R := ℝ)
        ((x : EuclideanSpace ℝ (Fin (m + 1))) : Fin (m + 1) → ℝ)).toLinearMap) :=
    Submodule.span_le.2 fun g ⟨P, hP, hg⟩ ↦
      ⟨P, (MvPolynomial.mem_restrictTotalDegree _ _ _).2 hP, funext fun x ↦ (hg x).symm⟩
  obtain ⟨P, hP, rfl⟩ := hle hf
  exact ⟨P, (MvPolynomial.mem_restrictTotalDegree _ _ _).1 hP, fun _ ↦ rfl⟩

/-- The eigenvalues `d (d + m - 1)` of the sphere are nonnegative. -/
private theorem natCast_mul_add_sub_one_nonneg {m : ℕ} (hm : 1 ≤ m) (d : ℕ) :
    0 ≤ (d : ℝ) * ((d : ℝ) + m - 1) := by
  simpa using (TauCeti.strictMono_natCast_mul_add_sub_one hm).monotone d.zero_le

/-- On the sphere, a homogeneous polynomial of degree `d ≤ k` is in `E_L`, `L = √(k (k + m - 1))`:
it is a sum of harmonic polynomials of degrees at most `d`. -/
private theorem sphereEval_mem_bandlimited {m k d : ℕ} (hm : 1 ≤ m) (hd : d ≤ k)
    {q : MvPolynomial (Fin (m + 1)) ℝ}
    (hq : q ∈ MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℝ d) :
    (⇑(MvPolynomial.sphereEval q) : Sph m → ℝ) ∈
      bandlimited (𝓡 m) (Sph m) √(k * (k + m - 1)) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hmono : StrictMono fun d : ℕ ↦ (d : ℝ) * ((d : ℝ) + m - 1) :=
    TauCeti.strictMono_natCast_mul_add_sub_one hm
  let T : MvPolynomial (Fin (m + 1)) ℝ →ₗ[ℝ] (Sph m → ℝ) :=
    { toFun := fun q ↦ ⇑(MvPolynomial.sphereEval q)
      map_add' := fun a b ↦ by rw [map_add, FunLike.coe_add]
      map_smul' := fun c a ↦ by rw [map_smul, FunLike.coe_smul, RingHom.id_apply] }
  suffices MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℝ d ≤
      (bandlimited (𝓡 m) (Sph m) √(k * (k + m - 1))).comap T from this hq
  rw [MvPolynomial.homogeneousSubmodule_eq_iSup_map_mulLeft_normSq_pow]
  refine iSup₂_le fun j _ ↦ Submodule.map_le_iff_le_comap.2 fun h hh ↦ ?_
  change (⇑(MvPolynomial.sphereEval (MvPolynomial.normSq (Fin (m + 1)) ℝ ^ j * h)) :
    Sph m → ℝ) ∈ bandlimited (𝓡 m) (Sph m) √(k * (k + m - 1))
  rw [map_mul, map_pow, MvPolynomial.sphereEval_normSq, one_pow,
    one_mul (MvPolynomial.sphereEval h), ← MvPolynomial.harmonicSphereRestriction_coe _ ⟨h, hh⟩]
  refine mem_bandlimited_of_eigen
    (l := √(((d - 2 * j : ℕ) : ℝ) * (((d - 2 * j : ℕ) : ℝ) + m - 1)))
    (TauCeti.contMDiff_harmonicSphereRestriction _ ⟨h, hh⟩) (Real.sqrt_nonneg _)
    (Real.sqrt_le_sqrt (hmono.monotone ((Nat.sub_le _ _).trans hd))) fun x ↦ ?_
  rw [TauCeti.laplaceBeltrami_harmonicSphereRestriction,
    Real.sq_sqrt (natCast_mul_add_sub_one_nonneg hm _)]
  ring

/-- The polynomials of degree at most `k` form the space `E_L` with `L = √(k (k + m - 1))`. (The
paper writes `E_{k(k+m-1)}`: NOTEBOOK.md.) -/
theorem eigenspaces_sphere {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    eigenspaces (𝓡 m) (Sph m) √(k * (k + m - 1)) = spherePoly m k := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      (fun x : Sph m ↦ TangentSpace (𝓡 m) x) := IsContMDiffRiemannianBundle.of_le le_top
  rw [eigenspaces_eq]
  apply le_antisymm
  · refine Submodule.span_le.2 fun f ⟨hf, l, hl, hlk, heq⟩ ↦ ?_
    rcases eq_or_ne f 0 with rfl | hf0
    · exact zero_mem _
    obtain ⟨d, hd, P, hP⟩ := TauCeti.eq_harmonicSphereRestriction_of_laplaceBeltrami_eq_neg_mul
      hm f (hf.of_le (by exact WithTop.coe_le_coe.2 le_top)) hf0 (lam := l ^ 2)
      fun x ↦ by rw [heq]
    have hdk : d ≤ k := by
      refine (TauCeti.strictMono_natCast_mul_add_sub_one hm).le_iff_le.1 ?_
      change (d : ℝ) * ((d : ℝ) + m - 1) ≤ (k : ℝ) * ((k : ℝ) + m - 1)
      rw [← hd, ← Real.sq_sqrt (natCast_mul_add_sub_one_nonneg hm k)]
      exact pow_le_pow_left₀ hl hlk 2
    refine Submodule.subset_span ⟨P, ?_, fun x ↦ ?_⟩
    · exact ((MvPolynomial.mem_harmonicSubmodule_iff.1 P.property).1.totalDegree_le).trans hdk
    · rw [← hP, MvPolynomial.harmonicSphereRestriction_coe d P, MvPolynomial.sphereEval_apply]
      simp
  · refine Submodule.span_le.2 fun f ⟨P, hP, hf⟩ ↦ ?_
    have e : f = ∑ d ∈ Finset.range (P.totalDegree + 1),
        ⇑(MvPolynomial.sphereEval (MvPolynomial.homogeneousComponent d P)) := by
      funext x
      conv_lhs => rw [hf x, ← MvPolynomial.sum_homogeneousComponent P]
      simp [MvPolynomial.sphereEval_apply]
    rw [e]
    refine Submodule.sum_mem _ fun d hd ↦ ?_
    exact sphereEval_mem_bandlimited hm ((Finset.mem_range_succ_iff.1 hd).trans hP)
      (MvPolynomial.homogeneousComponent_mem d P)

/-- The Riemannian volume of the sphere is the surface measure. -/
theorem isVolume_toSphere (m : ℕ) :
    IsVolume (𝓡 m) ((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      (fun x : Sph m ↦ TangentSpace (𝓡 m) x) := IsContMDiffRiemannianBundle.of_le le_top
  rw [isVolume_iff]
  have hemb : MeasurableEmbedding ((↑) : Sph m → EuclideanSpace ℝ (Fin (m + 1))) :=
    MeasurableEmbedding.subtypeVal Metric.isClosed_sphere.measurableSet
  rw [TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure, finrank_euclideanSpace_fin,
    Nat.add_sub_cancel]
  have h := TauCeti.map_subtypeVal_riemannianVolume_sphere_eq_restrict_euclideanHausdorffMeasure
    (E := EuclideanSpace ℝ (Fin (m + 1))) (n := m)
  have h2 := hemb.comap_map (TauCeti.riemannianVolume (𝓡 m) (Sph m))
  rw [h] at h2
  rw [← h2]
  ext s hs
  rw [hemb.comap_apply, hemb.comap_apply, Measure.restrict_apply (hemb.measurableSet_image.2 hs),
    Set.inter_eq_left.2 (by rintro _ ⟨x, _, rfl⟩; exact x.property)]

/-- The sphere is admissible, in the coordinates of `BL.eigenspaces`. -/
theorem isAdmissible_eigenspaces_sphere {m : ℕ} (hm : 1 ≤ m) :
    IsAdmissible (eigenspaces (𝓡 m) (Sph m)) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      (fun x : Sph m ↦ TangentSpace (𝓡 m) x) := IsContMDiffRiemannianBundle.of_le le_top
  rw [eigenspaces_eq]
  exact isAdmissible_sphere_euclidean hm

/-- **The case of the sphere.** Real polynomials of degree at most `k`, orthonormal for the surface
measure of `𝕊ᵐ`, uniformly bounded, and in number at least `(1 - ε)` times the dimension. -/
theorem exists_bounded_polynomials {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ k : ℕ, ∃ (n : ℕ) (P : Fin n → MvPolynomial (Fin (m + 1)) ℝ),
      (∀ i, (P i).totalDegree ≤ k) ∧
      IsOrthonormal (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere
        (fun i (x : Sph m) ↦ (P i).eval (x : EuclideanSpace ℝ (Fin (m + 1)))) ∧
      (1 - ε) * finrank ℝ (spherePoly m k) ≤ n ∧
      ∀ i (x : Sph m), |(P i).eval (x : EuclideanSpace ℝ (Fin (m + 1)))| ≤ C := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : ConnectedSpace (Sph m) := Subtype.connectedSpace
    (isConnected_sphere (by simpa [← finrank_eq_rank] using by omega) 0 zero_le_one)
  have : IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      (fun x : Sph m ↦ TangentSpace (𝓡 m) x) := IsContMDiffRiemannianBundle.of_le le_top
  obtain ⟨C, hC⟩ := theorem2_4_real (I := 𝓡 m) (M := Sph m) (by simpa using hm)
    (isVolume_toSphere m) (isAdmissible_eigenspaces_sphere hm) hε
  refine ⟨C, fun k ↦ ?_⟩
  obtain ⟨n, s, hs, hon, hn, hb⟩ := hC √(k * (k + m - 1))
  rw [eigenspaces_sphere hm k] at hs hn
  choose P hP hPs using fun i ↦ exists_eq_eval_of_mem (hs i)
  have e : (fun i (x : Sph m) ↦ (P i).eval (x : EuclideanSpace ℝ (Fin (m + 1)))) = s :=
    funext fun i ↦ funext fun x ↦ (hPs i x).symm
  exact ⟨n, P, hP, e ▸ hon, hn, fun i x ↦ hPs i x ▸ hb i x⟩

end UBP
