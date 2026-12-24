/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Defs
public import TauCeti.Geometry.Manifold.Instances.Projectivization

/-!
# Complex projective space as a manifold modelled on `Cn n`

Tau Ceti gives `ℙ ℂ (Fin (n + 1) → ℂ)` charts with values in `Fin n → ℂ`. The line bundles of
`FeketeManifolds` are on manifolds with charts in the Euclidean space `Cn n`, so the charts are
composed here with the linear isomorphism between the two spaces.

The file gives `ℂℙⁿ` its structure of complex (and real smooth) manifold on `Cn n`, shows that the
holomorphic functions on open sets are those of Tau Ceti's charts, and gives a criterion for the
smoothness of a map given in homogeneous coordinates. This is the geometric setting of
Corollary 2.2 of J. Marzo and J. Ortega-Cerdà, *Uniformly bounded orthonormal polynomials on the
sphere*, Bull. London Math. Soc. 47 (2015).
-/

@[expose] public noncomputable section

open Bundle FM
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace UBP

/-- The complex projective space of dimension `n`. -/
abbrev CPn (n : ℕ) : Type := ℙ ℂ (Fin (n + 1) → ℂ)

variable {n : ℕ}

/-- The affine chart `[v] ↦ (v_j / v_i)_{j ≠ i}`, with values in `Cn n`. -/
def affineChartCn (i : Fin (n + 1)) : OpenPartialHomeomorph (CPn n) (Cn n) :=
  (Projectivization.affineOpenPartialHomeomorph i).trans
    (EuclideanSpace.equiv (Fin n) ℂ).symm.toHomeomorph.toOpenPartialHomeomorph

/-- `ℂℙⁿ` as a manifold modelled on `Cn n`, with the affine charts. -/
instance : ChartedSpace (Cn n) (CPn n) where
  atlas := Set.range affineChartCn
  chartAt x := affineChartCn (Projectivization.exists_mem_affineOpen x).choose
  mem_chart_source x := by
    simpa [affineChartCn] using (Projectivization.exists_mem_affineOpen x).choose_spec
  chart_mem_atlas x := ⟨_, rfl⟩

/-- The transition maps of the charts of `ℂℙⁿ` are smooth. -/
private theorem contDiffOn_affineChartCn_symm_trans (i j : Fin (n + 1)) (r : ℕ∞ω) :
    ContDiffOn ℂ r ((affineChartCn i).symm ≫ₕ affineChartCn j)
      ((affineChartCn i).symm ≫ₕ affineChartCn j).source := by
  set Λ := EuclideanSpace.equiv (Fin n) ℂ with hΛ
  have h1 : ContDiffOn ℂ r
      (fun z : Cn n ↦ Λ.symm
        (((Projectivization.affineChart i).symm.trans (Projectivization.affineChart j)) (Λ z)))
      (Λ ⁻¹' ((Projectivization.affineChart (K := ℂ) i).symm.trans
        (Projectivization.affineChart j)).source) :=
    Λ.symm.contDiff.comp_contDiffOn
      ((Projectivization.contDiffOn_affineChart_symm_trans (𝕜 := ℂ) i j r).comp
        Λ.contDiff.contDiffOn fun _ hz ↦ hz)
  refine (h1.mono fun z hz ↦ ?_).congr fun z _ ↦ by simp [affineChartCn, hΛ]
  simpa [affineChartCn] using hz

/-- `ℂℙⁿ` is a complex manifold. -/
instance : IsManifold 𝓘(ℂ, Cn n) ∞ (CPn n) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  simpa using contDiffOn_affineChartCn_symm_trans i j ∞

/-- `ℂℙⁿ` is a real smooth manifold. -/
instance : IsManifold 𝓘(ℝ, Cn n) ∞ (CPn n) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  simpa using (contDiffOn_affineChartCn_symm_trans i j ∞).restrict_scalars ℝ

/-- Differentiability at a point is the same for the two charted structures. -/
private theorem mdifferentiableAt_iff_tauCeti {f : CPn n → ℂ} {x : CPn n} :
    MDifferentiableAt 𝓘(ℂ, Cn n) 𝓘(ℂ) f x ↔ MDifferentiableAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) f x := by
  rw [mdifferentiableAt_iff, mdifferentiableAt_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [differentiableWithinAt_univ, writtenInExtChartAt,
    extChartAt, mfld_simps]
  constructor
  · intro h
    exact h.comp (chartAt (Fin n → ℂ) x x) (g := f ∘ (chartAt (Cn n) x).symm)
      (EuclideanSpace.equiv (Fin n) ℂ).symm.differentiableAt
  · intro h
    exact DifferentiableAt.comp (chartAt (Cn n) x x) (g := f ∘ (chartAt (Fin n → ℂ) x).symm)
      (f := EuclideanSpace.equiv (Fin n) ℂ) h (EuclideanSpace.equiv (Fin n) ℂ).differentiableAt

/-- Holomorphic functions on open sets are the same for the two charted structures. -/
theorem mdifferentiableOn_iff {f : CPn n → ℂ} {U : Set (CPn n)} (hU : IsOpen U) :
    MDifferentiableOn 𝓘(ℂ, Cn n) 𝓘(ℂ) f U ↔ MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) f U :=
  ⟨fun h x hx ↦ (mdifferentiableAt_iff_tauCeti.1
      ((h x hx).mdifferentiableAt (hU.mem_nhds hx))).mdifferentiableWithinAt,
   fun h x hx ↦ (mdifferentiableAt_iff_tauCeti.2
      ((h x hx).mdifferentiableAt (hU.mem_nhds hx))).mdifferentiableWithinAt⟩

/-- A map that is given by a real smooth function of homogeneous coordinates is smooth. -/
theorem contMDiffOn_of_mk {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : CPn n → F} {g : (Fin (n + 1) → ℂ) → F} {i : Fin (n + 1)}
    (hg : ContDiffOn ℝ ∞ g {v | v i ≠ 0})
    (hf : ∀ (v : Fin (n + 1) → ℂ) (hv : v ≠ 0), v i ≠ 0 → f (.mk ℂ v hv) = g v) :
    ContMDiffOn 𝓘(ℝ, Cn n) 𝓘(ℝ, F) ∞ f (Projectivization.affineOpen i) := by
  have hc : ContMDiffOn 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) ∞ (affineChartCn i) (affineChartCn i).source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas ⟨i, rfl⟩)
  have hs : (affineChartCn i).source = Projectivization.affineOpen i := by simp [affineChartCn]
  rw [hs] at hc
  have hG : ContDiff ℝ ∞ fun z : Cn n ↦
      g (Fin.insertNth (α := fun _ ↦ ℂ) i 1 (EuclideanSpace.equiv (Fin n) ℂ z)) :=
    hg.comp_contDiff ((contDiff_const (c := (1 : ℂ))).finInsertNth (F := fun _ ↦ ℂ) i
      ((EuclideanSpace.equiv (Fin n) ℂ).contDiff.restrict_scalars ℝ)) fun z ↦ by simp
  refine (hG.contMDiff.comp_contMDiffOn hc).congr fun y hy ↦ ?_
  obtain ⟨z, rfl⟩ : ∃ z, (Projectivization.affineChart i).symm z = y :=
    ⟨_, (Projectivization.affineChart i).left_inv (by simpa using hy)⟩
  have h : EuclideanSpace.equiv (Fin n) ℂ
      (affineChartCn i ((Projectivization.affineChart i).symm z)) = z := by
    simp only [affineChartCn, OpenPartialHomeomorph.coe_trans, Function.comp_apply,
      Homeomorph.toOpenPartialHomeomorph_apply, ContinuousLinearEquiv.coe_toHomeomorph,
      ContinuousLinearEquiv.apply_symm_apply, Projectivization.coe_affineOpenPartialHomeomorph]
    exact (Projectivization.affineChart i).right_inv (by simp)
  rw [Function.comp_apply, h, Projectivization.affineChart_symm_apply, hf _ _ (by simp)]

end UBP
