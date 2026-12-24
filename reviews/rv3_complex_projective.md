# Referee rv3: M04 (Complex) and M05 (Projective)

| Module | Verdict |
|---|---|
| M04 `Complex/{Abstract,Main}` | accept with minor changes. All statements are true as written and faithful |
| M05 `Projective/{Space,Hyperplane,Volume,Main}` | accept the statements as they are. The written proof has one major gap (finding 1) and several places to simplify |

No blockers. No statement has to change.

## What was checked in Lean, and what only on paper
Files `scratch/rv3_{a,b,d,e,f}.lean`, all with the header `module`, no `sorry` of their own. They import the scaffold, so `#print axioms` still shows `sorryAx`: it comes from the scaffold lemmas that each file uses.

| Declaration | Proof | Uses from the scaffold |
|---|---|---|
| `theorem2_1` | `rv3_a`, `t21` | `exists_bounded_orthonormal_sections` |
| instances of `Space.lean`, `mdifferentiableOn_iff`, `contMDiffOn_of_mk` | `rv3_d` (`trans_eq`, `mdat`, `cmd`, examples) | the scaffold instances (`ChartedSpace`, `IsManifold`), each also proved there |
| fields of `hyperplaneBundle`: `mdifferentiableOn_g`, `contMDiffOn_φ`, `φ_sub` | `rv3_d` | `mdifferentiableOn_iff` |
| `isPositive_hyperplaneBundle` | `rv3_d`, `levi_log`, `pos` | the definition of `hyperplaneBundle` |
| `exists_polyEquiv`, `val_mul_conj_val` | `rv3_e`, `polyEquiv`, `val_mul` | `mdifferentiableOn_iff` |
| `eq_of_unitary_invariant` | `rv3_f`, `eq_inv` | `hopf` |
| `exists_metric`, all `n` including `0` | `rv3_f`, `exists_metric'` | `contMDiffOn_of_mk`, instances |
| `corollary2_2`, with `m = 1` | `rv3_b`, `cor` | `exists_metric`, `theorem2_1`, `isPositive_hyperplaneBundle`, `exists_polyEquiv`, `val_mul_conj_val` |

So M05 is proved except the fields `g_self`, `g_mul`, which I checked by hand (`div_self`, `field_simp`; the denominators are `≠ 0` on the sets in question). The implementers can start from these files; they are drafts, not cleaned.

**Checked only on paper:** the four theorems of `Complex/Abstract.lean`. I did not write Lean proofs of them. Their correctness also depends on `exists_bounded_orthonormal` (M02), which I took as stated.

## Findings

### Major
1. **M05, `exists_metric`: the link between `FM.IsVolume` and `riemannianVolume` is not available as written.** The blueprint says "use `existsUnique_isVolume` or copy". `existsUnique_isVolume` only gives *some* `V` with `IsVolume n V`; it does not say that `V = riemannianVolume`, and this is what the Hausdorff measure lemma needs. `FM.isVolume_iff` is private. *Fix (tested):* in the implementation file write `import all FeketeManifolds.Geometry.Volume`, and then
   `let _ : MetricSpace (CPn n) := MetricSpace.ofRiemannianMetric 𝓘(ℝ, Cn n) (CPn n); exact FM.isVolume_iff.2 rfl`.
   The distance is needed because the lemma is stated for a `MetricSpace`. The alternative is to copy the five private lemmas (about 130 lines). Remove the option `existsUnique_isVolume` from the blueprint.

### Minor
2. **M05, `corollary2_2`: measurability is missing.** `integral_map` needs `AEStronglyMeasurable` of `x ↦ val s_i x * conj (val s_j x)`; the single `val s_i` need not be measurable, and `FM.isSectionSpace` asks for a distance. *Fix (tested):* `hopf n` is continuous, closed and surjective, hence a quotient map; the composition with it is `P_i conj(P_j)`, which is continuous. Add to `Volume.lean` the lemmas `continuous_hopf`, `surjective_hopf`, `isQuotientMap_hopf`.
3. **M05, `exists_polyEquiv`: the converse family.** "`P ↦ (P(v)/v_i^k)_i`, `0` outside `U_i`" is right, but for `k = 0` Lean gives `P/0^0 = P`, not `0`. The value `0` has to be put with an explicit `if x ∈ affineOpen i`.
4. **M04, `theorem2_1`: name and import.** Mathlib has only `EMetricSpace.ofRiemannianMetric`. The one to use is `TauCeti.MetricSpace.ofRiemannianMetric`, with `public import TauCeti.Geometry.Manifold.Riemannian.Distance`. It needs `T3Space`, `ConnectedSpace` (inferred), `IsContinuousRiemannianBundle` (from `IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty`) and `IsManifold _ 1` (`.of_le`). The topology agrees definitionally.
5. **M04, `exists_bounded_orthonormal_sections`: `k^n ≲ r` is used and not proved** ("`k^n ≃ r`" in the size of `b_j`). *Fix:* `r ≥ (1-η) dim H_k ≥ ½ ∫‖Π_k(x,x)‖ dV ≥ ½ c k^n V(X)` by `diag` and `integral_norm_kernel_self`; `V(X) > 0` as `X` is nonempty.
6. **M04, conversion of exponents.** `exists_bounded_orthonormal` has real exponents `N`, `α`; `exists_sum_decay_le` has `N : ℕ`. Apply with `N = ((2n+1 : ℕ) : ℝ)` and `Real.rpow_natCast`. Also `exists_isSeparatedAt` gives `IsSeparatedAt δ₀ (k-d) F`, and level `k` follows as in the proof of `isInterpolationFor_fekete`.
7. **M04, `exists_finrank_level_ratio`: the displayed ratio is unfinished** ("`C/√((1-δ)k)·…`"). Write: with `b = ∫β`, `C' = C V(X)`, `dim H_{k-d} ≥ (k-d)^n (b - C'/√(k-d)) ≥ (1-δ)^n k^n (b - C'/√((1-δ)k))` when the bracket is `≥ 0`, and `dim H_k ≤ k^n (b + C'/√k)`. Choose first `δ` with `(1-δ)^n > 1-η`, then `k₀`.
8. **M05, modules without a compiled file.** The Tau Ceti store is read-only and only part of it is built. Not built: `Geometry.Manifold.Projectivization.Projector` (named in the blueprint as a model: read it, do not import it), `MeasureTheory.Group.Action`, `Topology.ComplexProjectiveSpace.Projectivization`, `Analysis.Complex.QuadraticLeviForm`. The proofs above need none of them. Built, but to be imported explicitly: `TauCeti.MeasureTheory.Constructions.HaarToSphere`, `TauCeti.Analysis.Matrix.EuclideanLin`, `TauCeti.RingTheory.MvPolynomial.Finrank`, `FeketeManifolds.Geometry.{Curvature,Positive.Basic}`.
9. **Notes for implementers of M05** (each cost me an error):
   * In a file with `module` the bodies of `affineChart`, `affineOpenPartialHomeomorph`, `hermitianProjector`, `twistTransition`, `UnitaryGroup.toLinearIsometryEquiv`, `inducedRiemannianMetric` are not visible: `rfl` fails, use the lemmas `coe_…`, `…_def`, `…_apply`, `inducedRiemannianMetric_inner`. Scratch files must also start with `module`; without it `rfl` works and is misleading.
   * An index `i : (hyperplaneBundle n).ι` blocks `rw` and `simp`; replace it at once by `i : Fin (n+1)`.
   * `ContDiffOn.div` over `ℝ` is not for `ℂ`-valued functions: use `div_eq_mul_inv`, `.mul`, `.inv`.
   * `Differentiable.contDiff` is only for functions of one complex variable.

## Statements: points examined
* `k = 0`: covered in `theorem2_1` and `corollary2_2` by `exists_bounded_basis`; `L.pow 0` has `g = 1`, `φ = 0`. For `ε ≥ 1` the bound is trivial.
* `n = 0`: excluded in `theorem2_1`. In `Complex/Abstract` it makes `VolumeBounds V 0` contradictory if `X` is nonempty (`le_ball` with `r = 0` gives `c ≤ 0`), so the statements are true. In `Projective` everything holds for `n = 0`, also `exists_metric`.
* Empty `X`: `exists_sum_decay_le` and `exists_bounded_basis` are true; the other two ask for `Nonempty X`, which is needed for the ratio of dimensions. If `X` is a point, `VolumeBounds V (2n)` with `n ≥ 1` contradicts `IsOpenPosMeasure`.
* Sections that are not measurable: no statement of M04 or M05 uses a single section. Integrands are `s conj(t)` or `‖∑ a_j b_j‖²`, with `∑ a_j b_j ∈ H_k`, so they are continuous. The integrability hypothesis of `exists_bounded_orthonormal` is only on products.
* Choice of frame `idx`: products `val s conj(val t)` do not depend on it. `val_mul_conj_val` does not need that `s`, `t` are sections.
* Transition functions: `s_i = g_ij s_j` with `g_ij = v_j/v_i`, `s_i = P/v_i^k`, `φ_i - φ_j = log|g_ij|²`: consistent. `twistTransition k i j = (v_i/v_j)^k` in Tau Ceti, so `g_ij = twistTransition 1 j i`, as the blueprint says.
* Charts by `choose`: both `ChartedSpace` instances use `(exists_mem_affineOpen x).choose`, so `chartAt` agrees up to `EuclideanSpace.equiv` by `rfl`.
* Instances: `ChartedSpace (Cn n)` and `ChartedSpace (Fin n → ℂ)` do not clash, the model space is an explicit argument and `EuclideanSpace` is a structure. There is no other `MeasurableSpace` or distance on `ℙ`. `T2Space`, `CompactSpace`, `SecondCountableTopology`, `PathConnectedSpace` come from Tau Ceti.
* `IsVolume` uses `volume` of `Cn n` and the vectors `realVec`, orthonormal for the real scalar product. This agrees with the induced metric and with `μHE[2n]`; the constant is absorbed in `c`.
* `sphereMeasure m` is a probability measure for `m ≥ 1`; for `m = 0` it is `0` on an empty type, which is harmless.
* Curvature: signs and factors are right, `levi (log(1+|z|²)) z v = ((1+|z|²)|v|² - |⟨z,v⟩|²)/(1+|z|²)²`, positive by Cauchy–Schwarz. The conjugates in the Gram matrix and in the lower Riesz bound of M04 are right.

## Faithfulness
* Theorem 2.1: stronger than the paper (any smooth Riemannian metric instead of a Kähler one). `X` is connected and `n ≥ 1`; the paper does not say either. Acceptable; say it in the docstring and in NOTEBOOK.
* Corollary 2.2: exact, also with `k = 0`. `C` depends on `m` and `ε`, not on `k`.

## Simplifications
1. **`exists_polyEquiv`:** Tau Ceti already has the linear equivalence `Projectivization.holomorphicTwistSectionsEquiv n d`. Only `(L^k).sections ≃ₗ holomorphicTwistSections n k`, `s ↦ (x ↦ s_{i(x)}(x))`, has to be built. The argument with `MvPolynomial.funext` and the point `0` disappears. `MvPolynomial.IsHomogeneous.eval_smul` passes from `x.rep` to `v`.
2. **`ConnectedSpace (CPn n)`:** from `Projectivization.instPathConnectedSpace`.
3. **`eq_of_unitary_invariant`:** no integrals of continuous functions. `ν = ν(X) • γ.map (· • x)` by `Measure.prod_apply` and `prod_apply_symm`; this is `TauCeti.eq_measure_univ_smul_map_smul_const` (module not built, 20 lines). `Matrix.unitaryGroup` acts on `ℙ` by a Mathlib instance. Transitivity comes from the instance on `TauCeti.ComplexProjectiveSpace` in `Homogeneous`, which `Volume.lean` already imports. Right invariance of the Haar measure: `isHaarMeasure_eq_of_isProbabilityMeasure`; there is no instance.
4. **`A ↦ UAU*` as an isometry:** it is the action of the unitary matrix `U ⊗ₖ Ū` (`Matrix.kronecker_mem_unitary`, `Matrix.map_star_mem_unitaryGroup_iff`), so no computation of norms is needed.
5. **Invariance of the surface measure:** `LinearIsometryEquiv.map_toSphere` instead of cones.
6. **Immersion:** at `x` take `i` = the index of `chartAt`. Then `ψ ∘ Φ = chartAt x` as functions, and `mfderiv (chartAt x)` is injective (`(mdifferentiable_chart x).mfderiv_injective`).
7. **Curvature:** compute `fderiv (fderiv (log(1+‖z‖²)))` directly with `HasFDerivAt`; no restriction to real lines.
8. **`exists_sum_decay_le`:** `BeurlingLandau/Estimates.lean` proves the same for `IsLocalized`, using only the two volume bounds. Its proof can be adapted with `L = √k`, `m = 2n`. Counting in shells, as in the blueprint, is also fine.

I looked for a route without the projector embedding (density of the image measure in a chart, or the Fubini–Study form of Tau Ceti). Both are longer: the first needs a determinant and polar coordinates, the second is on the model `Fin n → ℂ` and its modules are not built. Keep the embedding.

## For NOTEBOOK.md
* p. 884, Theorem 2.1: the metric of `M` need not be Kähler nor related to the curvature of `A`; `M` connected is understood.
* p. 885, Corollary 2.2: "for all `m, k ≥ 1` and any `ε` there is a constant `C_ε`" reads as if the constant could depend on `k`, which would be trivial. It is uniform in `k`; it depends on `m` and `ε`.
* p. 884: the identification of the norms of `H⁰(ℂℙ^{m-1}, A^k)` and `H²(𝔹_m)` holds up to a constant, which depends on the normalization of the volume.
