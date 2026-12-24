# M05 `Projective/*`: Corollary 2.2
`ℂℙⁿ = ℙ ℂ (Fin (n+1) → ℂ)`, `m = n+1`. `i`-th affine chart `[v] ↦ (v_j/v_i)_{j≠i}`. Tau Ceti: `Geometry/Manifold/Instances/Projectivization.lean`, `Geometry/Manifold/Projectivization/{LineBundle,LineBundle/Sections,Projector}.lean`, `LinearAlgebra/Projectivization/HermitianProjector.lean`.
## Space.lean
The charts are the Tau Ceti ones followed by the linear isomorphism `Λ : (Fin n → ℂ) ≃L[ℂ] Cn n`. Transition maps are `Λ∘τ_ij∘Λ⁻¹`, smooth (complex and real: `isManifold_of_contDiffOn`, `contDiffOn_affineChart_symm_trans`; real by `restrict_scalars`). Connected: image of `{v ≠ 0}`, connected in `ℂ^{n+1}`, `n ≥ 0`.
`mdifferentiableOn_iff`: differentiability in the chart at `x`; the two charts at `x` are the same up to `Λ` (the index is the same `choose`), so `mdifferentiableAt_iff` and composition with `Λ`. `contMDiffOn_of_mk`: on `U_i`, `f = g∘(insertNth i 1)∘chart_i`.
## Hyperplane.lean
Fields of `hyperplaneBundle`: `g_ij = v_j/v_i` is `twistTransition 1 j i` (`contMDiffOn_twistTransition`, `mdifferentiableOn_iff`); cocycle identities by `field_simp`; `φ_i` smooth by `contMDiffOn_of_mk` with `g(v) = log ∑|v_j/v_i|²`, the sum is `≥ 1`; `φ_i - φ_j = log(|v_j|²/|v_i|²) = log|g_ij|²`.
**`isPositive_hyperplaneBundle`.** At `x`, frame `i`, chart `j` (the index of `chartAt`): `φ_i∘chart⁻¹(z) = log(1+|z|²) - log|ℓ(z)|²`, `ℓ(z)` = the `i`-th homogeneous coordinate (affine holomorphic, `≠ 0` near the point). `levi (log|ℓ|²) = 0` (`FM.levi_log_norm_sq`). For `u = log(1+|z|²)`:
`levi u z v = ((1+|z|²)|v|² - |⟨v,z⟩|²)/(1+|z|²)² ≥ |v|²/(1+|z|²)² > 0` by Cauchy–Schwarz. Computation: on the real line `t ↦ z+tv`, `q(t) = 1+|z|²+2t re⟨z,v⟩+t²|v|²`, `(log q)''(0) = 2|v|²/q - (2re⟨z,v⟩)²/q²`; add the same for `iv`: `re⟨z,v⟩² + re⟨z,iv⟩² = |⟨z,v⟩|²`; divide by 4.
**`exists_polyEquiv`.** Given `s`, the function `x ↦ s_{i(x)}(x)`, `i(x)` = the index of `twistCore` at `x`, is a holomorphic section of `𝒪(k)` of Tau Ceti (`mdifferentiable_section_twistCore_iff`: in the frame `j` its coordinate is `s_j`), so it is `homogeneousSection k P` for one homogeneous `P` (`mdifferentiable_section_twistCore_natCast_iff`), and `s_i([v]) = P(v)/v_i^k` on `U_i` by the
cocycle relation `s_i = g_ij^k s_j`. Conversely `P ↦ (P(v)/v_i^k)_i`, `0` outside `U_i`. `P(v) = Q(v)` for all `v ≠ 0` implies `P = Q` (`MvPolynomial.funext`; for `v = 0` by continuity or `homogeneousSection_eq_zero_iff`).
**`val_mul_conj_val`.** `val s [v] = P(v)/v_i^k · e^{-kφ_i/2}`, `e^{-kφ_i} = |v_i|^{2k}/‖v‖^{2k}`; the product is `P(v)conj(Q(v))/|v_i|^{2k}·|v_i|^{2k}`.
## Volume.lean
**`hopf`**: a unit vector is not `0`. Continuous and surjective.
**`eq_of_unitary_invariant`.** `G = U(n+1)`, compact group with its Haar probability measure `γ`; it acts continuously and transitively on `ℂℙⁿ` (transitive on the sphere: `TauCeti/Geometry/Sphere/Unitary.lean`). The map `T` of the statement is the action of `U` (determined by `T∘hopf`, as `hopf` is surjective). For `f` continuous: `∫f dν = ∫_G∫f(gx)dν(x)dγ(g) = ∫(∫_Gf(gx)dγ(g))dν(x)`, and the
inner integral does not depend on `x`: `x = hx₀` and `γ` is right invariant (compact groups are unimodular). So `∫f dν = ν(1)·c(f) = ∫f dν'`; finite measures with the same integrals of continuous functions are equal (`MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure`). `G` can be `Matrix.unitaryGroup (Fin (n+1)) ℂ`.
**`exists_metric`.** `Φ : ℂℙⁿ → W = EuclideanSpace ℂ (Fin (n+1) × Fin (n+1))`, `Φ([v])_{ab} = v_a conj(v_b)/‖v‖²` (`hermitianProjector`), `W` with its real scalar product. Smooth (`contMDiffOn_of_mk` on each `U_i`), injective (`hermitianProjector_injective`). Immersion: near `x ∈ U_i`, `v_j/v_i = Φ_{ji}/Φ_{ii}` (`affineChart_eq_hermitianProjector_div`), so the chart is a smooth
function of `Φ`: the differential of `Φ` is injective. (Model: `isImmersion_projector` in the real case.) `g = inducedRiemannianMetric Φ`. Its volume `V` satisfies `Φ_*V = μHE[2n]` restricted to `range Φ` (`map_riemannianVolume_eq_restrict_euclideanHausdorffMeasure_of_inner_mfderiv`); `FM.IsVolume` is the Riemannian volume (`FeketeManifolds/Geometry/Volume.lean`, `isVolume_iff` is
private there: see the corrections at the end). For `U` unitary, `A ↦ UAU*` is a linear isometry of `W` that preserves `range Φ` and `Φ(Ux) = UΦ(x)U*`: `V` is invariant. The image of the surface measure is invariant because linear isometries preserve `volume` and `toSphere` is defined by cones (`Measure.toSphere_apply'`). `V` is finite and not `0`:
`c = V(ℂℙⁿ) > 0`, and `eq_of_unitary_invariant`.
## Main.lean
**`corollary2_2`.** `m = n+1`. If `n = 0`: the space is spanned by `z^k`, `|z^k| = 1` on the sphere, one polynomial, dimension `1`; with total mass `1` it is orthonormal. If `n ≥ 1`: metric of `exists_metric`, `theorem2_1` for `hyperplaneBundle n`, `P_i = e(s_i)` (`exists_polyEquiv`), and `c∫P_i conj(P_j)dσ = ∫val(s_i)conj(val(s_j))dV = δ_ij` (`val_mul_conj_val`, `integral_map`). So `√c P_i` are
orthonormal for `sphereMeasure`, bounded by `√c C`. `|P_i(v)| = |val s_i [v]|` on the sphere. Dimensions agree by `e`.
Total mass: `H²(𝔹_m)` has the normalized measure; another constant multiple of the surface measure only changes the constant.
## Corrections and simplifications after the review (rv3)
* `exists_metric`: `import all FeketeManifolds.Geometry.Volume`, the distance `MetricSpace.ofRiemannianMetric` on `CPn n`, and `FM.isVolume_iff.2 rfl`.
* `corollary2_2`: `integral_map` needs the measurability of `val s_i · conj(val s_j)`: `hopf` is a quotient map (continuous, closed, surjective) and the composition is `P_i conj(P_j)`, continuous. Add `continuous_hopf`, `surjective_hopf`, `isQuotientMap_hopf`.
* `exists_polyEquiv`: the converse family is `0` outside `U_i` with an explicit `if` (for `k = 0`, `P/0^0 = P`). Shorter: `Projectivization.holomorphicTwistSectionsEquiv`.
* `eq_of_unitary_invariant`: Fubini on `U(n+1) × ℂℙⁿ` (`Measure.prod_apply`, `prod_apply_symm`), without integrals of continuous functions.
* The isometry `A ↦ UAU*` is the action of `U ⊗ₖ Ū`. Invariance of the surface measure: `LinearIsometryEquiv.map_toSphere`.
* Curvature: compute `fderiv (fderiv (log(1+‖z‖²)))` directly.
* Complete drafts of all the proofs: `scratch/rv3_{b,d,e,f,g}.lean` (local).
## Implementation notes
* The embedding by projectors (`projectorEmbedding`, its smoothness, injectivity, immersion and equivariance) is in its own file `Projective/Embedding.lean`, imported by `Volume.lean`.
* The action of `U(n+1)` on the unit sphere is Tau Ceti's (`Matrix.UnitaryGroup.instMulActionUnitSphere`); transitivity on `ℂℙⁿ` comes from that of the linear isometries on the sphere, not from `Topology/ComplexProjectiveSpace`.
* `eq_of_unitary_invariant` assumes directly that `ν` and `ν'` are invariant under every unitary matrix (before: under continuous maps `T` of `ℂℙⁿ` lifting each linear isometry).
* `toLinearIsometryEquiv_eq_toLp_mulVec` is gone (it was `Matrix.UnitaryGroup.toLinearIsometryEquiv_apply`); equivariance of the embedding is `Projectivization.hermitianProjector_unitary_smul`.
* Connectedness of `ℂℙⁿ` needs no instance of ours.
* Library duplicates kept because the Tau Ceti modules are not compiled in the shared store: `eq_measure_univ_smul_map` (`MeasureTheory/Group/Action`), the `ContinuousSMul` instance on `ℂℙⁿ` (`Topology/Algebra/Projectivization/Action`), `hopf` and its continuity and surjectivity (`Topology/ComplexProjectiveSpace/Projectivization`), `sphereMeasure` (`Probability/Distributions/Uniform/Sphere/Basic`).
