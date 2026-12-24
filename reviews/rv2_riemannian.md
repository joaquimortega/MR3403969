# Referee rv2: M03 (Riemannian part and the sphere)
Read: PDF pp. 884–890 (pp. 885, 886, 888 also as images); `blueprint/M03_Riemannian.md`, `M02_Core.md`; `Defs`, `Core/Basic`, `Riemannian/*`, `Sphere`; the statements of the vendored `BeurlingLandau/` that M03 uses. Lean checks: `scratch/rv2_a.lean`, `rv2_c.lean`, `rv2_d.lean` (compile without errors; "checked" below means there). Numerics: `scratch/rv2_num.py`. `rv2_b.lean` is a failed first attempt, ignore it.

## Verdict
**M03: accept after changes.** No false statement found, no blocker. One major (F1: a universe parameter, the written proof does not give the statement). F2 and F3 are minor, but they change statements, so decide them before the freeze.
Of the six remarks on the paper in M03, five are real mistakes; the one on the exponent in Jaffard's theorem is only an imprecision (N5).

| File | Verdict |
|---|---|
| `Kernels`, `Riesz`, `Equivalence`, `Bounded` | accept; F3, F4, F5 are minor |
| `Main` | accept after F1; F3, F4, F6 are minor |
| `Sphere` | accept after F2; F7 is minor |

## Findings
**F1. `exists_isEigenbasis` (Main.lean): MAJOR (statement and written proof disagree).** `∃ S : SpectralSystem M μ` leaves the universe of the index type `S.ι` free: the theorem has a fourth universe parameter (`exists_isEigenbasis.{0,0,0,5}` typechecks and gives `SpectralSystem.{0,5}`).
The proof in M03 (`exists_isLaplace`, `laplacian_eq`, "universe of the index type: that of `M`") only gives `SpectralSystem.{u,u}`, and Lean rejects it for the scaffold statement.
Fix (preferred): declare `universe u`, `M : Type u`, and write `∃ S : SpectralSystem.{u, u} M μ, IsEigenbasis I S`; four-line proof checked (`rv2_eb`).
Alternative: keep the statement, which is true, and transport `S` along `Shrink.{v} S.ι ≃ S.ι` (`S.ι` is countable by `finite_le`); checked, about 25 lines. `IsEigenbasis.isLocalized` and the theorems that take `S` should stay universe polymorphic: they are fine.

**F2. `isVolume_toSphere` (Sphere.lean): minor, before the freeze.** The hypothesis `hm : 1 ≤ m` is not used: the statement is true for `m = 0`, and a complete proof without it is in `rv2_a.lean`. `GUIDE_impl` makes the implementer stop on an unused hypothesis. Fix: remove `hm`.
The proof needs `public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Volume`, which I did not find among the imports of `BeurlingLandau/` or `BoundedPolynomials/` (it is compiled).

**F3. Unused section variables: minor, before the freeze.** `linter.unusedSectionVars` reports, on complete proofs: `[Nonempty M]` in `isReproducingKernel_iff`, `integral_mul_kernel`, `exists_bounded_of_le`; `[Nonempty M] [IsRiemannianManifold I M]` in `exists_isEigenbasis` (all four checked).
By their dependencies I expect the same for `[Nonempty M]` in `exists_integral_kernel_sq_bounds`, `exists_abs_rieszKernel_le`, `exists_integral_decay_mul_decay_le`, `exists_abs_gram_le` (`exists_diag_bounds`, `exists_integral_decay_le` and `K_le_kernel` do not have it); not compiled.
The linters must be silent and may not be suppressed, and `omit … in` changes the type of the theorem. Fix: put the `omit … in` now, or allow it explicitly in `GUIDE_impl`.

**F4. Range of parameters: minor (faithfulness).**
* `estimate2_6`, `exists_integral_kernel_sq_bounds`, `exists_abs_rieszKernel_le`, `exists_abs_gram_le` have `ε < 1`; Definition 2.10 has `0 < ε ≤ 1`. They are true for `ε = 1`: `β(0) = 1`, so by continuity `β² ≥ 1/2` on `[0, δ]` and `kernel (β²) L w w ≥ K_{δL}(w,w)/2`; the rest is unchanged. Either write `ε ≤ 1` or say in the docstring that `ε = 1` is left out.
* `proposition2_13` has `N : ℕ`; the paper says `N > m`. Real `N ∈ (m, m+1)` is not covered. It is not needed anywhere. Say it in the docstring.
* `lemma2_11`, `exists_riesz_sequence`: only one `ε` is produced. Closer to "given `ε`" and equally easy: `∃ ε₀ ∈ (0,1), ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ β, IsCutoff ε β → …`. If `ε ≤ ε₀` then `(1-ε)² ≥ (1-ε₀)²` and the dimension only grows (`E_mono`). Optional.
* `exists_isRiesz_fekete`: `hε : 0 < ε` follows from `hβ.pos`. Harmless.

**F5. Written proofs, gaps for a literal implementer: minor.**
* Names. `theorem10`, `proposition1`, `theorem3`, `exists_diag_bounds`, `exists_finrank_bounds`, `exists_sum_decay_le`, `exists_integral_decay_le`, `exists_sum_sq_le`, `tendsto_finrank`, `measure_univ_pos` are in the namespace `BL.SpectralSystem.IsLocalized`; with `open BL` alone they are unknown identifiers. Use `h.theorem10 hS …`. (`tendsto_finrank` takes the hypothesis on `κ`, that is `h.weyl`, not `h`.)
  `lemma2` is `BL.IsInterpolating.lemma2` and needs `S.integrable_mul_of_mem_E`.
* `isInterpolating_iff_isRiesz` (⇒) uses `riesz_upper_iff`, which comes later in the file. Put `riesz_upper_iff` first; separated implies `FiniteUnionSeparated` with one colour.
* `isReproducingKernel_iff`: `kernel_comm` is about `S.kernel`, not `S.K`. The symmetry of `S.K` is one line (`Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _`). Complete proof: `rv2_rk`.
* `Main.lean`: after `rw [eigenspaces_eq]`, `rw [← hE] at *` did not rewrite the hypotheses in my trials. This works: `have hE : S.E = eigenspaces I M := (funext hS.E_eq).trans (eigenspaces_eq I M).symm`, then rewrite each hypothesis. Checked for `theorem2_8` and `theorem2_4_real`; `proposition2_13` also checked.
* `exists_bounded_orthonormal_E`: M02 has real exponents and one constant `A` for two bounds. Say: `Real.rpow_natCast`, `A` the maximum, and `dist_comm` for `exists_sum_decay_le`.
Complete proofs that can be copied: `integral_mul_kernel` and `exists_bounded_of_le` (`rv2_int`, `rv2_bdd` in `rv2_d.lean`).

**F6. `IsEigenbasis.isLocalized`: the written proof is correct; a shorter route is possible.** If `S.IsComplete`, then `S` satisfies `IsLaplace` and the vendored `IsLaplace.isLocalized` applies (checked, `rv2_short`). Completeness: `∑_{λ_i ≤ L} ⟨f,φ_i⟩²` is the squared norm of the projection on `E_L`, hence the same for `S` and for the system of `exists_isLaplace`, which is complete; every finite set of indices is in some `S.idx L`. I did not compile this last step.

**F7. `isAdmissible_eigenspaces_sphere`: minor, no written proof in M03.** It is `IsContMDiffRiemannianBundle.of_le le_top` for the instance, `eigenspaces_eq`, `isAdmissible_sphere_euclidean hm` (checked). `exists_bounded_polynomials` from `theorem2_4_real` and `eigenspaces_sphere` also typechecks (up to the choice of the polynomials).

**F8. `L ≥ 1` against `L ≥ 0`: minor, to be said in a docstring.** The vendored definitions ignore `L ∈ [0,1)`. For real `L` they are not literally those of the paper: if `λ_1 < 1`, two points of `Z(L)` that collide as `L → 1⁻` violate Definitions 2.6 and 2.7 but not the Lean ones. For Theorem 2.8 nothing is lost: there are finitely many different `E_L` with `L ≤ 1`.
For `L ≥ 1`, `s/L` and `ε/(L+1)` are equivalent up to a factor 2. Theorem 2.4 is stated for all real `L`, so it is not affected.

## NOTEBOOK claims of M03
* **N1, (2.5), factor `L^m`: confirmed** (read on the page image). The layer-cake formula has no factor. The bound `L^{-m}∫t^{-m/N}dt` that follows is the bound of the integral without it.
* **N2, `n = k_{(1-2ε)L} ≥ (1-ε)k_L`: confirmed.** The ratio tends to `(1-2ε)^m < 1-ε`. On `𝕊²`, `ε = 0.1`: 0.64 against 0.9. The error is in the proof; the lemma is repaired by a smaller `ε` in the kernels.
* **N3, `L` large in Lemma 2.11: confirmed.** `β(1) = 0` by continuity, so for `L = λ_1` all kernels are the same constant function and two of them are not a Riesz sequence. It happens for integer `L`: the circle with `L = 1`, `𝕊⁴` with `L = 2`. For `L` slightly larger than `λ_1` the constants are not uniform.
* **N4, "if and only if uniformly separated": confirmed.** Better example, because `Z(L)` is a set: two different points at distance `L^{-2}`. The correct condition is a finite union of separated arrays (Theorem 3 of [13]).
* **N5, the exponent in Jaffard's theorem: not a mistake, reword.** The summability can be taken with any real exponent `N' ∈ (m, N)` and the decay with `α = N > N'`; then the paper's conclusion holds with the same `N`. Only the choice of `N'` is not said. "Use (2.6) with `N+1`" is a convenience of the formalization with natural exponents.
* **N6, `E_{L(L+m-1)}`: confirmed** (page image). With `E_L = span_{λ_i ≤ L}` and `Δφ_i = -λ_i²φ_i` it must be `E_{√(L(L+m-1))}`.

New candidates:
* p. 887, Definition 2.10 and (2.3) for `ε = 1`: `β` is only smooth on `[0,∞)`, and if `β'(0) ≠ 0` then (2.3) is false for large `N`. On the circle, `β(x) = e^{-x}χ(x)`, distance 1: `|B|(1+L)³/L` grows like `L` (36, 140, 555, 2217 for `L` = 100, 400, 1600, 6400). For `ε < 1` there is no problem. `IsCutoff` asks for an even smooth `β`, which excludes this. Harmless for the paper, where `ε` is small.
* p. 886: `G = (L^{-m/2} b_L(z_i,z_j))` is a comparison, not an equality; the factor is `1/‖B_L(·,z_i)‖`. (Also noted by rv1.)
* p. 888: `L²(𝕊^d)` should be `L²(M)`.
* p. 884: "there is no orthonormal basis of reproducing kernels" on the sphere is false for `k = 1`: at the `m+2` vertices of a regular simplex `1 + (m+1)⟨x_i,x_j⟩ = 0`. For `k = 2` there are also tight 4-designs (27 points in `ℝ⁶`; from memory, not checked against [2]). A restriction such as `k ≥ 3`, `m ≥ 2` is needed.
* p. 886, Theorem 2.8: "any `ε > 0`" should be `0 < ε < 1`.

## Checked and correct
By hand unless marked otherwise.
* **Kernels.** `ε ≥ 1` in `integral_mul_kernel` (`E_{(1-ε)L}` is `E_0` or `0`); `1 ≤ L < 1/(1-ε)` by `diag_pos`; no division by zero, the norms are at least `c L^m`; the constant `2^N` and the use of both bounds everywhere; `m = 0`. In `estimate2_3`, `ε` arbitrary is right, only `IsMultiplier` is used.
* **Riesz.** `L' = (1-ε)L ≥ 1` gives `(1-ε)L' ≥ 1-ε`, exactly the range of `hZ`; `s/L ≤ s/L'`; the duality with `f` is correct and `f ∈ E_{(1-ε)L}`, as `integral_mul_kernel` needs. Constants do not depend on `L`. `η ≥ 1` is trivial. Repeated points are excluded by the separation. `lemma2_11` is not vacuous (`exists_isCutoff`).
* **Equivalence.** Both directions with `C` independent of `L`; `m_L ≤ k_L` follows from the lower inequality; `isInterpolating_enlarged` with `(1-δ)(1+ε) = 1`, for every `ε > 0`, and the change of `Z(L)` for `L < 1` is needed and harmless. The hypothesis `hB` is satisfiable, by `S.K`.
* **Bounded.** `L < 0` gives `E_L = 0`, `n = 0`; `η ≥ 1/2` treated; the interface with `exists_bounded_orthonormal` (M02) fits: `ρ = L`, `N = m+1 < α = m+2`, all constants before `L`.
* **Main.** `m = 1` allowed (the paper has `m ≥ 2`), an extension. In a `MetricSpace` with `IsRiemannianManifold` the distance is finite, so `M` is connected. `theorem2_4`: `complexSpan` and its dimension are correct, also for `L < 0`.
* **Sphere.** The casts in `√(k * (k + m - 1))` are real, no natural subtraction (checked). `k = 0` and `m = 1` are correct; `hm` is needed in `eigenspaces_sphere` (false for `m = 0`, `k = 0`). The Tau Ceti lemmas named in M03 exist and say what is claimed.
* `rieszKernel` and `normalizedKernel μ (S.kernel β L)` agree by definition. I found no duplicate declarations between these files and `BeurlingLandau/`.
