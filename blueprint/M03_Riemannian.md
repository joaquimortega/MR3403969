# M03 `Riemannian/*`, `Sphere`
`h : S.IsLocalized m`. All constants depend on `S, β, ε, N, s` only. `L^m` is a natural power. API: `BeurlingLandau/{Basics,Estimates,PlancherelPolya,Interpolation,Fekete}.lean`. The lemmas on `S.IsLocalized` are in the namespace `BL.SpectralSystem.IsLocalized`: write `h.theorem10 hS …`, `h.proposition1`, `h.theorem3`, `h.exists_diag_bounds`, …; `lemma2` is `BL.IsInterpolating.lemma2` and needs `S.integrable_mul_of_mem_E`; `tendsto_finrank` takes `h.weyl`.
`reviews/rv2_riemannian.md` and the scratch files `../../MR3403969/scratch/rv2_{a,c,d}.lean` have complete proofs of several statements (F1, F2, F5–F7): copy them.

## Kernels.lean
**`exists_integral_kernel_sq_bounds`.** `∫B(z,w)²dμ(z) = S.kernel (β²) L w w` (`integral_kernel_sq` and `kernel_comm`). `β²` is a cut-off (`IsCutoff.sq`), so `K_{L(1-ε)}(w,w) ≤ kernel(β²)(w,w) ≤ K_L(w,w)` (`K_le_kernel`, `kernel_le_K`). Upper: `exists_diag_bounds`. Lower: if `L(1-ε) ≥ 1`, `exists_diag_bounds` at `L(1-ε)`; if `1 ≤ L < 1/(1-ε)`,
`diag_pos` gives `≥ c ≥ c(1-ε)^mL^m`. For `ε = 1`: `β(0) = 1`, so `β² ≥ 1/2` on `[0,δ]` for some `δ ∈ (0,1)`, `kernel(β²)(w,w) ≥ K_{δL}(w,w)/2`, and the same argument with `δ` in the place of `1-ε`. (This works for all `ε ≤ 1` at once.)
**`integral_mul_kernel`.** `transform_eq_sum`-like: `f = ∑_{λ_i ≤ (1-ε)L} c_iφ_i`, `∫fφ_i = c_i`, `β(λ_i/L) = 1` as `0 ≤ λ_i/L ≤ 1-ε`. If `(1-ε)L < 0` then `f = 0`.
**`exists_abs_rieszKernel_le`.** (2.3) `kernel_decay` divided by `√(cL^m)`; `L^m/√(L^m) = √(L^m)`.
**`exists_integral_decay_mul_decay_le`.** p. 888. `M = A ∪ B`, `A = {2d(z,w) ≥ d(w,w')}`, `B = {2d(z,w') ≥ d(w,w')}` (triangle inequality). On `A`, `1 + Ld(z,w) ≥ (1 + Ld(w,w'))/2`, so the integrand is at most `2^N(1+Ld(w,w'))^{-N}L^m(1+Ld(z,w'))^{-N}`, and the integral of the last factor is bounded (`exists_integral_decay_le` with `ρ = 0`).
Without splitting: the integrand is at most the sum of the two bounds everywhere. NOTEBOOK: in (2.5) the printed factor `L^m` on the right is spurious.
**`exists_abs_gram_le`.** `∫B(z,w)B(z,w')dμ(z) = S.kernel (β²) L w w'` (orthonormality; proof of `integral_kernel_sq`), then `kernel_decay` for the multiplier `β²` and the lower bound of the norms. (The paper says this too, "one can apply (2.3) to `β_ε²`"; then the integral is not needed. Both are formalized.)

## Riesz.lean
**`exists_riesz_upper`** (p. 888, first part of the proof of Lemma 2.11). Let `F = ∑a_jb(·,z_j) ∈ E_L`. Duality: `‖F‖² = ∑_j a_j∫F b(·,z_j) = ∑_j a_j‖B(·,z_j)‖^{-1}G(z_j)`, `G = transform β L F ∈ E_L`, `‖G‖ ≤ ‖F‖` (`integral_transform_sq_le`). By Cauchy–Schwarz, `‖B‖^{-2} ≤ C/L^m ≤ C'/k_L` and Plancherel–Pólya (`exists_sum_sq_le`):
`‖F‖² ≤ (∑a_j²)^{1/2}(C'k_L^{-1}∑G(z_j)²)^{1/2} ≤ C''(∑a_j²)^{1/2}‖F‖`. Divide (if `‖F‖ = 0`, trivial).
**`exists_isRiesz_fekete`.** `theorem10 h hS hε hε1 hZ`: `Z((1-ε)L')` is interpolating for `E_{L'}`, `L' ≥ 1`; `IsInterpolating.lemma2`: constant `C₁`: for all `c` there is `f ∈ E_{L'}`, `f(z_j) = c_j`, `‖f‖² ≤ (C₁/k_{L'})∑c_j²`. `L' = (1-ε)L`. Lower inequality: take `c_j = a_j‖B(·,z_j)‖ =: a_jν_j`. By `integral_mul_kernel`,
`∫fF = ∑_j a_jν_j^{-1}f(z_j) = ∑a_j²`; so `(∑a_j²)² ≤ ‖f‖²‖F‖² ≤ (C₁/k_{L'})max ν_j²∑a_j²‖F‖²`, `ν_j² ≤ CL^m ≤ C'k_{L'}` (`exists_finrank_bounds` at `L' ≥ 1`). This is the projection argument of the paper in dual form (`P_{(1-ε)L}F` against `f`). Upper inequality: `proposition1` gives separation `s/L' ≥ s/L`, and `exists_riesz_upper`
(`L ≥ 1`). One constant: the maximum.
NOTEBOOK: the paper takes `n = k_{(1-2ε)L}` points and says `n ≥ (1-ε)k_L`; but `k_{(1-2ε)L}/k_L → (1-2ε)^m < 1-ε`. The `ε` of the kernels has to be smaller than the `ε` of the proportion.
**`exists_finrank_ratio`.** `tendsto_finrank` (constant `κμ(M) > 0`, `weyl`, `measure_univ_pos`): `k_{ρL}/k_L → ρ^m`, `ρ = (1-ε)²`. Choose `ε` with `(1-ε)^{2m} > 1-η`.
**`exists_riesz_sequence`.** `ε` of `exists_finrank_ratio`; `Z(L)` a Fekete set of `E_L` for each `L` (`exists_isFekete`, `continuous_of_mem_E`); `n = k_{(1-ε)²L}` (`IsFekete.finrank_eq`), `≤ k_L` (`E_mono`, `Submodule.finrank_mono`); `L₀ ≥ 1/(1-ε)²`. Separation: `proposition1`. The statement is for all `ε ≤ ε₀`: `(1-ε)² ≥ (1-ε₀)²` and dimensions grow (`E_mono`).
NOTEBOOK: `L` must be large: if `L = λ_1` the kernels vanish on the first eigenspace (`β(1) = 0`) and there are not enough of them.

## Equivalence.lean
**`isReproducingKernel_iff`.** `S.K L` is one (`reproducing`, `kernel_comm`); uniqueness: the difference of two in the first variable is in `E_L` and orthogonal to `E_L` (`eq_zero_of_integral_sq_nonpos`).
**`isInterpolating_iff_isRiesz`.** `ν_j² = ‖K(·,z_j)‖² = K(z_j,z_j) ≃ L^m ≃ k_L`. (⇒) lower inequality as above with `reproducing`; upper: `proposition1`, then `riesz_upper_iff` or directly Plancherel–Pólya. (⇐) By the lower inequality the `k_j = K(·,z_j)/ν_j` are linearly independent in `E_L`: `m_L ≤ k_L`. Given `c`, the Gram matrix `G` is invertible; solve `Ga = (c_j/ν_j)`,
`f = ∑a_jk_j`: `f(z_i) = ν_i⟨f,k_i⟩ = ν_i(Ga)_i = c_i`, and `‖f‖² = a·Ga ≤ C∑(c_j/ν_j)² ≤ (C'/k_L)∑c_j²`. Conclude with `isInterpolating_of_uniform`. (`isRiesz_iff_gramMatrix` of M02 helps.)
**`riesz_upper_iff`** (first in the file). Duality: for `f ∈ E_L`, `f(z_j) = ν_j⟨f,k_j⟩`. The bound `‖∑a_jk_j‖² ≤ C∑a_j²` for all `a` is equivalent to `∑⟨f,k_j⟩² ≤ C‖f‖²` for all `f ∈ E_L` (one operator and its adjoint), that is `∑f(z_j)²/ν_j² ≤ C‖f‖²`, that is `PlancherelPolya μ S.E Z`; `theorem3`.
NOTEBOOK: the paper says "if and only if `𝒵` is uniformly separated"; a separated array with each point repeated twice satisfies the inequality.
**`isInterpolating_enlarged`** (Remark 2.9). `δ = ε/(1+ε)`, `(1-δ)(1+ε) = 1`. `theorem10` with `δ` needs Fekete sets for `L ≥ 1-δ`; only `L ≥ 1` is given: replace `Z(L)`, `L < 1`, by other Fekete sets. Evaluate at `L' = (1+ε)L ≥ 1`: `lemma2` gives uniform interpolation at the points `Z((1-δ)L') = Z(L)`; `isInterpolating_of_uniform`. (Rewriting `(1-δ)((1+ε)L) = L` inside
`Z.pt` needs `subst`/`congr` care: state an auxiliary lemma for a family `Z` and `L₁ = L₂`.)

## Bounded.lean
**`exists_bounded_of_le`.** Enumerate `S.idx L` (`finrank_E`); `|φ_i(x)|² ≤ K_{L₀}(x,x)`, continuous on a compact space. For `L < 0`, `E_L = 0`.
**`exists_bounded_orthonormal_E`** (Theorem 2.4). (`Real.rpow_natCast` for the exponents; one constant `A` = maximum of two.) `ε = ε₀, β` from `exists_riesz_sequence` and `exists_isCutoff`; `N = m+1`, `α = m+2`. For `L ≥ L₀` apply `exists_bounded_orthonormal` (M02, `𝕜 = ℝ`, `ρ = L`, `U = hartleyMatrix n`, `u = 2`): Riesz lower bound; `exists_abs_gram_le` with `m+2`; `exists_sum_decay_le` with `ρ = 0`; `exists_abs_rieszKernel_le` with `m+1`,
and `L^m ≤ C k_L ≤ C'n`: here `n ≥ (1-η)k_L` with `η < 1` (if `η ≥ 1/2`, use `1/2`). `s_i` is in the span of the kernels, so in `E_L` (`kernel_mem_E`, symmetry). For `L ≤ L₀`: `exists_bounded_of_le`; `n = k_L`.
NOTEBOOK (precision, not a mistake): Jaffard's theorem needs an exponent of decay strictly larger than the exponent of summability; the paper does not say which exponent of summability it takes: any number in `(m, N)`. With natural exponents, use (2.6) with `N+1`.

## Main.lean
`obtain rfl := isVolume_iff.1 hμ; rw [eigenspaces_eq]`; `obtain ⟨S, hS⟩ := exists_isLaplace I M; have h := hS.isLocalized hm; have hE : S.E = bandlimited I M := funext hS.E_eq`. In the first section there is no distance: `let _ : MetricSpace M := MetricSpace.ofRiemannianMetric I M` as in `MR2956935/BeurlingLandau/Examples/Fekete.lean` (`../MR2956935`, read only).
**`theorem2_4`** from `theorem2_4_real`: compose with `ofReal`. `finrank_ℂ (complexSpan V) = finrank_ℝ V`: a basis of `V` remains a `ℂ`-basis of the span (real and imaginary parts).
**`theorem2_8`**: `theorem10`. **`uniformlySeparated_of_isInterpolating`**: `proposition1`. **`proposition2_13`**: `exists_sum_decay_le` with `ρ = 0`.
**`exists_isEigenbasis`**: `exists_isLaplace`, `laplacian_eq` (`rv2_eb`).
In practice: `have hE : S.E = eigenspaces I M := (funext hS.E_eq).trans (eigenspaces_eq I M).symm`, then rewrite each hypothesis.
**`IsEigenbasis.isLocalized`**: *short route* (F6 of rv2): show `S.IsComplete`, then `S` is `IsLaplace` and `IsLaplace.isLocalized` applies. Completeness: `∑_{λ_i ≤ L}⟨f,φ_i⟩²` is the squared norm of the projection of `f` on `E_L`, the same for `S` and for the system `S'` of `exists_isLaplace`, which is complete; and every finite set of indices is in some `S.idx L`. *Other route*: let `S'` be the system of `exists_isLaplace`. Show `S.kernel H L = S'.kernel H L` for every `H`, `L`; then all the fields of `IsLocalized` pass from `S'` to `S` (`S.K L = S.kernel 1 L`). Both families are orthonormal, consist of eigenfunctions and span the same finite dimensional `E_L`. `⟨φ_i,φ'_j⟩ = 0` if `λ_i ≠ λ'_j` (the Laplacian is symmetric:
see the proof of `SpectralSystem.IsLaplace.E_eq`, `integral_mul_laplaceBeltrami_right_eq_left`). With `U_ij = ⟨φ_i,φ'_j⟩` for `λ_i,λ'_j ≤ L`: `φ_i = ∑_jU_ijφ'_j`, `φ'_j = ∑_iU_ijφ_i`; so `∑_iH(λ_i/L)φ_i(z)φ_i(w) = ∑_{i,j}H(λ'_j/L)U_ijφ_i(z)φ'_j(w) = ∑_jH(λ'_j/L)φ'_j(z)φ'_j(w)`.
The remaining theorems are the abstract ones.

## Sphere.lean
**`isAdmissible_eigenspaces_sphere`**: `IsContMDiffRiemannianBundle.of_le le_top` for the instance, `eigenspaces_eq`, `isAdmissible_sphere_euclidean hm`.
**`eigenspaces_sphere`.** `eigenspaces_eq`. (⊆) An eigenfunction `f ≠ 0`, `Δf = -l²f`, is the restriction of a harmonic homogeneous polynomial of degree `d` with `l² = d(d+m-1)` (`TauCeti.eq_harmonicSphereRestriction_of_laplaceBeltrami_eq_neg_mul`); `d(d+m-1) ≤ k(k+m-1)` gives `d ≤ k` (`strictMono_natCast_mul_add_sub_one`). (⊇) A polynomial of degree `≤ k` is a sum of homogeneous
ones, and on the sphere a homogeneous one is a sum of harmonic ones of degree `≤ k`: `MvPolynomial.homogeneousSubmodule_eq_iSup_map_mulLeft_normSq_pow`; copy the argument of `isAdmissible_sphere_euclidean` in `BeurlingLandau/Examples/Sphere.lean`. NOTEBOOK: `E_{k(k+m-1)}` in the paper should be `E_{√(k(k+m-1))}`.
**`isVolume_toSphere`.** `isVolume_iff`; `toSphere volume = comap of μHE[m]` (`TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure`) and `map_subtypeVal_riemannianVolume_sphere_eq_restrict_euclideanHausdorffMeasure`; the inclusion is a measurable embedding.
**`exists_bounded_polynomials`.** `theorem2_4_real` at `L = √(k(k+m-1))`; an element of the span is the restriction of one polynomial of degree `≤ k` (these restrictions are a submodule). Connectedness of the sphere: `isConnected_sphere`, `m ≥ 1`.

## Implementation notes
Differences between the final proofs and this document.

* **Shared lemmas on normalized kernels** (`Kernels.lean`, for any kernel `B`): `sum_mul_normalizedKernel_mem`, `integral_mul_sum_normalizedKernel`, `sum_sq_le_of_interpolant` (the lower Riesz inequality from interpolation, used in `exists_isRiesz_fekete` and in (2.2)), `le_mul_sum_sq_of_eq_sum_mul` (the duality argument of the upper inequality), `sum_div_sqrt_sq_le`, `le_of_sq_le_mul_self`, and `kernel_left_mem_E`.
* **(2.6)** (`exists_abs_gram_le`) is proved from the kernel of `β²` (`integral_kernel_mul_kernel`). The integral estimate `exists_integral_decay_mul_decay_le` is formalized too, but no proof uses it.
* **`exists_isRiesz_fekete`** and the direction (⇒) of (2.2): the interpolant is paired with `∑ a_j b(·, z_j)` through `sum_sq_le_of_interpolant`.
* **`isInterpolating_iff_isRiesz`** is split into the private lemmas `isRiesz_of_isInterpolating` and `isInterpolating_of_isRiesz`. In (⇐), `m_L ≤ k_L` comes from the injectivity of the synthesis operator `a ↦ ∑ a_j k(·, z_j)`, and the Gram matrix is used as a linear map on `ℝ^{m_L}`, inverted because it is injective.
* **`riesz_upper_iff`**: both directions are proved by duality and Cauchy–Schwarz, without adjoint operators.
* **Main.lean**: the private lemma `exists_system` gives the finite volume and the localized spectral system used by the theorems on manifolds. `finrank ℂ (complexSpan V) ≤ finrank ℝ V` is proved (only the inequality is needed).
* **`IsEigenbasis.isLocalized`**: the short route (completeness) is the one formalized.
