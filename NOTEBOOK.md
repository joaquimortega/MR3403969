# Notebook: J. Marzo, J. Ortega-Cerdà, *Uniformly bounded orthonormal polynomials on the sphere*

Pages are those of the printed version (Bull. London Math. Soc. 47 (2015), 883–891), which is the authoritative source. The main results (Theorems 2.1 and 2.4, Corollary 2.2) are correct. The names in parentheses are those of the Lean declarations. `m` is the dimension of `M`, `k_L = dim E_L`.

## 1. Mistakes, gaps and points that need a precision

1. **Page 884, "there is no orthonormal basis of reproducing kernels for the space of polynomials of degree at most `k`".** This is false for `k = 1`: at the `m + 2` vertices of a regular simplex inscribed in `𝕊^m` one has `1 + (m+1)⟨x_i, x_j⟩ = 0`, so the kernels are orthogonal. Tight 4-designs (`k = 2`) also exist in some dimensions.
   *Fix*: say it for `k ≥ 3`, which is the range of the theorem of Bannai and Damerell quoted there. (A remark, not used; not formalized.)
2. **Page 885, the space of polynomials of degree at most `L`** is `E_{√(L(L+m-1))}`, not `E_{L(L+m-1)}`, because `E_L` is spanned by the eigenfunctions with `λ_i ≤ L` and `Δφ_i = -λ_i² φ_i` (`eigenspaces_sphere`).
3. **Page 886, "assume that `m_L → ∞`"** is not needed for arrays. No result uses it.
4. **Page 886, the Gram matrix** `(L^{-m/2} b_L(z_{L,i}, z_{L,j}))` is only comparable with `(⟨b_L(·,z_{L,i}), b_L(·,z_{L,j})⟩)`. The exact factor is `1/‖B_L(·,z_{L,i})‖`.
5. **Page 886, "the right-hand side inequality in (2.2) holds if and only if `𝒵` is uniformly separated".** Only "if" is true: two different points at distance `L^{-2}` satisfy it. *Fix*: a finite union of uniformly separated arrays (`riesz_upper_iff_finiteUnionSeparated`). The proofs use only the implication which is right.
6. **Page 886, Theorem 2.8**: "for any `ε > 0`" must be `0 < ε < 1` (`theorem2_8`).
7. **Page 887, Definition 2.10 with `ε = 1`.** The function `β` is only assumed smooth on `[0, ∞)`, and for `ε = 1` it need not be constant near `0`. If `β'(0) ≠ 0`, then `λ ↦ β(|λ|)` is not smooth and (2.3) fails for large `N` (observed numerically on the circle). *Fix*: `0 < ε < 1`. In Lean the cut-off is an even smooth function, and then `ε = 1` is allowed too (`estimate2_3`, `estimate2_6`).
8. **Page 887, Lemma 2.11.** (a) The number of points in the proof is `n = k_{(1-2ε)L}`, and `k_{(1-2ε)L}/k_L → (1-2ε)^m`, which is smaller than `1 - ε`; so the bound `n ≥ (1-ε) dim E_L` fails for these points. On `𝕊²` with `ε = 0.1` the proportion is `0.64`.
   *Fix*: the parameter of the kernels must be smaller than the one of the proportion; the final result only needs a proportion that tends to `1`. (b) `L` must be large: if `L = λ_1`, then `β(1) = 0` and all the kernels are the same constant function. (`lemma2_11`)
9. **Page 888, "By duality".** The norms `‖B_L^ε(·,z_j)‖` depend on `j` and cannot be taken out of the sum; one must change `a_j` by a comparable `a_j'` first. The same precision is needed for the lower inequality.
10. **Page 888, `L²(𝕊^d)`** must be `L²(M)`.
11. **Page 888, (2.5)**: the factor `L^m` on the right-hand side is wrong. The bound that follows, `L^{-m} ∫ t^{-m/N} dt`, is the one of the integral without this factor.
12. **Page 889, Theorem 2.12 (Jaffard): the constants** depend also on the norm of `A^{-1}` in `ℓ²` (and on `α` and `N`). Example: `X` a point and `A = (δ)`, `δ → 0`. In the application these norms are bounded by Lemma 2.11 (`theorem2_12`).
13. **Page 889, the application of Theorem 2.12.** The theorem needs an exponent of decay larger than the exponent of summability, and (2.6) and Proposition 2.13 are used with the same letter `N`. It is not a mistake: the summability holds for any exponent `N' ∈ (m, N)`, but this must be said. In Lean the exponents are natural numbers, and (2.6) is used with `m + 2` and the summability with `m + 1`.
14. **Page 890, the end of the proof of Theorem 2.4.** The construction is only valid for `L` large (item 8). For bounded `L` there are finitely many different spaces `E_L`, and any orthonormal basis is enough (`exists_bounded_of_le`).
15. **Misprints.** Pages 885 and 887: the sums `∑_{i=1}^{k_L}` that define `B_L` and `B_L^ε` should run over `λ_i ≤ L`, because the first eigenfunction has index `0`. Page 887, Remark 2.9: "if `𝒵(L)` *is* a set of Fekete points".

The estimate for the reproducing kernels with `N = 1` (pages 887 and 889), the comments on the absence of Riesz bases (page 884), the admissibility of the projective spaces and of the products (page 885) and the history of inner functions (page 883) are not used in the proofs and are not formalized.

## 2. What is proved in another way, and why

1. **Jaffard's theorem** is quoted from [8]. We prove it (`theorem2_12`) with the argument of Brandenburg: `‖A²‖_decay ≤ C ‖A‖_decay^{1+γ} ‖A‖_{ℓ²}^{1-γ}`, `γ < 1`, so the decay constants of the powers of `R`, `‖R‖ < 1`, are summable. The inverse and the inverse square root are power series in `R = 1 - A/b`.
2. **Theorem 2.8** (Fekete points are interpolating), the estimate (2.3) and the Plancherel–Pólya inequality are quoted from [12, 13, 17]. They are proved in the vendored project `BeurlingLandau`, the formalization of [13]; no result is taken as a hypothesis.
3. **Theorem 2.1.** The facts on Fekete points and on Bergman kernels are quoted from [3, 9]. They are proved in the vendored project `FeketeManifolds`, the formalization of [9]. The metric of `M` need not be Kähler nor related to the curvature of `A`, and `k = 0` is allowed. `M` is connected and of positive dimension, which the paper does not say.
4. **Corollary 2.2.** The constant `C_ε` depends on `m` and `ε`, not on `k`; the printed sentence can be read in another way. The paper uses that the `L²` norm of a section of `𝒪(k)` with the Fubini–Study metric is the norm of the polynomial on the sphere, which holds up to a constant that depends on the normalization of the volume. In Lean the volume of `ℂP^{m-1}` is compared with the image of the measure of the sphere by the invariance under the unitary group. For `m = 1` the corollary is trivial.

## 3. Simplifications

1. **Real functions.** With the Hartley matrix `(cos(2πij/n) + sin(2πij/n))/√n`, which is real and orthogonal, in the place of `(ζ^{ij})/√n`, the functions of Theorem 2.4 are real valued. On the sphere they are polynomials with real coefficients (`theorem2_4_real`, `exists_bounded_polynomials`). The matrix `(ζ^{ij})` gives functions in the complexification of `E_L`.
2. **Jaffard's theorem with only the polynomial condition.** The exponential condition follows from the polynomial one, because `e^{-εt} ≤ C (1+t)^{-N}`. The proof above does not use it.
3. **The integral in (2.6)** does not need the splitting `M = A ∪ B`: the integrand is at most the sum of the two bounds at every point (`exists_integral_decay_mul_decay_le`).
4. **(2.6) without integrals**: `∫ B^ε_L(z,w) B^ε_L(z,w') dV(z)` is the kernel with the function `β²`, so (2.6) is (2.3) for `β²`. The paper mentions it, and then estimates the integral, which is not needed. (`estimate2_6` is proved in this way; the estimate of the integral is formalized as a separate lemma, item 3, and is not used.)
