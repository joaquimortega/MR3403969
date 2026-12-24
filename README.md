# Formalization of Marzo–Ortega-Cerdà, *Uniformly bounded orthonormal polynomials on the sphere* (2015)

A Lean 4 / Mathlib formalization of

> J. Marzo, J. Ortega-Cerdà, *Uniformly bounded orthonormal polynomials on the sphere*, Bull. London Math. Soc. 47 (2015), 883–891. MR3403969.

The formalization was directed by one of the authors (J. Ortega-Cerdà).

## What is proved

> **Theorem (sphere).** For each `ε > 0` there is a constant `C` such that, for each degree `k`, the space of polynomials of degree at most `k` on the sphere `𝕊^m` has an orthonormal system, bounded by `C`, with at least `(1 - ε)` times as many elements as its dimension.

The paper proves the same for the sections of the powers of a positive line bundle (Theorem 2.1), for the homogeneous holomorphic polynomials (Corollary 2.2) and for the eigenfunctions of the Laplacian of an admissible Riemannian manifold (Theorem 2.4).

| Paper | Lean (namespace `UBP`) |
|---|---|
| **Theorem 2.1**: positive line bundles | `theorem2_1` |
| **Corollary 2.2**: homogeneous polynomials in `m` complex variables | `corollary2_2` |
| **Theorem 2.4**: admissible Riemannian manifolds | `theorem2_4`; with real functions, `theorem2_4_real` |
| Abstract: polynomials on the sphere `𝕊^m` | `exists_bounded_polynomials` |
| The polynomials of degree at most `k` are `E_L`, `L = √(k(k+m-1))` (corrected) | `eigenspaces_sphere` |
| Reproducing kernels | `isReproducingKernel_iff` |
| Definition 2.6, inequalities (2.2) and Gram matrices are equivalent | `isInterpolating_iff`, `isInterpolating_iff_gramMatrix` |
| Interpolating arrays are uniformly separated | `uniformlySeparated_of_isInterpolating` |
| The upper inequality of (2.2) and separation (corrected) | `riesz_upper_iff_finiteUnionSeparated` |
| **Theorem 2.8**, Remark 2.9: Fekete points are interpolating | `theorem2_8`, `remark2_9` |
| (2.3): decay of the Bochner–Riesz type kernels | `estimate2_3` |
| **Lemma 2.11**: Riesz sequences of these kernels | `lemma2_11` |
| (2.6): decay of the Gram matrix | `estimate2_6` |
| **Theorem 2.12** (Jaffard) | `theorem2_12` |
| **Proposition 2.13** | `proposition2_13` |
| End of the proof: from a localized Gram matrix to bounded orthonormal functions | `exists_bounded_orthonormal` |
| There are bases of eigenfunctions, and all satisfy the estimates | `exists_isEigenbasis`, `IsEigenbasis.isLocalized` |

There are no hypotheses from the literature. The results that the paper quotes are proved: Jaffard's theorem here, and Weyl's law, the decay of the kernels, the Plancherel–Pólya inequality and the interpolation at the Fekete points in two vendored projects (references [13] and [9] of the paper).

Not formalized, because the proofs do not use them: the bound for the reproducing kernels with `N = 1`, the comments on orthonormal and Riesz bases of reproducing kernels, the admissibility of the projective spaces and of the products, and the history of inner functions.

## What the formalization found

The main theorems are correct. [`NOTEBOOK.md`](NOTEBOOK.md) lists the points that need a correction or a precision; the main ones:

- **Lemma 2.11** (8): the number of points in the proof is not `(1 - ε) dim E_L`, and `L` must be large. The parameter of the kernels must be smaller than the one of the proportion.
- **Theorem 2.12** (12): the constants depend also on the norm of the inverse matrix in `ℓ²`.
- **The upper inequality in (2.2)** (5) characterizes the finite unions of separated arrays, not the separated ones.
- **The polynomials of degree at most `L`** (2) are `E_{√(L(L+m-1))}`.
- **(2.5)** (11) has a factor `L^m` too many.
- A simplification: with a real matrix in the place of the Fourier matrix, the orthonormal functions are real valued.

A corrected version of the paper is [`fixed/bounded_polynomials_fixed.pdf`](fixed/bounded_polynomials_fixed.pdf).

## Status

**No `sorry`, no hypotheses from the literature.** The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. 20 theorems are accepted by [comparator](https://github.com/leanprover/comparator) against the self-contained file
[`BoundedPolynomialsChallenge.lean`](BoundedPolynomialsChallenge.lean) (see [`comparator/README.md`](comparator/README.md)). The library `BoundedPolynomials` (4974 lines, 19 files) builds without warnings with the Mathlib standard linter set; see [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).

The folders `BeurlingLandau/` (11080 lines), `FeketeManifolds/` (15506 lines) and `FockHypersurfaces/` (3218 lines) are copied from the formalizations of references [13] (MR2956935) and [9] (MR3459956) of the paper; see [`VENDORED.md`](VENDORED.md).

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893` (Riemannian volume and Laplacian, projective space and its line bundles, functional calculus for operators, spherical harmonics), and the library `AnalysisToolkit` `v0.3.0` ([`joaquimortega/AnalysisToolkit`](https://github.com/joaquimortega/AnalysisToolkit), which fixes the versions of the other two).

```sh
lake exe cache get
lake build BoundedPolynomials
```

## Repository

| Path | Content |
|---|---|
| `BoundedPolynomials/` | the formalization: `Defs.lean`; `Matrix/` (Jaffard's theorem), `Core/` (construction of the functions), `Riemannian/` (Theorem 2.4), `Sphere.lean`, `Complex/` (Theorem 2.1), `Projective/` (Corollary 2.2) |
| `BeurlingLandau/`, `FeketeManifolds/`, `FockHypersurfaces/` | vendored files |
| `BoundedPolynomialsChallenge.lean`, `BoundedPolynomialsSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | one detailed proof document per module, guides, quality pass |
| `reviews/` | independent reviews of the statements and proofs before the implementation |
| `NOTEBOOK.md` | errors, gaps, choices and simplifications |
| `fixed/` | the corrected paper (the TeX and the version with changes in red are kept locally) |

Made with Claude Code: design by Claude Opus 5.6, independent reviews by agents, implementation by Claude Sonnet 5.6. License: Apache-2.0.
