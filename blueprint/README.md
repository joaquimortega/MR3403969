# Blueprint: uniformly bounded orthonormal polynomials on the sphere (MR3403969)

J. Marzo, J. Ortega-Cerdà, *Uniformly bounded orthonormal polynomials on the sphere*, Bull. London Math. Soc. 47 (2015), 883–891. The PDF in `literature/` is authoritative.

| Document | Lean files (`BoundedPolynomials/`) | Paper | Depends on |
|---|---|---|---|
| `M01_Jaffard.md` | `Matrix/Decay`, `Matrix/SquareRoot`, `Matrix/Jaffard` | Theorem 2.12 | `Defs` |
| `M02_Core.md` | `Core/Unitary`, `Core/Basic` | construction of `Ψ_i`, `s_i`, Gram matrices | M01 |
| `M03_Riemannian.md` | `Riemannian/{Kernels,Riesz,Equivalence,Bounded,Main}`, `Sphere` | (2.2)–(2.6), Thms 2.4 and 2.8, Remark 2.9, Lemma 2.11, Prop. 2.13, the sphere | M02, `BeurlingLandau` |
| `M04_Complex.md` | `Complex/{Abstract,Main}` | Theorem 2.1 | M02, `FeketeManifolds` |
| `M05_Projective.md` | `Projective/{Space,Hyperplane,Embedding,Volume,Main}` | Corollary 2.2 | M04, Tau Ceti |

Logical order of the paper: Fekete points of degree a little smaller than `L` are interpolating (Theorem 2.8, quoted from [OCP12], [LOC13]; proved in the vendored folders) → the normalized kernels at these points are a
Riesz sequence (Lemma 2.11) → their Gram matrix `Δ` has polynomial off-diagonal decay (2.6) → so has `Δ^{-1/2}` (Jaffard) → `s_i = n^{-1/2} ∑_j ζ^{ij} ∑_l Δ^{-1/2}_{jl} b_l` is orthonormal and bounded.

## Notation
* `𝕜` is `ℝ` or `ℂ` (`RCLike`). `IsOrthonormal μ s`: `∫ s_i conj(s_j) dμ = δ_ij`. `gramMatrix μ b i j = ∫ b_i conj(b_j) dμ`. `IsRiesz μ b C`: (2.2) with constant `C`.
* `BL.SpectralSystem M μ` (vendored, `BeurlingLandau/System.lean`): orthonormal functions `φ_i` with frequencies `λ_i`; `S.E L = E_L`, `S.K L` its reproducing kernel, `S.kernel β L z w = ∑_{λ_i ≤ L} β(λ_i/L) φ_i(z) φ_i(w)`;
  `S.IsLocalized m` collects volume of balls, local Weyl law, `K_L(z,z) ≥ c`, and the decay (2.3) of the kernels of smooth cut-offs. All this is *proved* for compact Riemannian manifolds in `BeurlingLandau/Manifold`.
* `BL.TriangularFamily`, `BL.IsInterpolating`, `BL.IsFekete`, `BL.IsAdmissible`, `BL.eigenspaces I M L`, `BL.IsVolume I μ`: definitions of the paper, with `L ≥ 1` real.
* `FM.HermitianLineBundle n X`, `FM.SectionSystem X`, `FM.IsVolume n V`, `FM.kernel V H` (Bergman kernel): vendored in `FeketeManifolds/`. Sections are read in unit frames as functions `X → ℂ` that **need not be measurable**; only the
  products `s conj(t)` are continuous. Never use measurability or `L²` membership of a single section.

The folders `BeurlingLandau/`, `FeketeManifolds/`, `FockHypersurfaces/` are vendored (see `VENDORED.md`) and read-only.
