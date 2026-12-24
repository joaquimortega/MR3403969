# M02 `Core/Unitary`, `Core/Basic`
**`fourierMatrix`** (paper, p. 890). `(UU^H)_{jk} = n^{-1}∑_l ζ^{l(j-k)} = δ_jk`, geometric sum of `ω = ζ^{j-k}`, `ω^n = 1`, `ω ≠ 1` if `j ≠ k` (`Complex.isPrimitiveRoot_exp`, `IsPrimitiveRoot.pow_inj`; `geom_sum_mul` or `geom_sum_eq_zero_iff_pow_eq_one` in `TauCeti/Algebra/Ring/GeomSum.lean`; `ω` is not always a primitive root). `|ζ| = 1`. For `n = 0` the matrices are empty.
**`hartleyMatrix`.** With `θ = 2π/n`: `∑_l (cos jlθ + sin jlθ)(cos klθ + sin klθ) = ∑_l (cos((j-k)lθ) + sin((j+k)lθ)) = nδ_jk + 0`: the sums are the real and the imaginary part of `∑_l ζ^{(j-k)l}` and `∑_l ζ^{(j+k)l}`; the last one is `0` or `n`, always real. `|cos + sin| ≤ 2`.
SIMPLIFICATION/NOTEBOOK: with this matrix in the place of `(ζ^{ij})` the functions of Theorem 2.4 are real valued, that is, the orthonormal functions are in the real space `E_L`; the complex statement of the paper follows.

**`integral_norm_sum_sq`.** `|∑ a_jb_j(x)|² = ∑_{i,j} a_i conj(a_j) b_i(x) conj(b_j(x))`; integrate (finite sums of integrable functions). `= a ⬝ᵥ G (star a)`. The functions `b_j` themselves may be non measurable.
**`isRiesz_iff_gramMatrix`.** `G` is hermitian and, by the previous lemma, positive semidefinite; put `v = star a`, `⟪v, Gv⟫ = ∫|∑a_jb_j|²`. (⇒) `C^{-1}‖v‖² ≤ ⟪v,Gv⟫ ≤ ‖v‖‖Gv‖`; and for a positive matrix `‖Gv‖² ≤ C⟪v,Gv⟫ ≤ C²‖v‖²` if `⟪v,Gv⟫ ≤ C‖v‖²` (diagonalize, or `G^{1/2}`). (⇐) `⟪v,Gv⟫ ≤ ‖v‖‖Gv‖ ≤ C‖v‖²`; and all the
eigenvalues `g ≥ 0` satisfy `g ≥ C^{-1}` (apply the lower bound to an eigenvector), so `⟪v,Gv⟫ ≥ C^{-1}‖v‖²`. Tools: `Matrix.IsHermitian.eigenvectorBasis`, `Matrix.IsHermitian.spectral_theorem`.

**`exists_bounded_orthonormal`** (pp. 890–891). On `Fin n` take the pseudometric `d(i,j) = ρ d(z_i,z_j)`. `DecaySummable (Fin n) N B`: apply the hypothesis on sums with `x = z_i` (a partial sum is at most the total one). The quadratic form of `G = Δ`: `re(star v ⬝ᵥ Gv) ≥ c∑|v_j|²` by `integral_norm_sum_sq` with `a = star v`. By
`exists_matrix_invSqrt` there is `T = Δ^{-1/2}`, hermitian, `TΔT = 1`, `|T_ij| ≤ K_1(1 + d(i,j))^{-α}`. Put `V = UT` and `s_i = ∑_j V_ij b_j`.
* Orthonormal: `∫s_i conj(s_k) = (VΔV^H)_{ik} = (U TΔT U^H)_{ik} = δ_ik`.
* Bounded: `|s_i(x)| ≤ ∑_l |b_l(x)| ∑_j |U_ij||T_jl| ≤ (u/√n)(K_1B) ∑_l |b_l(x)| ≤ (u/√n)(K_1B)A√n B = uK_1AB²`; column sums of `T` as in M01 (`α ≥ N`, symmetry of `d`). `A`, `u`, `K_1` are nonnegative as soon as `n ≥ 1`; for `n = 0` any `K` works. This is the estimate `‖s_i‖_∞ ≤ n^{-1/2}‖F_L‖‖Δ^{-1/2}‖` of the paper.

## Implementation notes
Differences between the final proof and the text above.
* `integral_norm_sum_sq` is the diagonal case of `integral_sum_mul_conj_sum` (inner product of two combinations), which also gives the orthonormality (`isOrthonormal_sum_mul`).
* The uniform bound is `norm_sum_mul_apply_le`; the column sums of `T` are `DecaySummable.sum_le_of_le_div` for the pseudometric on `Fin n`.
