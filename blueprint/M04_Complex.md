# M04 `Complex/Abstract`, `Complex/Main`: Theorem 2.1
API: `FeketeManifolds/Abstract/{Defs,Kernel,Fekete}.lean`. `Π_k = kernel V (S.H k)`, `|Π_k(x,x)| ≃ k^n`, `|Π_k(x,y)| ≤ Ck^n e^{-c√k d(x,y)}` for `k ≥ k₀` (Berndtsson, proved in the vendored folder). As the paper says, no cut-off is needed.
**`exists_sum_decay_le`** (Prop. 2.13 at the scale `1/√k`). We may take `δ ≤ 1`. If `X` has diameter `0` the sum has at most one term. The balls `B(y, δ'/√k)`, `y ∈ Λ`, `δ' = min(δ/2, diam X/2)`, are disjoint with volume `≥ cδ'^{2n}k^{-n}`; for `z` in such a ball `1 + √kd(x,z) ≤ 2(1 + √kd(x,y))`. So the sum is at most
`2^N(cδ'^{2n})^{-1}∫k^n(1+√kd(x,z))^{-N}dV(z)`. The integral, by dyadic shells `2^i ≤ 1 + √kd < 2^{i+1}`: `≤ ∑_i 2^{-iN}C2^{2n(i+1)}` (`ball_le`), convergent as `N > 2n`. (Alternatively count points in the shells directly, without integrals: `#{y ∈ Λ : 1+√kd(x,y) < 2^{i+1}} ≤ C'2^{2n(i+1)}` by disjoint balls. This avoids integrability questions.)
**`exists_finrank_level_ratio`.** Integrate `asymptotics` with `integral_norm_kernel_self`: `|dim H_k - k^n∫β| ≤ CV(X)k^{n-1/2}` for `k ≥ k₁`, `∫β > 0` (`X` nonempty, `V` positive on open sets). For `d ≤ δk`, `k-d ≥ (1-δ)k ≥ k₁`: the ratio is at least `((1-δ)^n b - C/√((1-δ)k)·…)/(b + C/√k)`, (see the corrections at the end), larger than `1-η` for `δ` small and `k` large. For `η ≥ 1` trivial.
**`exists_bounded_basis`.** `exists_isONB`; `IsONB` is `IsOrthonormal` (`ip`); each `|s_i|` is continuous (`IsSectionSpace.continuous_norm`) on a compact space, finitely many.
**`exists_bounded_orthonormal_sections`.** `η ≤ 1/2`. `δ,k₀` of the previous lemma, `d = ⌊δk⌋`; for `k` large `d ≥ d₀`, `d ≥ δk/2`. `F` a Fekete set of `S.H (k-d)` (`exists_isFeketeSet`), `r = #F = dim H_{k-d} ≥ (1-η)dim H_k` (`card_eq`). `isInterpolationFor_fekete`: interpolation at level `k` with constant `C(k/d)^{2n} ≤ C(2/δ)^{2n}`. Enumerate `F` by `z : Fin r → X`.
`b_j(x) = Π_k(x,z_j)/ν_j`, `ν_j² = |Π_k(z_j,z_j)| ≃ k^n ≃ r`.
* Gram matrix: `∫b_i conj(b_j) = ∫Π(x,z_i)Π(z_j,x)dV(x)/(ν_iν_j) = Π(z_j,z_i)/(ν_iν_j)` (`reproducing` with `s = Π(·,z_i)`), so `|·| ≤ C e^{-c√kd(z_i,z_j)} ≤ C_α(1+√kd)^{-α}`.
* Lower Riesz bound: given `a`, let `s ∈ S.H k`, `s(z_j) = a_jν_j`, `‖s‖² ≤ (C/k^n)∑|a_j|²ν_j² ≤ C'∑|a_j|²`. With `f = ∑a_jb_j`: `∫s conj(f) = ∑conj(a_j)ν_j^{-1}s(z_j) = ∑|a_j|²`, so by Cauchy–Schwarz `∑|a_j|² ≤ C'‖f‖²`. (Cauchy–Schwarz for the form `ip` on `S.H k`, without measurability: from `0 ≤ ∫|s - tf|²`, or expand in an orthonormal basis.)
* Sums: `Λ = F` is separated at level `k-d` (`exists_isSeparatedAt`), and `δ₀/√(k-d) ≥ δ₀/√k`. * Size: `|b_j(x)| ≤ Ck^{n/2}e^{-c√kd} ≤ C'√r(1+√kd)^{-N}`.
Apply `exists_bounded_orthonormal` with `𝕜 = ℂ`, `ρ = √k`, `N = 2n+1`, `α = 2n+2`, `U = fourierMatrix r`, `u = 1`. The finitely many remaining `k`: `exists_bounded_basis`, maximum of the constants.
**`theorem2_1`.** There is no distance in the statement: `MetricSpace.ofRiemannianMetric` as in M03. Then, as in `../MR3459956/FeketeManifolds/Main.lean`: `hV.isFiniteMeasure`, `hV.isOpenPosMeasure`, `hV.volumeBounds hn`, `L.isRegular hV`, `hL.exists_localModel hV`, `𝓜.isPositive hPk (hL.kernel_decay hV)`. `L.system.H k` is the image of `(L.pow k).sections` by `valₗ`, injective on sections
(`injOn_val`): lift the functions `s_i`, and compare dimensions (`finrank_system` there).
NOTEBOOK: the metric of `M` need not be Kähler, nor related to the curvature of `A`; `k = 0` is allowed.
## Corrections after the review (rv3)
* `k^n ≲ r` (used in the size of `b_j`): `r ≥ (1-η)dim H_k ≥ ½∫‖Π_k(x,x)‖dV ≥ ½ck^nV(X)` by `diag` and `integral_norm_kernel_self`; `V(X) > 0`.
* `exists_finrank_level_ratio`: with `b = ∫β`, `C' = CV(X)`: `dim H_{k-d} ≥ (k-d)^n(b - C'/√(k-d)) ≥ (1-δ)^nk^n(b - C'/√((1-δ)k))` if the bracket is `≥ 0`, and `dim H_k ≤ k^n(b + C'/√k)`. First `δ` with `(1-δ)^n > 1-η`, then `k₀`.
* Exponents: `N = ((2n+1 : ℕ) : ℝ)`, `Real.rpow_natCast`. `exists_isSeparatedAt` gives the separation at level `k-d`; level `k` as in the proof of `isInterpolationFor_fekete`.
* The distance is `TauCeti.MetricSpace.ofRiemannianMetric` (`TauCeti.Geometry.Manifold.Riemannian.Distance`).

## Implementation notes
Differences between the final proof and the text above.
* `exists_sum_decay_le`: points counted in dyadic shells, no integrals, `δ ≤ 1` not needed, balls of radius `δ/(2√k)` (`exists_card_le_of_isSeparatedAt`, `sum_one_div_pow_le_of_card_le`).
* `exists_finrank_level_ratio`: `δ = η/(2(n+1))` and Bernoulli; the integrated asymptotics is `exists_abs_finrank_sub_le`.
* Lower Riesz bound: the pointwise inequality `‖s‖‖f‖ ≤ ‖s‖²/(2C) + C‖f‖²/2` in the place of Cauchy–Schwarz (`inv_mul_sum_le_integral_of_interpolation`).
* `k^n ≲ r` is derived from `r ≥ dim H_k/2`.
* The large `k` are `exists_bounded_orthonormal_of_isFeketeSet`; the Gram decay and the size of `b_j` are `norm_gramMatrix_normalized_kernel_le`, `norm_normalized_kernel_le`.
