# Referee rv1: M01 (Jaffard) and M02 (Core)
Read: PDF pp. 886 and 888–891; `blueprint/M01_Jaffard.md`, `M02_Core.md`; `Defs`, `Matrix/Decay`, `Matrix/Jaffard`, `Core/Unitary`, `Core/Basic`. Lean checks are in `scratch/rv1_x.lean` (compiles); package versions as in `.lake/packages`.

## Verdicts
* **M01: accept after changes.** One statement is false (F1). The written proofs do not cover negative constants (F2). All other statements are true as written and all exponents and constants were rechecked.
* **M02: accept.** All statements are true and faithful; the proofs are complete up to one wrong citation (F4). No blocker, no major.

## Findings
**F1. `HasDecay.exists_clm` (Decay.lean:47): BLOCKER, false for `X = ∅`, `B < 0`.** `DecaySummable ∅ N B` is vacuous for every `B`. With `X = Empty`, `B = -1`, `C = 1` the conclusion is `0 ≤ ‖A‖ ≤ -1`. `clm_false : False` in the scratch file derives `False` from the scaffold statement.
The hypothesis `hC : 0 ≤ C` was added for the empty `X`, but `B` has the same problem.
Fix: add `(hB : 0 ≤ B)`. (For `X ≠ ∅` both `0 ≤ B` and `0 ≤ C` follow from the other hypotheses, so `[Nonempty X]` in the place of `hC` also works.) Correct the first paragraph of M01: "`B ≥ 0`" holds only if `X ≠ ∅`.
`exists_lp` is true without a sign hypothesis, because `f = 0` when `X = ∅`.

**F2. `exists_hasDecay_sq`, `exists_hasDecay_pow`, `exists_hasDecay_invSqrt`, `exists_hasDecay_inverse`: MAJOR (written proof; the statements are true).** The constants are chosen before `X`, so the choice must also make sense for negative `B, C, κ`, where the claim about `X` is vacuous or trivial. As written:
* `sq`: `K = 2^{α+1}(B^{1/2}+B) + 1` is not positive for, e.g., `B = -10`, but `0 < K` is part of the statement.
* `pow`: `D = 2^{α+1}B+1` may be `≤ 0`; the induction uses `D ≥ 1`.
* `invSqrt`: `b = BC+1` may be `≤ 0`, and `r = 1-1/(bκ)` is not `< 1` if `bκ ≤ 0`; `exists_hasDecay_pow` needs `r < 1` before `X` is given.

Fix: one sentence at the start of M01: "All hypotheses are monotone in `B, C, κ`; replace them by `max B 1`, `max C 1`, `max κ 1`." (`DecaySummable` and `‖T*T‖ ≤ κ` are clearly monotone, `HasDecay` because `(1+d)^α > 0`.) Then every formula of the text is correct.
In `inverse` use `max κ 1` before squaring, since `κ²` is not monotone for negative `κ`.

**F3. `HasDecay.exists_lp`, proof: minor.** (a) Hölder is for `1 < p < ∞`; `p = 1` is a separate (trivial) case, not mentioned. (b) `inner_le_nnorm_mul_nnorm` does not exist, and `ENNReal.inner_le_Lp_mul_Lq` is for finite sums; for series use `NNReal.inner_le_Lp_mul_Lq_tsum` or `TauCeti…inner_le_Lp_mul_Lq_tsum` (`TauCeti/Analysis/MeanInequalities.lean:475`, in `ℝ≥0∞`, no summability needed).
(c) `eLpNorm_lintegral_mul_le_of_le` requires `[SFinite μ]` and joint a.e. measurability: counting measure on `X` is s-finite only if `X` is countable. This is true here (`X` is the support of the summable positive function `t ↦ (1+d(s,t))^{-N}`; `Summable.countable_support_ennreal`) but must be said. The route by hand is simpler.

**F4. `fourierMatrix_mul_conjTranspose`, `hartleyMatrix_mul_transpose`, proof: minor.** `IsPrimitiveRoot.geom_sum_eq_zero` does not apply: `ω = ζ^{j-k}` is in general not a primitive `n`-th root (`n = 4`, `j-k = 2`).
Fix: `ω ≠ 1` by `IsPrimitiveRoot.pow_inj`, `ω^n = 1`, and `geom_sum_mul`, or directly `geom_sum_eq_zero_iff_pow_eq_one` (`TauCeti/Algebra/Ring/GeomSum.lean:176`). For Hartley, `ω = ζ^{j+k}` may be `1` (`j+k = 0` or `n`): then the sum is `n`, with imaginary part `0`, as the text says.

**F5. `existsUnique_invSqrt`: minor, simplification with a checked proof.** `IsCoercive`/Lax–Milgram in Mathlib is only for real spaces, so the cited tool does not apply to `𝕜 = ℂ`. No invertibility is needed: `(T+T₀)(T-T₀) = 0` and `⟪(T+T₀)y,y⟫ ≥ c‖y‖²` give `(T-T₀)x = 0` directly.
Shorter still: Tau Ceti has the continuous functional calculus for operators over `RCLike` (`TauCeti/Analysis/InnerProductSpace/ContinuousFunctionalCalculus.lean`). With `attribute [local instance] ContinuousLinearMap.realAlgebra ContinuousLinearMap.realIsScalarTower` (import `TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RealAlgebra`), `T = CFC.sqrt A'` and `CFC.sqrt_unique` prove the statement in 20 lines: theorem `pc` of the scratch file, no `sorry`.
The series `T₀` is still needed for the decay (`T₀ ≥ 0`, `T₀² = A'`, then uniqueness).

**F6. `sum_centralBinom_mul`: minor.** The Tau Ceti lemma is `TauCeti.Ring.multichoose_inv_two`, stated for `2⁻¹`, not `1/2`; the other two are `TauCeti.Ring.add_multichoose_eq` and `Ring.multichoose_one`. Complete proof: theorem `cb` of the scratch file.

**F7. Other names in M01/M02: minor.** `tsum_geometric` and `NormedRing.inverse` do not exist: use `geom_series_mul_neg` (or `NormedRing.inverse_one_sub`). `norm_eq_iSup_rayleighQuotient` and `opNorm_le_of_re_inner_le` are in the namespace `ContinuousLinearMap`. For `R^n ≥ 0`: `IsPositive.pow` (`TauCeti/Analysis/InnerProductSpace/Positive/Basic.lean:349`).
For "`A ≥ c`, hence invertible" in `exists_matrix_invSqrt`: `ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map`. Found as cited: `lp.hasSum_single` (needs `p ≠ ⊤`), `lp.sum_rpow_le_norm_rpow`, `lp.inner_eq_tsum`, `LinearMap.mkContinuous`, `tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm`, `Complex.isPrimitiveRoot_exp`, `Matrix.IsHermitian.eigenvectorBasis`, `Matrix.IsHermitian.spectral_theorem`.

**F8. Theorem 2.12 as printed: minor (faithfulness).** The paper starts from a matrix with (2.7) and concludes decay **and** boundedness in `ℓᵖ`, `1 ≤ p ≤ ∞`. The scaffold has all the parts (`exists_clm`, `exists_hasDecay_inverse`, `exists_hasDecay_invSqrt`, `exists_lp`) but no declaration with the printed statement.
Proposal: a corollary at the end of `Jaffard.lean`: for `A` as in `exists_hasDecay_inverse` there is `K` with `HasDecay (entry A') α K` and, for all `p` and `f ∈ ℓᵖ`, a `g ∈ ℓᵖ` with `g(s) = ∑ A'(s,t) f(t)` and `‖g‖ ≤ K‖f‖`; the same for `T`.

**F9. `IsRiesz` with `C = 0`: minor.** `0⁻¹ = 0`, so `IsRiesz μ 0 0` holds for `b = 0` (checked). Harmless: every use I found by a text search in `Riemannian/` has `0 < C`, and so has `isRiesz_iff_gramMatrix`. Say "`C > 0`" in the docstring. For `C > 0` the definition is sound for non-integrable functions: the lower bound forces integrability.

**F10. `hartleyMatrix_mul_transpose`: cosmetic.** The statement uses `ᴴ`; rename to `hartleyMatrix_mul_conjTranspose`.

## What was checked and is correct
* `hasSum_entry_mul`, `ext_entry`, `sum_norm_entry_sq_le`: true for every `X`; `A(s,t) = (A e_t)(s)` agrees with matrix multiplication.
* `hasDecay_mul`: constant `2^{α+1}BCC'` correct; vacuous for `X = ∅`, and `B ≥ 1`, `C, C' ≥ 0` otherwise.
* `exists_hasDecay_sq`: both terms are `ν(C/ν)^γ` for `τ = (C/ν)^{1/(α-N/2)}`, `γ = N/(2α-N) ∈ (0,1)`; total `2^{α+1}(√B+B)C^{1+γ}ν^{1-γ}`. If `τ < 1` the first set is empty, no problem.
* `exists_hasDecay_pow`: recursion for `m_k + λ` correct (`1-q₀ = (1-γ)/2`); `k` depends only on the constants, so uniform in `X`; `n < M` (`j = 0`), `n = 0`, `r ≤ 0` and points at distance `0` are covered.
* `exists_hasDecay_invSqrt`: `T*T*A = 1` is enough (`A`, `T` self-adjoint, so also `A*T*T = 1`). `exists_hasDecay_inverse`: `A' = (A*A)^{-1}A*` and `‖(A*A)^{-1}‖ ≤ κ²` correct.
* `exists_matrix_invSqrt`: there is no global metric on `Fin n`, and the bound instance is the one used in `DecaySummable` and `HasDecay`. `IsHermitian` is needed for `𝕜 = ℝ`. `n = 0` is trivial. `κ = 1/c`.
* `fourierMatrix`: indices from `0` instead of `1..n`; since `ζ^n = 1` this only permutes rows and columns. `n = 0`, `n = 1` correct.
* `integral_norm_sum_sq`: conjugates correct (`∑ a_i G_ij conj a_j`). `isRiesz_iff_gramMatrix`: true with the same `C` on both sides; `v = star a` runs over all vectors; `ι = ∅` trivial.
* `exists_bounded_orthonormal`: `∫ s_i conj s_k = (VGVᴴ)_{ik}`, `K = u K₁ A B²` correct and independent of `X, μ, ρ, n, z, b, U`; `n = 0` trivial; no measurability of the single `b_j` is used; the hypothesis `α > N` is stated.
* Numerics (random `n ≤ 30`): unitarity of both matrices, the bounds of `hasDecay_mul` and `exists_hasDecay_sq` (largest ratios 0.29 and 0.14), orthonormality for a complex Gram matrix, the conjugates in `integral_norm_sum_sq`.
* No duplicates of these results in the AnalysisToolkit (searched for "Schur", "Jaffard").

## For NOTEBOOK.md
1. p. 889, Theorem 2.12: the constants must depend also on `‖A⁻¹‖` (and on `α`, `N`): `A = (δ)`, `X` a point. Already noted; confirmed. The hypothesis with `exp(-εd)` follows from the second one.
2. p. 889–890: Theorem 2.12 needs `α > N`, but (2.6) is used with the same `N` for decay and summability. Use (2.6) with a larger exponent. Noted in STATE; confirmed.
3. p. 886: `G_L = (L^{-m/2} b_L(z_i,z_j))` is only a comparison, not an equality; the correct factor is `1/‖B_L(·,z_j)‖`. Noted in STATE; confirmed.
4. p. 890: `E_L` is spanned by real eigenfunctions, but `s_i` has complex coefficients `ζ^{ij}`: the `s_i` are in the complexification. The Hartley matrix gives real `s_i`, a true improvement.
5. Simplification: Theorem 2.12 with polynomial weights only (Brandenburg), without Jaffard's exponential hypothesis.
