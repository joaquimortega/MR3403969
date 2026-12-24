# M01 `Matrix/Decay`, `Matrix/Jaffard`: Theorem 2.12
`X` is a pseudometric space (possibly infinite), `d = dist`, `ℓ² = ℓ²(X, 𝕜)`, `e_t = lp.single 2 t 1`, `A(s,t) = entry A s t = (A e_t)(s)`. Write `w(s,t) = 1 + d(s,t) ≥ 1`; `w(s,t) ≤ w(s,u) + w(u,t)`. `DecaySummable X N B`: all finite sums `∑_{t∈F} w(s,t)^{-N} ≤ B`; so
`B ≥ 1` if `X ≠ ∅` (for `X = ∅` the condition is empty). Powers are `Real.rpow` with positive base. **Signs of the constants.** The constants of the conclusions are chosen before `X`. All hypotheses are monotone in `B, C, κ`: first replace them by `max B 1`, `max C 1`, `max κ 1` (`κ` before squaring). Below `B, C, κ ≥ 1`.

The paper quotes the theorem from [Jaf90, Prop. 3]. The proof here is a simplification that uses only polynomial weights ("Brandenburg's trick"): the hypothesis with `exp(-ε d)` follows from the other one and is not used.
NOTEBOOK: the constants depend also on the norm of the inverse in `ℓ²` (the `1 × 1` matrix `δ → 0` shows it), and on `α`, `N`.

## Decay.lean
**`hasSum_entry_mul`.** `B e_t = ∑_u B(u,t) e_u` in `ℓ²` (`lp.hasSum_single`), apply `A` and the evaluation at `s`, which is continuous.
**`ext_entry`.** The `e_t` span a dense subspace (or `f = ∑ f(t) e_t` and continuity).
**`sum_norm_entry_sq_le`.** Columns: `∑_{t∈F} |A(t,s)|² ≤ ‖A e_s‖² ≤ ‖A‖²` (`lp.sum_rpow_le_norm_rpow`). Rows: `A(s,t) = ⟪e_s, A e_t⟫ = conj (A* e_s)(t)`, and `‖A*‖ = ‖A‖`.
**Schur sums of a matrix with decay.** If `HasDecay k α C`, `N ≤ α`, then `C ≥ 0` when `X ≠ ∅`, `w^{-α} ≤ w^{-N}`, so all row and column sums of `|k|` are `≤ BC` (`d` is symmetric).
**`HasDecay.isLpBounded`** (Schur test). `p = 1`: exchange the sums. `1 < p < ∞`, conjugate exponent `q`: `(∑_t |k(s,t)||f(t)|)^p ≤ (BC)^{p-1} ∑_t |k(s,t)||f(t)|^p` by Hölder (or Jensen: `NNReal.inner_le_Lp_mul_Lq_tsum`, or in `ℝ≥0∞` `inner_le_Lp_mul_Lq_tsum` of `TauCeti/Analysis/MeanInequalities.lean:475`); sum in `s`, exchange. `p = ∞`: trivial. Tau Ceti has a Schur test for
measures (`TauCeti/MeasureTheory/Integral/SchurTest.lean`: `eLpNorm_lintegral_mul_le_of_le`); it needs `SFinite`, that is `X` countable (true, `Summable.countable_support_ennreal`). The route by hand in `ℝ≥0∞` is simpler. If `X = ∅`, `f = 0`.
**`HasDecay.exists_clm`.** `p = 2` in `isLpBounded`; linearity by uniqueness of the sums; `LinearMap.mkContinuous`. `entry A s t = k(s,t)`: the sum has one term. (`B, C ≥ 0` are hypotheses because of the empty `X`.)
**`hasDecay_mul`.** From `w(s,t) ≤ 2 max(w(s,u), w(u,t))`: `w(s,t)^α ≤ 2^α (w(s,u)^α + w(u,t)^α)`. Hence
`w(s,t)^α |(AA')(s,t)| ≤ 2^α ∑_u (w(s,u)^α|A(s,u)| |A'(u,t)| + |A(s,u)| w(u,t)^α|A'(u,t)|) ≤ 2^α (C ∑_u|A'(u,t)| + C' ∑_u|A(s,u)|) ≤ 2^{α+1} B C C'`.
**`exists_hasDecay_sq`.** The same with `A' = A` gives `w^α|A²(s,t)| ≤ 2^α C (∑_u|A(u,t)| + ∑_u|A(s,u)|)`. For any `τ > 0` split a row (or column) sum:
* `#{u : w(s,u) ≤ τ} ≤ B τ^N` (each such `u` contributes at least `τ^{-N}`); by Cauchy–Schwarz and `sum_norm_entry_sq_le`, `∑_{w ≤ τ} |A(s,u)| ≤ (B τ^N)^{1/2} ν`;
* `∑_{w > τ} |A(s,u)| ≤ C ∑_{w>τ} w^{-α} ≤ C τ^{-(α-N)} B`.
Take `τ = (C/ν)^{1/(α - N/2)}` and `γ = N/(2α - N) ∈ (0,1)`: both terms are `≤ (B^{1/2} + B) ν (C/ν)^γ`. So `K = 2^{α+1}(B^{1/2} + B)` (plus `1`, to have `K > 0`).
**`exists_hasDecay_pow`.** We may assume `0 < r < 1` (replace `r` by `max r (1/2)`) and `C ≥ 1`. Let `y_0 = C`, `y_{k+1} = K y_k^{1+γ} (r^{2^k})^{1-γ}`; by the previous lemma with `ν = r^{2^k} ≥ ‖A^{2^k}‖`, `A^{2^k}` has decay `y_k`.
*Claim: `y_k → 0`.* With `ℓ_k = log y_k`, `λ = -log r > 0`, `q_0 = (1+γ)/2 < 1`, `m_k = ℓ_k/2^k`: `m_{k+1} + λ = log K / 2^{k+1} + q_0 (m_k + λ)`, because `1 - q_0 = (1-γ)/2`. So `m_k + λ → 0` (elementary: a recursion `u_{k+1} = q_0u_k + v_k` with `v_k → 0`), hence eventually
`m_k ≤ -λ/2`, `ℓ_k ≤ -2^kλ/2 → -∞`.
Let `D = 2^{α+1}B + 1` be the constant of `hasDecay_mul` and choose `k`, depending only on `N,α,B,C,r`, with `D y_k ≤ 1/2`; `M = 2^k`. By induction `A^{Mj}` has decay `D^{j-1}y_k^j ≤ 2^{-j}` for `j ≥ 1`. The powers `A^i`, `0 ≤ i < M`, have decay `≤ D^i max(C,1)^{i+1} ≤ K_1` (`A^0 = 1` has decay `1`:
entries `0` or `1`, and `d(s,s) = 0`; for `s ≠ t` the entry is `0`). For `n = Mj + i`: decay `≤ D K_1 2^{-j}`, and `2^{-j} ≤ 2 (2^{-1/M})^n`. So `q = 2^{-1/M}`. Enlarging a decay constant is harmless.

## Jaffard.lean
**`sum_centralBinom_mul`.** done (from the review).
**Constructing `T`** (used in the next two results). `A` positive, invertible, `A' = A⁻¹`, `‖A'‖ ≤ κ`, `κ > 0`, `‖A‖ ≤ b`, `b > 0`. Then `⟪Ax,x⟫ ≥ κ^{-1}‖x‖²`: for positive `A`, `|⟪Ax,y⟫|² ≤ ⟪Ax,x⟫⟪Ay,y⟫`; with `y = A'x` one has `⟪Ax, A'x⟫ = ‖x‖²` and `⟪A A'x, A'x⟫ = ⟪x,A'x⟫ ≤ κ‖x‖²`, so
`‖x‖⁴ ≤ κ‖x‖²⟪Ax,x⟫`. Put `R = 1 - A/b`: self-adjoint, `0 ≤ ⟪Rx,x⟫ ≤ (1 - 1/(bκ))‖x‖²`, so `‖R‖ ≤ r = 1 - 1/(bκ) < 1` (`ContinuousLinearMap.norm_eq_iSup_rayleighQuotient`, or `ContinuousLinearMap.opNorm_le_of_re_inner_le`; note `bκ ≥ 1` if the space is not trivial).
`c_n = centralBinom n/4^n ∈ [0,1]`, `T₀ = b^{-1/2} ∑ c_n R^n` converges absolutely; by the Cauchy product (`tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm`) and `sum_centralBinom_mul`, `T₀² = b^{-1} ∑ R^n = b^{-1}(1-R)^{-1} = A'` (`geom_series_mul_neg`). `T₀` is self-adjoint and positive: `R ≥ 0` commutes with
itself, `R^n ≥ 0` (`R^{2k} = R^kR^k`, `R^{2k+1} = R^kRR^k`), (`IsPositive.pow`, `TauCeti/Analysis/InnerProductSpace/Positive/Basic.lean:349`) and limits of positive operators are positive.
**`existsUnique_invSqrt`.** Done (from the review), with `CFC.sqrt`. Consequence used below: `T₀ ≥ 0`, `T₀² = A'` imply `T = T₀`.
**`exists_hasDecay_invSqrt`.** `A` with decay `C`: `‖A‖ ≤ BC` (`exists_clm` and `ext_entry`); `b = BC + 1`; `A' = T²`. `R = 1 - A/b` has decay `1 + C/b`. By `exists_hasDecay_pow`, `R^n` has decay `Kq^n`; entries are continuous in the operator norm, so `T₀` has decay `b^{-1/2}K/(1-q)`, and `T = T₀` by uniqueness.
**`exists_hasDecay_inverse`.** `A*A` is positive, invertible with inverse `A'A'*`, of norm `≤ κ²`; `A*(s,t) = conj A(t,s)` has decay `C`; `A*A` has decay `2^{α+1}BC²`. As above `(A*A)^{-1} = b^{-1}∑R^n` has decay; `A' = (A*A)^{-1}A*` and `hasDecay_mul`. (Or: `A'A'* = T²` with `T` from the previous result.)
**`theorem2_12`.** The three results together, with `isLpBounded`, and `T` from `existsUnique_invSqrt`; `K` is the maximum of the constants.
**`exists_matrix_invSqrt`.** `n = 0` trivial. The operator `A` of `exists_clm` with entries `G` (`C ≥ 0` as `n ≥ 1`). `ℓ²(Fin n)`: `⟪Af,f⟫ = ∑ conj…` finite sums (`lp.inner_eq_tsum`, `tsum_fintype`); `A` is positive and `≥ c`, hence invertible with `‖A^{-1}‖ ≤ 1/c` (`ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map`). `T(i,j)` = entries of the operator `T`;
`T²A = 1` and commutation give `TAT = 1`, and `hasSum_entry_mul` turns products of operators into products of matrices.

## Implementation notes
Differences between the final proof and the text above.
* The Schur test is `Real.inner_le_weight_mul_Lp_of_nonneg` (weighted Hölder, finite sums), for `p = 1` and `1 < p < ∞` at once; no `ℝ≥0∞` (`rpow_tsum_mul_le`).
* `exists_hasDecay_pow`: the recursion is solved in closed form, `log y_k/2^k + λ = a/2^k + q₀^k(u₀ - a)` with `a = -log K/γ` (`tendsto_rec`). Steps: `exists_hasDecay_two_pow_le`, `pow_div_le_two_mul_pow`, `hasDecay_pow_of_pow`.
* Coercivity of a positive invertible `A` (`norm_sq_le_mul_re_inner`): from `CFC.sqrt A` and the C⋆-identity, not from Cauchy–Schwarz.
* `existsUnique_invSqrt` needs only `A' * A = 1` (`A * A' = 1` follows, `mul_eq_one_symm_of_isSelfAdjoint`).
* New public names: `entry_eq`, `entry_star` (now in `Decay`), `apply_single_apply`, `DecaySummable.sum_le_of_le_div`; in `SquareRoot`: `isSelfAdjoint_of_mul_eq_one`, `mul_eq_one_symm_of_isSelfAdjoint`, `isPositive_and_exists_inverse_of_coercive` (used in `exists_matrix_invSqrt`).
