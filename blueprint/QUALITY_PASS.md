# Quality pass (Tau Ceti filters)

Pass of 24 December 2026 on the finished modules (tags `quality-base` and `proved`), with the guide `GUIDE_quality.md`: three agents on disjoint groups of modules (matrices, core and complex manifolds; Riemannian manifolds and sphere; projective space), and the checks below on the merged tree.

Mechanical checks on the final tree:

* No `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint` or `maxHeartbeats` in `BoundedPolynomials/`.
* The 20 theorems of `comparator/challenge.json` and the three statements on the sphere depend only on `propext`, `Classical.choice` and `Quot.sound`.
* The library builds without warnings with the Mathlib standard linter set.
* `#lint in BoundedPolynomials` (14 linters): 0 errors in 213 declarations, plus 190 automatically generated ones.
* `scripts/long_proofs.py 60` lists eight declarations, of 65 to 89 lines; two have more than 80: `exists_finrank_level_ratio` (83) and `exists_bounded_orthonormal_of_isFeketeSet` (89).
* `scripts/check_binders.py BoundedPolynomials`: no binder to review. `NatBinders` on the main theorems: all the variables in `ℕ` are dimensions, degrees, indices, exponents or numbers of points.
* `scripts/check_statements.py`: after the reviews, the changes of the public statements are: `isRiesz_iff_gramMatrix` and `isInterpolating_iff_gramMatrix` use the new definition `HasTwoSidedBound`, with the same content; `existsUnique_invSqrt` has one hypothesis less; `eq_of_unitary_invariant` is stated with the action of the unitary group.
* `lake comparator` accepts the 20 theorems in one run (`comparator/last_run.log`).

What changed:

- **Q1, library duplicates.** Replaced by library lemmas: the extension of operators of `ℓ²` from the basis vectors, the bound of the central binomial coefficients, geometric sums, finite dimension of `E_L`, the complex span of a space of real functions, the actions of the unitary group on the sphere and on `ℂℙⁿ` with their continuity and transitivity, the uniqueness of invariant measures on a homogeneous space, the equivariance of the projector embedding. `exact?` was used on eight statements: it found nothing for seven and timed out for one; the other lemmas were only searched by name.
- **Q2, project duplicates.** One version each of: sums bounded by the decay (`DecaySummable.sum_le_of_le_div`), entries of the adjoint, sums of normalized kernels (in `Riemannian/Kernels`), the integral of a product of two combinations of functions, the beginning of the proofs of `Riemannian/Main`. Kept: a lemma for the lower Riesz bound in `Complex/Abstract`, the complex version of `sum_sq_le_of_interpolant`; and a copy of a private lemma of the vendored files (`levi_congr`).
- **Q3, hypotheses and imports.** One hypothesis dropped from `existsUnique_invSqrt` and one from `eq_of_unitary_invariant`; unused imports removed.
- **Q4, proofs.** Six long proofs were divided. Those still longer than 60 lines are listed above.
- **Q5, names and docstrings.** The module docstrings say what is proved, how, and where it is in the paper.
- **Q6, blueprint.** Section "Implementation notes" in the documents M01–M05.

Kept although Tau Ceti has something similar: `hopf` and its topological properties (`Topology/ComplexProjectiveSpace/Projectivization`) and the normalized measure of the sphere (`Probability/Distributions/Uniform/Sphere/Basic`). `sphereMeasure` appears in the statement of Corollary 2.2, which should be readable with Mathlib only.
`exists_integral_decay_mul_decay_le`, the estimate of the integral in the paper, is not used in the proofs.
