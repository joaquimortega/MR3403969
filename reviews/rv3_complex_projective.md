# Referee rv3: M04 (Complex) and M05 (Projective) — FIRST VERSION, being completed
Provisional verdict: M04 accept with minor changes; M05 accept, statements true as far as checked, proofs to be amended.
No blocker so far.

Checked in Lean (scratch files, no change to the project):
* `theorem2_1` follows from `exists_bounded_orthonormal_sections`: complete proof in `scratch/rv3_a.lean` (`t21`).
* `corollary2_2` for `n ≥ 1` follows from the stated lemmas: `scratch/rv3_b.lean` (`cor_pos`), one `sorry` (measurability, see below).
* `eq_of_unitary_invariant`: complete proof in `scratch/rv3_c.lean` (`eq_inv`), with the invariance of `sphereMeasure` (`smul_sphere`), continuity, surjectivity and quotient map property of `hopf`.
* `Space.lean`: all instances, `mdifferentiableOn_iff`; `contMDiffOn_of_mk` nearly complete: `scratch/rv3_d.lean`.

Findings so far
1. M05 `corollary2_2` (minor, gap): `integral_map` needs measurability of `val s_i conj(val s_j)`. Fix: `hopf` is a quotient map, the composition is a continuous function.
2. M04 (minor): the name is `TauCeti.MetricSpace.ofRiemannianMetric`, not in Mathlib; needs `open TauCeti`.
3. M05: several Tau Ceti modules named or useful have no compiled `.olean` in the read-only store (`Projector`, `MeasureTheory.Group.Action`).
