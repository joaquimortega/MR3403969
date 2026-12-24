# Checking the main results with comparator

[comparator](https://github.com/leanprover/comparator) (`lake comparator`) checks for every theorem of `config.json` that it is stated in `BoundedPolynomialsSolution`
exactly as in `BoundedPolynomialsChallenge`, with the same definitions, that it uses no axioms beyond `propext`, `Quot.sound` and `Classical.choice`, and that the Lean kernel accepts it.

| File | Role |
|---|---|
| `../BoundedPolynomialsChallenge.lean` | **The self-contained file with the main results**: imports only `Mathlib`, contains the definitions and the 20 main statements with `sorry`. Generated. |
| `challenge.json` | The list of theorems. |
| `../BoundedPolynomialsSolution.lean` | Imports the project. |
| `config.json`, `last_run.log` | Configuration (generated) and log of the last run. |

`eigenspaces_sphere`, `isVolume_toSphere` and `isAdmissible_eigenspaces_sphere` are not in the list: their statements contain the round metric of Tau Ceti, whose definition is too long to copy.
The theorem on the sphere, `exists_bounded_polynomials`, is in the list; its statement uses only polynomials and the surface measure of Mathlib.

```sh
python3 scripts/make_challenge.py comparator/challenge.json   # writes the challenge, the solution and config.json
lake build BoundedPolynomialsChallenge BoundedPolynomialsSolution
scripts/check_constants.sh                                    # quick comparison of all the constants (optional)
COMPARATOR_BWRAP=$PWD/scripts/bwrap-pkgs lake comparator --config comparator/config.json
```

`lake comparator` needs `bubblewrap`. The wrapper `scripts/bwrap-pkgs` is only needed when `.lake/packages` has links to directories outside the project.
