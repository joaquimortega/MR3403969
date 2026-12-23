# Vendored code
Copied without changes (same author, Apache 2.0); only the files that this project needs. Reviewed and checked in their own projects.
- `BeurlingLandau/`: from the formalization of J. Ortega-Cerdà, B. Pridhnani, *Beurling–Landau's density on compact manifolds* (MR2956935, reference [13] of the paper), https://github.com/joaquimortega/MR2956935, commit `fdc4a0fb600a6c7f002090bdb58435ed1fd46577`. Namespace `BL`. The localized spectral system of a compact Riemannian manifold (Weyl's law, decay of the smoothed kernels), the Plancherel–Pólya inequality, and Theorem 10 (Fekete points and interpolation).
- `FeketeManifolds/`: from the formalization of N. Lev, J. Ortega-Cerdà, *Equidistribution estimates for Fekete points on complex manifolds* (MR3459956, reference [9]), https://github.com/joaquimortega/MR3459956, commit `1e79e7181506b9528822fcbb00c26daae9ab171b`. Namespace `FM`. Sections of the powers of a positive line bundle, the decay of the Bergman kernel, Fekete points and interpolation.
- `FockHypersurfaces/`: from the same repository and commit, which took it from MR2217685 (https://github.com/joaquimortega/MR2217685, commit `1f17597be45140ba002a6b6b1c46ef739830ff51`): Hörmander's theorem on `ℂⁿ`.

The root files `BeurlingLandau.lean`, `FeketeManifolds.lean`, `FockHypersurfaces.lean` only list the imports.
