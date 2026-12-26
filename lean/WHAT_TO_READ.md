# Proof Guide: Navier–Stokes Breakdown at Prescribed Points of a Closed Riemannian 3-Manifold, Given a Profile (Version 1)

Theorem numbers follow version 1 of the paper *One Flat-Space Blowup Profile Would Break Navier–Stokes at Any Nonempty Finite Set of Points on Every Closed Riemannian 3-Manifold* by Dave Goel (`doi:10.5281/zenodo.25648389`; all versions `doi:10.5281/zenodo.25648388`).

## Note on library comments

The comment above the compared theorem names all its hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## The definitions of the statement

All definitions that Theorem 1.2 uses stand in one file, `ClosedNS/Defs.lean`, and once more in `RegistryChallenge.lean`. The names with `Flat.` are about Euclidean three-space.

**The objects of the theorem**

- The manifold `M` is modeled on the whole of `E`, Euclidean three-space, with smooth changes of charts. It is compact and Hausdorff, and it has the Borel sigma-algebra. The metric is a Mathlib Riemannian metric on the tangent bundle, smooth of class `C^∞`. No orientation is used, and `M` need not be connected.
- `VF M` are the vector fields. One-forms are identified with vector fields by the metric. `IsSmooth u` says that `u` is a smooth section of the tangent bundle.
- `nabla u x v` is the covariant derivative `∇_v u` at `x`, for Mathlib's Levi-Civita connection. `frame x` is an orthonormal basis of the tangent space, chosen at each point; the sums over it do not depend on the choice. `ext v` is a field with the value `v` at the point, smooth near it.
- `divg` is the trace of the covariant derivative and `grad f` the vector dual to the differential of `f`.
- `rot u` is the exterior derivative of the one-form dual to `u`, written as a skew endomorphism without a factor 1/2: `⟪rot u X, Y⟫ = ⟪∇_X u, Y⟫ - ⟪∇_Y u, X⟫`, and `codiff` is `d*` on two-forms written in this way. `hodgeLap u = codiff (rot u) - grad (divg u)` is the nonnegative Hodge Laplacian `d* d + d d*`. No orientation enters.
- `riem` is the curvature `R(X, Y) Z`, and `ricci` its trace. With this sign the round sphere has positive Ricci curvature.
- `Viscosity.op` is the operator `A - C` of (1.1): `hodgeLap u` for `hodge`, and `hodgeLap u - 2 Ric u` for `deformation`. That the second is `2 Def* Def` on solenoidal fields, with the deformation tensor `Def`, is a remark of the paper and not proved here.
- `IsSolution ν 𝒱 T u₀ u p`: velocity and pressure are smooth on `[0, T) × M`, time zero included, equation (1.1) and the divergence condition hold for `0 ≤ t < T`, and `u` starts from `u₀`. At time zero the time derivative is one-sided.
- `IsHarmonic h`: smooth with `hodgeLap h = 0`.
- `geoBall p r` is the open ball for the Riemannian distance, the infimum of the lengths of curves. Points in different components have infinite distance.
- `IsSingularAt T u p`: the velocity is unbounded in `(T - r², T) × B(p, r)` for every `0 < r < √T`, as in the paper.
- `vol M` is the Riemannian volume, the least measure that is at least `√(det g) dy` in the preferred chart at each point. The library proves that it is equal to this in each of these charts (`vol_restrict_chart`), and computes it in the scaled charts of the proof.
- `lqNorm q` is the norm of `L^q` for `1 ≤ q < ∞`, and `gradSq u` the square integral of `|∇u|`, with `|∇u|² = Σ |∇_{eᵢ} u|²`.
- `sobolevNorm s` is the norm of `H^s` for `0 ≤ s < 1`: the `L²` norm for `s = 0`, and for `0 < s < 1` the real interpolation norm between `L²` and `H¹`, `‖u‖² = (2 sin(π s) / π) ∫₀^∞ r^(-1-2s) K(r, u)² dr`, where `K(r, u)²` is the infimum of `‖u - v‖² + r² (‖v‖² + ‖∇v‖²)` over smooth fields `v`. The constant is the one for which this is the `L²` norm of `(1 + ∇*∇)^(s/2) u` by the standard spectral theorem, which is not proved here.

The norms and gradient integrals of the theorem are integrals of nonnegative functions with values in `[0, ∞]`, so no value is filled in where an integral diverges. The integral in the orthogonality statement is an ordinary one, of a continuous function on a compact manifold.

**The profile and the energy space of three-space**

- `Flat.Profile`: Hypothesis 1.1, with the velocity `W`, the pressure `q`, the period `s₀`, the orthogonal map `O`, the same for every return, and the decay constant `C`. `Flat.Profile.U` is the field `U(t, x) = (1 - t)^(-1/2) W(-log(1 - t), x / √(1 - t))`.
- `Flat.IsTestField D φ`: smooth, compactly supported in `D`, divergence free.
- `Flat.Xs D`: the closure in `L²` of the gradients of these fields. An element is the gradient of a field, and its norm is the `L²` norm of the gradient.
- `Flat.IsVelocityMap vel`: `vel` recovers the velocity, an element of `L⁶`, from an element of `Flat.Xs` of the whole space, and it is zero on the orthogonal complement.
- `Flat.heat`, `Flat.source`, `Flat.pathSource`, `Flat.ev`: the Gaussian heat flow for `t > 0`, the quadratic source `-((v · ∇) w + (w · ∇) v) / 2` of fields given with their gradients, and the value `(1 - t)^(α - 1/4) V(t)` at time `0 ≤ t < 1` of a path in the weighted space.
- `Flat.IsMildOnSpace r χ F v`: the integral equation `v(t) = r(t) + e^{tΔ} χ + ∫₀ᵗ e^{(t-s)Δ} P F(s) ds`, tested against solenoidal test fields. The convergence of the time integral of the pairing is part of the statement.

**The three cited results** are the propositions `Flat.AlpogeBuckmaster_4_1_and_4_2`, `Flat.AlpogeBuckmaster_4_3` and `Flat.PineauVicol_9_1`. `README.md` gives the source of each. The last one is stated on cylinders that contain their final time, as printed. The library derives the same estimate for cylinders without it (`Flat.interiorEstimate_of_pineauVicol`).

## The order of the proof

1. **Geometry.** `Smooth` (the Levi-Civita connection, the curvature and the operators above send smooth fields to smooth fields, `∇_u u = rot u u + grad |u|²/2`), `Volume` (the volume in charts, the divergence theorem, `codiff` is the adjoint of `rot`), `Joint` (the same operators for fields that are smooth in space and time), `Chart` (at every point and for every small scale `ℓ` a chart in which the metric is `ℓ² G`, with `G` the identity at the center, `G - I` and the first derivatives of `G` of size `ℓ` and the second of size `ℓ²`), `ChartCalc` and `ChartInt` (the operators and the integrals in such a chart; `hat` multiplies the components by `ℓ^(3/2)` and the density of `G`, so that solenoidal fields stay solenoidal).
2. **The energy space of the manifold, for Lemma 2.1.** `Sobolev` (the inequalities of Sobolev and Gaffney), `Energy` and `Model` (the completions `H` and `V` of the smooth solenoidal fields in `L²` and in the form `d* d + 1`, the heat flow with its smoothing bounds, the quadratic source and the Ricci term, represented by elements of `V` through its inner product), `Elliptic` (smooth solutions of `(d* d + 1) u = f` on solenoidal fields).
3. **Local theory, for Proposition 6.1.** `Levels`, `LevelChart` and `LevelSource` (a scale of powers of `(d* d + 1)^(-1/2)`, its description in charts, and the source on this scale), `Pressure` (a smooth field that is orthogonal to all smooth solenoidal fields is a gradient), `Regular` (for smooth initial velocities, solutions of the integral equation are classical, classical solutions satisfy it, and their velocity is unique).
4. **Regular points, for Proposition 6.1.** `Interior`: two local energy estimates, for the two-form of the velocity and for its codifferential.
5. **The profile, for Lemma 4.1.** `Flat/ProfileCut` (the bounds of the second derivatives, the time derivative and the pressure gradient of the profile field, and a solenoidal cutoff whose time derivative is of order `R⁻³` near the edge), `Defect` (the error of the profile in the equation on the manifold).
6. **Comparison and gluing, for Lemma 3.1, Lemma 5.1 and Proposition 5.2.** `Pulse` and `DataPulse` (the localized response of the manifold against the Euclidean one, for sources and for initial velocities), `ChartSource` (the source linearized about a solenoidal test field in a chart, used for the cutoff of the profile), `AbstractGlue` (one contraction for all centers), `Scaled` (the solution in scaled variables).
7. **Section 7.** `Rates` (upper and lower bounds for the sum of the localized profiles and a small remainder), `Change` (the size of the change of the initial velocity, orthogonality to harmonic fields), `Assemble` (the theorem for viscosity one).
8. **The theorem.** `Paper/Statements` proves Theorem 1.2 for all viscosities. `Examples` applies it to the unit sphere of four-space with its round metric, a smooth solenoidal background that is not zero, and one prescribed point. This shows that the conditions on the manifold, the background and the points can be met with a background that is not at rest. That the singular flow exists still rests on the profile and the three cited results.

The folder `Flat` holds the parts of the proof that are about Euclidean three-space.

## The checks

- `./scripts/check.sh` compares the hashes of the statement files, scans all Lean files for open proofs, axioms and unsafe constructs (only `RegistryChallenge.lean` has one open proof, on purpose), builds the library, and confirms the axioms of every declaration in the claim map.
- `lake comparator --config comparator.json` checks with Lean's kernel that `RegistrySolution` proves the statement of `RegistryChallenge.lean`, with the same definitions and only the three standard axioms. With `--paranoid` it also runs the independent checkers nanoda, con-leche and con-ron.
- The axiom list of the theorem does not show its hypotheses. The three cited results and the profile stand in the statement itself, before the colon.
