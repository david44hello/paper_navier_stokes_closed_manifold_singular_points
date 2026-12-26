<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The main theorem of the paper, Theorem 1.2, is proved given three cited results from the literature, listed below, and under the paper's own Hypothesis 1.1, the existence of a profile. The cited results are hypotheses of the Lean theorem, and no axiom is added to Lean's three standard ones.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked all proofs against Lean's standard axioms | passed |
| nanoda | an independent proof checker verified the exported kernel environment | passed |
| Comparator | the theorem that is proved is exactly the one we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_navier_stokes_closed_manifold_singular_points/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization: One Flat-Space Blowup Profile Would Break Navier–Stokes at Any Nonempty Finite Set of Points on Every Closed Riemannian 3-Manifold

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_navier_stokes_closed_manifold_singular_points).

## What is proved

**Theorem 1.2**, as one Lean theorem, `ClosedNS.theorem_1_2` in `ClosedNS/Paper/Statements.lean`. Assume the three cited results listed below. Let a profile as in Hypothesis 1.1 be given, a compact smooth Hausdorff three-manifold `M` without boundary with a smooth Riemannian metric and its Borel sets, a viscosity `ν > 0`, a number `N ≥ 1` and a smooth solenoidal vector field `b` on `M`. No orientation and no connectedness is assumed. Then there are `K > 0`, `T₀ > 0`, `0 < c ≤ C` and constants `C_p`, `C_s` such that the following holds for both viscous operators of equation (1.1), the nonnegative Hodge Laplacian `A = d* d + d d*` and `A - 2 Ric`, the operator of the viscosity by the deformation tensor (`Ric` is positive on round spheres), for all `0 < T < T₀` and all points `p₁, …, p_N` of `M` with pairwise Riemannian distance at least `K √(ν T)`. There is a smooth solenoidal initial velocity `u₀` with these properties:

1. The unforced Navier–Stokes equations on `M` have a solution on `[0, T)` with initial velocity `u₀`. Velocity and pressure are smooth on `[0, T) × M`, time zero included, and the velocity is unique among such solutions.
2. The points of `M` that are singular at time `T` are exactly `p₁, …, p_N`.
3. The support of `u₀ - b` lies in the geodesic balls of radius `K √(ν T) / 4` about these points.
4. With `ℓ = √(ν T)`, the norm of `u₀ - b` in `L^p` is at most `C_p ν ℓ^(3/p - 1)` for `1 ≤ p < 3`, and in `H^s` at most `C_s ν ℓ^(1/2 - s)` for `0 ≤ s < 1/2`.
5. `u₀ - b` is orthogonal in `L²` to every harmonic one-form.
6. For all `0 ≤ t < T` the `L²` norm of the covariant derivative of the velocity lies between `c ν^(3/4) (T - t)^(-1/4)` and `C ν^(3/4) (T - t)^(-1/4)`.

The file `RegistryChallenge.lean` has this statement together with every definition that it uses. Its proof is left open there on purpose, the library has it.

## What is assumed

**The profile.** Hypothesis 1.1 is the assumption of the paper: there is a nonzero smooth backward discretely self-similar profile in Euclidean three-space, up to one fixed orthogonal map at each return, with the stated decay. In Lean it is the structure `ClosedNS.Flat.Profile`. Neither the paper nor this library proves that a profile exists.

**Three results of others, which the paper cites.** Each is a named hypothesis of the theorem, written out in `ClosedNS/Defs.lean`. All three are about Euclidean three-space:

1. `Flat.AlpogeBuckmaster_4_1_and_4_2`: L. Alpöge and T. Buckmaster, *Finite-time blow-up for the Navier–Stokes equations* (November 20, 2026), Proposition 4.1 and Lemma 4.2. For viscosity one, the velocity field of a profile is a continuous path in the energy space of three-space and a mild solution on `[0, 1)`. The norm of this space is the `L²` norm of the gradient. It lies between two positive constant multiples of `(1 - t)^(-1/4)`, (4.4) in that paper.
2. `Flat.AlpogeBuckmaster_4_3`: the same paper, Proposition 4.3. The equation linearized about this field has a bounded linear right inverse in the space of paths with the norm `sup (1 - t)^(1/4 - κ) ‖v(t)‖` over `0 ≤ t < 1`, for some `0 < κ < 1/4`, after a correction of the initial velocity from a finite-dimensional space of solenoidal test fields.
3. `Flat.PineauVicol_9_1`: B. Pineau and V. Vicol, *On rotated backwards self-similar solutions of the incompressible 3D Navier–Stokes equations*, arXiv:2607.09619, Lemma 9.1. For viscosity one, `A > 0` and `0 < ε < 1`, a smooth solution in the backward cylinder `B_r(x₀) × (t₀ - r², t₀]`, `r > 0`, with velocity at most `A / r` has space derivatives of order `k` at most `C(k, ε, A) r^(-k-1)` in the cylinder with `(1 - ε) r` in place of `r`.

Everything on the manifold is proved in Lean from Mathlib's Riemannian metric and Levi-Civita connection: the smoothness of the connection and of the Ricci curvature, the Riemannian volume and the divergence theorem, charts in which the metric is close to a multiple of the Euclidean one, the Sobolev and Gaffney inequalities, the elliptic theory of `d* d + 1` on solenoidal fields, the heat flow, local smoothness and uniqueness, and the exclusion of further singular points. The solution itself comes from the construction in Lemma 5.1 and Proposition 5.2, so no general theorem on local existence is needed.

## Where the Lean proof differs from the printed one

- **Scaling.** The paper works with the metric `(ν T)^(-1) g`. Lean keeps the metric fixed, passes to viscosity one, and puts the scale `ℓ` into the charts and into the time variable `s = t / ℓ²`.
- **Charts.** The paper changes normal coordinates into coordinates with volume density one. Lean takes charts at scale `ℓ` in which the metric is `ℓ² G`, with `G` the identity at the center, `G - I` and the first derivatives of `G` of order `ℓ` and the second of order `ℓ²`. The paper has one more order at the center. A vector field is represented by its components times `ℓ^(3/2) √(det G)`, so that solenoidal fields stay solenoidal in the ordinary sense.
- **Comparison of the heat flows (Lemma 3.1).** The paper cuts the Euclidean flow off with a scalar function and estimates the projection error. Lean cuts off a vector potential, so that the localized field is solenoidal from the start.
- **The profile near the edge of the cutoff (Lemma 4.1).** The paper solves a divergence equation on an annulus. Lean splits the velocity into an average over small balls and the difference from it, and cuts off an explicit vector potential of each part.
- **All centers at once (Lemma 5.1 and Proposition 5.2).** The paper makes the approximate right inverse exact by a Neumann series and then solves the nonlinear equation. Lean uses the approximate one directly, in one contraction that also solves the nonlinear equation.
- **Local theory (Proposition 6.1).** Lean proves smoothness by a scale of powers of `(d* d + 1)^(-1/2)` instead of fractional Sobolev spaces, for smooth solenoidal initial velocities.
- **Regular points (Proposition 6.1).** The paper bounds the kernel of the projected heat flow and iterates. Lean has a local argument with two energy estimates, one for the two-form of the velocity and one for its codifferential, in which the pressure does not appear. It uses bounds of the velocity and its derivative in `L²` in addition to `L⁶`.
- **The norm of `H^s`** for `0 < s < 1` is defined by real interpolation between `L²` and `H¹`, with the constant for which the standard spectral theorem makes it the `L²` norm of `(1 + ∇*∇)^(s/2) u`. That identity is not proved here.

## What is not in Lean

- The existence of a profile, and any numerical certificate for one.
- Proofs of the three cited results. They are stated in Lean and assumed.
- The intermediate results of the paper in the form in which they are printed, where the Lean proof goes another way. The claim map says for each of them what Lean proves. In particular Lean does not state: Lemma 2.1 uniformly for the rescaled metrics, for the heat flow on all vector fields and for general `L^(3/2)` inputs, the comparisons (3.1) and (3.2) with the scalar cutoff and the powers printed there (Lean has the first power of the scale in place of the second, and `R^(-5/2)` in place of `R^(-7/2)` in (3.2)), the `L²` bound (4.2) of the defect and its weighted form (4.3), the pointwise bound of the pressure in (4.1), the exact right inverse of Lemma 5.1, Proposition 5.2 for every large radius, and from Proposition 6.1 the local existence of solutions and their uniqueness for initial velocities that are only in `H¹`, the criterion for regular points from `L⁶` bounds alone, and the bounds of the projected heat kernel.
- The remark that `A - 2 Ric` is `2 Def* Def` on solenoidal fields. The theorem is about the operator `A - 2 Ric`, as in equation (1.1) of the paper.
- The remarks after Theorem 1.2 (separation at short times for fixed points, convergence in Sobolev norms of negative order), and the remarks on earlier work in Section 1.

## Guide and claim map

[`WHAT_TO_READ.md`](WHAT_TO_READ.md) explains the definitions, the inputs, the order of the files and the checks. [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) puts the conditions and conclusions of Theorem 1.2 and the steps of its proof beside their places in Lean.

## How to verify

Install Lean via `elan` (the toolchain is pinned in `lean-toolchain` to `leanprover/lean4:v4.37.1`), then run from this directory:

```bash
./scripts/check.sh
```

Expected final line:

```text
PASS Build, source scan and mapped declaration audit.
```

To verify that `RegistrySolution` proves exactly the statement in `RegistryChallenge.lean`:

```bash
lake comparator --config comparator.json
lake comparator --paranoid --config comparator.json
```

Expected final line from each command:

```text
Your solution is okay!
```

To see the statement and its axioms:

```bash
lake env lean PrintAxioms.lean
```

## Rights

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE` and `../NOTICE`. Three short proofs in `ClosedNS/Flat/HeatPotential/Gaussian.lean` are adapted from the library `ClassicalAnalysis`, copyright (c) 2026 Michael Brackx, Apache License 2.0.
