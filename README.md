# Alpöge–Buckmaster's Profile Would Break Unforced Navier–Stokes at Any Nonempty Finite Set on Closed Riemannian 3-Manifolds

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/TPTCP.CPJPF  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25736278  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25648388  
**Hexagon Math:** https://hexagonmath.org/2612.08789

## Abstract

We work under the Euclidean backward discretely self-similar profile hypothesis of Alpöge and Buckmaster. Earlier conditional blowup transfers discussed here treat flat metrics only and do not cover this profile-transfer problem on general closed Riemannian three-manifolds. On every smooth closed Riemannian three-manifold (M, g), we construct smooth unforced incompressible Navier–Stokes solutions whose entire first singular set is any prescribed nonempty finite set of points. This holds for both the Hodge Laplacian and the deformation-tensor viscosity. The blowup time T > 0 may be any time below a threshold that depends on (M, g), the viscosity, the smooth solenoidal background b, and the prescribed points. We alter b only inside geodesic balls of radius comparable to the diffusion length, orthogonally to every harmonic one-form, and as T ↓ 0 the initial data converge to b in H^s (s < 1/2) and L^p (1 ≤ p < 3).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_navier_stokes_closed_manifold_singular_points/tree/main/lean (checked with `lake comparator` using `nanoda` 0.4.32; pinned snapshot at [`v1.01`](https://github.com/david44hello/paper_navier_stokes_closed_manifold_singular_points/tree/v1.01/lean)). The main theorem of the paper — Theorem 1.2 (`ClosedNS.theorem_1_2`) — is proved in Lean 4 using only Lean's three standard axioms, with zero `sorry` and no custom axioms, conditional on Hypothesis 1.1 (`Flat.Profile`, the assumed backward discretely self-similar Euclidean profile) and three cited Euclidean literature results passed as theorem parameters — Alpöge–Buckmaster Proposition 4.1 and Lemma 4.2 (`Flat.AlpogeBuckmaster_4_1_and_4_2`), Alpöge–Buckmaster Proposition 4.3 (`Flat.AlpogeBuckmaster_4_3`), and Pineau–Vicol Lemma 9.1 (`Flat.PineauVicol_9_1`) — whose proofs are not formalized in Lean here. No step of this paper's own proof and no external computer check is assumed; all manifold geometry, Hodge Laplacian and deformation-tensor viscosity operators (`A` and `A - 2 Ric`), scaled charts, heat-flow comparison, contraction construction, local smoothness and uniqueness, and regular-point exclusion are proved in Lean from Mathlib. Existence of a profile, any numerical certificate, the spectral-theorem identification of the real-interpolation `H^s` norm, the identity `A - 2 Ric = 2 Def* Def` on solenoidal fields, intermediate lemmas in their printed forms where Lean takes another route, and the remarks are outside the formalization; see [`lean/README.md`](lean/README.md) and the [proof guide](lean/WHAT_TO_READ.md).

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_navier_stokes_closed_manifold_singular_points/

## Contents

- `paper/navier_stokes_closed_manifold_singular_points_v3.pdf`: the paper (v3, 15 pages).
- `paper/navier_stokes_closed_manifold_singular_points_v3.tex`: its LaTeX source.
- `paper/figures/fig1_before_after.pdf, paper/figures/fig2_charts_and_split.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_navier_stokes_closed_manifold_singular_points/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_navier_stokes_closed_manifold_singular_points/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 06:10:31 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981652** (`2026-12-26 06:31:57 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_navier_stokes_closed_manifold_singular_points/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_navier_stokes_closed_manifold_singular_points/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 14:25:34 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981698** (`2026-12-26 15:32:26 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_navier_stokes_closed_manifold_singular_points/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_navier_stokes_closed_manifold_singular_points/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 02:55:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982097** (`2026-12-29 02:59:22 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
