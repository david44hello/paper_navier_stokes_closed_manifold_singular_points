# One Flat-Space Blowup Profile Would Break Navier–Stokes at Any Nonempty Finite Set of Points on Every Closed Riemannian 3-Manifold

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/TPTCP.CPJPF  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25658460  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25648388

## Abstract

Assume the backward discretely self-similar profile hypothesis of Alpöge and Buckmaster in Euclidean three-space. On every smooth closed Riemannian three-manifold we construct unforced incompressible Navier–Stokes flow with any prescribed nonempty finite set as its entire first singular set. This holds for both Hodge and deformation tensor viscosity. The first singular time can be any sufficiently small positive time. We can start from any smooth solenoidal background and change it only inside balls of radius comparable to the diffusion length. As the prescribed time decreases to zero, the changes tend to zero in H^s for every s < 1/2 and in L^p for 1 ≤ p < 3. We estimate the metric error on the shrinking profile directly in the equation and transfer its linearized right inverse by comparing projected heat flows in volume coordinates.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_navier_stokes_closed_manifold_singular_points/tree/main/lean (checked with `lake comparator` using `nanoda` 0.4.32; pinned snapshot at [`v1.01`](https://github.com/david44hello/paper_navier_stokes_closed_manifold_singular_points/tree/v1.01/lean)). The main theorem of the paper — Theorem 1.2 (`ClosedNS.theorem_1_2`) — is proved in Lean 4 using only Lean's three standard axioms, with zero `sorry` and no custom axioms, conditional on Hypothesis 1.1 (`Flat.Profile`, the assumed backward discretely self-similar Euclidean profile) and three cited Euclidean literature results passed as theorem parameters — Alpöge–Buckmaster Proposition 4.1 and Lemma 4.2 (`Flat.AlpogeBuckmaster_4_1_and_4_2`), Alpöge–Buckmaster Proposition 4.3 (`Flat.AlpogeBuckmaster_4_3`), and Pineau–Vicol Lemma 9.1 (`Flat.PineauVicol_9_1`) — whose proofs are not formalized in Lean here. No step of this paper's own proof and no external computer check is assumed; all manifold geometry, Hodge Laplacian and deformation-tensor viscosity operators (`A` and `A - 2 Ric`), scaled charts, heat-flow comparison, contraction construction, local smoothness and uniqueness, and regular-point exclusion are proved in Lean from Mathlib. Existence of a profile, any numerical certificate, the spectral-theorem identification of the real-interpolation `H^s` norm, the identity `A - 2 Ric = 2 Def* Def` on solenoidal fields, intermediate lemmas in their printed forms where Lean takes another route, and the remarks are outside the formalization; see [`lean/README.md`](lean/README.md) and the [proof guide](lean/WHAT_TO_READ.md).

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_navier_stokes_closed_manifold_singular_points/

## Contents

- `paper/navier_stokes_closed_manifold_singular_points_v2.pdf`: the paper (v2, 11 pages).
- `paper/navier_stokes_closed_manifold_singular_points_v2.tex`: its LaTeX source.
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

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
