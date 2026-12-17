# Release notes: preparing the public repository

## Proposed repository

- **Name:** `threehdm-stability-lean`
- **Description:** Lean 4 proofs of bounded-from-below conditions for the Δ(54)- and
  A₄-symmetric three-Higgs-doublet models, built on Mathlib and Physlib.
- **Topics:** `lean4`, `mathlib`, `physlib`, `formal-verification`, `theorem-proving`,
  `particle-physics`, `higgs`, `three-higgs-doublet-model`, `vacuum-stability`,
  `beyond-the-standard-model`

## Included

- `ThreeHDM.lean`, `ThreeHDM/{Basic,Delta54,A4}.lean`: the library. Builds with no `sorry` and
  only the three standard axioms.
- `README.md`: statements, assumptions, build instructions, status, prior work, citation.
- `PAPER_MAP.md`: equation map to arXiv:2605.07651v1.
- `A4_NOTES.md`: notes on the open A₄ sufficiency direction.
- `LICENSE`: Apache 2.0, "Copyright (c) 2026 The authors".
- `.github/workflows/build.yml`: `sorry` check, `lake exe cache get`, `lake build`, axiom audit
  (`leanprover/lean-action@v1.7.1`).
- `scripts/check_no_sorry.py`, `scripts/check_axioms.py`, `scripts/PrintAxioms.lean`: checks
  used by CI.
- `scripts/link-physlib-packages.sh`: optional local speed-up; now takes the Physlib path from
  the `PHYSLIB` environment variable and has no default local path.
- `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`: Physlib is now a git dependency at
  commit `3a61c790632fbb863b1a9a0f42cb9ff83a46af4f`; Lean `v4.36.0`.

## Changed for release

- Physlib changed from a local `path` dependency to a git dependency (same commit as the local
  checkout). The manifest entry was updated by hand to match; `lake env true` accepts it.
- README rewritten after the independent review: it now says this is an independent second
  machine-checked confirmation, credits J. A. Ibarra's earlier Lean 4 proof (acknowledged in
  Phys. Lett. B 880, 140760), drops "gap closed", "refined" and "resolving", describes the
  μ < 0 example as the standard flat direction, limits Questions 2–3 to the generic case, and
  states that A₄ sufficiency is open.
- `PAPER_MAP.md`: same corrections; notes that equation numbers follow arXiv v1 and how the
  published version differs; the section that reviewed the internal scoping file was replaced
  by a short proof-method section.
- Lean docstrings: copyright line set to "The authors"; Δ(54) module header credits the earlier
  proof; μ < 0 wording and the x ≥ −1/4 note toned down; A₄ equation numbers fixed (R is
  Eq. (10); t-path 1 is Eqs. (16)–(18); t-path 3 is Eqs. (26)–(28); q-paths are Eqs. (33)–(36)).
  No proof changed; the library was rebuilt and the axiom audit rerun.

## Excluded

- `SCOPING.md` (internal planning: other candidate projects, local tooling and machine setup).
  A short public "Motivation" section in the README replaces it.
- Local build directories (`.lake/`, gitignored).

## Licence findings

- No third-party files are vendored. Mathlib and Physlib are fetched at build time and are
  Apache 2.0, compatible with this repository's Apache 2.0 licence.
- `PotentialIsStable` follows the pattern of Physlib's `TwoHiggsDoublet.PotentialIsStable`
  (same licence); this is noted in the README.
- Equations transcribed from the papers are facts and are cited; no paper text or figures are
  copied.

## Open questions for the owner

1. **Git history must not be published as is.** The two existing commits (and the commit adding
   these changes) carry a personal name and e-mail as author, and the earlier commits contain
   local absolute paths and `SCOPING.md`. Publish from a fresh history (for example a single
   squashed commit on an orphan branch) with a neutral author identity. This was not done here
   because rewriting history was outside the task.
2. **Author names for the citation and copyright.** Both use "The authors" for now. Replace
   with real names, and fill in the repository URL in the BibTeX entry, if wanted.
3. **AI-assistance sentence.** The README says the work was developed with AI coding
   assistants (both papers involved, and the earlier Ibarra proof, disclose this). Keep or drop.
4. **The earlier Ibarra proof.** Its repository returned 404 when checked. Consider contacting
   the paper's authors or Ibarra before publishing, to confirm what it covers and whether the
   "what this repository adds" list should shrink.
5. **First CI run.** The workflow has not run on GitHub. `lake exe cache get` provides Mathlib;
   Physlib modules imported by the project are compiled from source, which may take a while on
   a hosted runner. Check the first run.
6. **The "independent review" sentence** in the README refers to a review that is not public.
   Keep, drop, or publish the review.
