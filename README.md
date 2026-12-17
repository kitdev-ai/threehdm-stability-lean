# Stability of the Δ(54)- and A₄-symmetric three-Higgs-doublet models in Lean 4

A Lean 4 formalisation, built on Mathlib and Physlib, of the bounded-from-below (BFB) conditions
for two symmetric three-Higgs-doublet models (3HDMs):

- **Δ(54).** A machine-checked proof of the BFB conditions of Jurčiukonis and Lavoura,
  Phys. Lett. B **880** (2026) 140760 ([arXiv:2605.07651](https://arxiv.org/abs/2605.07651)),
  with a strict version, a full-potential version, the global-minimum value and location in
  the generic case, irredundancy of the eight conditions, and corollaries for four special
  symmetry classes.
- **A₄.** A machine-checked proof that the conditions conjectured by Lavoura and Milagre
  ([arXiv:2611.05475](https://arxiv.org/abs/2611.05475)) are *necessary*, and an exact proof
  that at Λ₄ = 0 they coincide with the S₄ conditions of Ivanov and Vazão (JHEP **11** (2020)
  104). Sufficiency is **not** proved.

All proofs are checked by Lean `v4.36.0` with no `sorry`, no `native_decide`, and only the
three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Status and prior work

**This is not the first proof of the Δ(54) result, and not the first Lean proof.** The published
version of the Jurčiukonis–Lavoura paper (footnote 8 and the acknowledgements) credits an
earlier formal proof of the main result in Lean 4 by J. A. Ibarra, developed during the
refereeing of the paper (between May and July 2026) and published at the time at
`github.com/ibarrajo/ApplePie` (file `ApplePie/Hypotheses/Delta54ThreeHDMStability.lean`). That
link was not reachable when this repository was prepared, so we could not compare the two
formalisations. This repository is an independent, second machine-checked confirmation.

The published paper also already contains the key argument: the orbit space lies inside a
polytope whose vertices are realised by field configurations, so V₄ is minimised at a vertex
whether or not the orbit space fills the polytope. Its footnote 7 cites Ivanov and Nishi
(Phys. Rev. D **82** (2010) 015014) for the bound x ≥ −1/4. (arXiv v1, which `PAPER_MAP.md`
follows for equation numbers, states that bound without derivation.)

What this repository adds, as far as we know and subject to the earlier proof we could not
inspect:

1. an explicit rational convex-combination certificate for the 4D polytope
   (`one_add_three_x_mul_lamHatFun`); the paper defers this step to a computer-algebra check;
2. the strict version (V₄ > 0 for H ≠ 0) and the full-potential version for every μ;
3. the exact global-minimum value, and the location of the global minimum when one vertex
   value is strictly smallest;
4. irredundancy: none of the eight conditions follows from the other seven;
5. corollaries for Δ(54) × CP, [U(1) × U(1)] ⋊ S₃, Σ(36) and U(3);
6. for A₄: a machine-checked necessity proof (a verification of a derivation the paper already
   presents) and the exact S₄ equivalence, which the paper checks numerically.

An independent review checked the Lean statements against both papers equation by equation and
found them faithful.

## 1. The Δ(54) model (`ThreeHDM/Delta54.lean`)

Let $H = (\Phi_1, \Phi_2, \Phi_3) \in (\mathbb{C}^2)^3$ (`ThreeHiggsDoublet`, using Physlib's
`StandardModel.HiggsVec := EuclideanSpace ℂ (Fin 2)`), $A_{kl} = \Phi_k^\dagger \Phi_l$, and
$$N = \sum_{k=1}^3 A_{kk}, \qquad
Q = A_{11} A_{22} + A_{11} A_{33} + A_{22} A_{33}, \qquad
R = |A_{12}|^2 + |A_{13}|^2 + |A_{23}|^2, \qquad
P = A_{12} A_{13} + A_{21} A_{23} + A_{31} A_{32}.$$
The most general renormalizable $SU(2) \times U(1) \times \Delta(54)$-invariant scalar potential
(arXiv:2605.07651, Eqs. (5a)–(5b)) is $V(H) = V_2(H) + V_4(H)$ with real parameters
$(\mu, \lambda_1, \lambda_2, \lambda_3, \lambda_4, \lambda_5)$:
$$V_2(H) = \mu N, \qquad
V_4(H) = \lambda_1 N^2 + \lambda_2 (R - Q) + 2\lambda_3 (\Re P - R) + \lambda_4 Q + 2\sqrt{3}\,\lambda_5 \Im P.$$

Define the eight vertex coupling combinations $\hat{\lambda}_1, \dots, \hat{\lambda}_8$
(`Delta54.lamHat`, Eqs. (20a)–(20h)):
$$\begin{aligned}
\hat{\lambda}_1 &= \lambda_1, &
\hat{\lambda}_2 &= \lambda_1 + \tfrac{1}{3}\lambda_4, \\
\hat{\lambda}_3 &= \lambda_1 - \tfrac{1}{4}\lambda_2 + \tfrac{1}{3}\lambda_4, &
\hat{\lambda}_4 &= \lambda_1 - \tfrac{1}{4}\lambda_2 + \tfrac{1}{4}\lambda_4, \\
\hat{\lambda}_5 &= \lambda_1 - \tfrac{1}{4}(\lambda_2 + \lambda_3) + \tfrac{1}{3}\lambda_4 + \tfrac{1}{4}\lambda_5, &
\hat{\lambda}_6 &= \lambda_1 - \lambda_3 + \tfrac{1}{3}\lambda_4 + \lambda_5, \\
\hat{\lambda}_7 &= \lambda_1 - \tfrac{1}{4}(\lambda_2 + \lambda_3) + \tfrac{1}{3}\lambda_4 - \tfrac{1}{4}\lambda_5, &
\hat{\lambda}_8 &= \lambda_1 - \lambda_3 + \tfrac{1}{3}\lambda_4 - \lambda_5.
\end{aligned}$$

### Theorems

1. **BFB conditions** (`ThreeHiggsDoublet.Delta54.quarticTerm_nonneg_iff`). This is the
   paper's main result, stated there as a conjecture in arXiv v1:
   ```lean
   theorem quarticTerm_nonneg_iff (par : PotentialParameters) :
       (∀ H : ThreeHiggsDoublet, 0 ≤ quarticTerm par H) ↔ ∀ v : Vertex, 0 ≤ lamHat par v
   ```

2. **Strict version** (`ThreeHiggsDoublet.Delta54.quarticTerm_pos_iff`):
   ```lean
   theorem quarticTerm_pos_iff (par : PotentialParameters) :
       (∀ H : ThreeHiggsDoublet, H ≠ 0 → 0 < quarticTerm par H) ↔ ∀ v : Vertex, 0 < lamHat par v
   ```

3. **Full potential, any μ** (`ThreeHiggsDoublet.Delta54.potentialIsStable_iff`;
   `PotentialIsStable` follows Physlib's `TwoHiggsDoublet.PotentialIsStable`):
   ```lean
   theorem potentialIsStable_iff (par : PotentialParameters) :
       PotentialIsStable par ↔
         (∀ v : Vertex, 0 ≤ lamHat par v) ∧ (par.μ < 0 → ∀ v : Vertex, 0 < lamHat par v)
   ```
   with the cases `potentialIsStable_iff_of_mu_neg` and `potentialIsStable_iff_of_mu_nonneg`.
   For μ < 0 the strict inequalities are needed because of the standard flat direction: if
   some λ̂_v = 0, V₄ vanishes along a ray and μN → −∞ along it.
   `exists_nonneg_lamHat_not_potentialIsStable` records this with μ = −1, λ₄ = 3, all other
   λ = 0. This is the usual V₄ ≥ 0 versus V₄ > 0 convention, not a correction of the paper,
   which defines BFB as V₄ ≥ 0.

4. **Sharp bound and global minimum** (`minLamHat_mul_N_sq_le_quarticTerm`,
   `potential_global_min_isLeast`, `global_min_orbit_eq_vertex`):
   - for all H, (min_v λ̂_v) N(H)² ≤ V₄(H);
   - if μ < 0 and all λ̂_v > 0, the global minimum of V is −μ²/(4 min_v λ̂_v);
   - if moreover one λ̂_v is strictly smaller than the other seven, every global minimiser sits
     at the orbit-space vertex V_v, with N = −μ/(2λ̂_v) (neutral for V₁, V₂, V₆, V₈;
     charge-breaking for V₃, V₄, V₅, V₇).

   This covers the paper's Questions 2 and 3 in the generic case only. Ties between vertices
   (where minimisers fill a face) are not treated.

5. **Irredundancy** (`vertex_condition_irredundant`): for each v there are explicit integer
   parameters with λ̂_v < 0 and λ̂_w > 0 for all w ≠ v.

6. **Special cases**, each in weak, strict and full-potential form:
   - Δ(54) × CP (λ₅ = 0), six conditions: `quarticTerm_nonneg_iff_cp`,
     `quarticTerm_pos_iff_cp`, `potentialIsStable_iff_cp`;
   - [U(1) × U(1)] ⋊ S₃ (λ₃ = λ₅ = 0), four conditions: `quarticTerm_nonneg_iff_U1xU1_S3`, ...;
   - Σ(36) (λ₄ = λ₅ = 0), four conditions: `quarticTerm_nonneg_iff_Sigma36`, ...;
   - U(3) (λ₃ = λ₄ = λ₅ = 0), two conditions λ₁ ≥ 0 and λ₁ − λ₂/4 ≥ 0:
     `quarticTerm_nonneg_iff_U3`, ...

**Proof method.** Every nonzero configuration has orbit-space coordinates (x, y, q, t) in the
polytope of Eq. (17), by five sum-of-squares identities (`R_le_Q`, `four_Q_sub_R_le`,
`three_Q_le` in `Basic.lean`; `R_add_two_reP_nonneg`, `R_sub_reP_sub_nonneg` in
`Delta54.lean`). Each slice at fixed x is a 3-simplex interpolating between the tetrahedra
{V₁, V₂, V₆, V₈} at x = 0 and {V₄, V₃, V₅, V₇} at x = −1/4, which gives the identity
(1 + 3x) λ̂(x, y, q, t) = Σ_v w_v(x, y, q, t) λ̂_v with explicit weights w_v ≥ 0. The eight
vertices are realised by explicit doublet configurations.

## 2. The A₄ model (`ThreeHDM/A4.lean`)

- `A4.quarticTerm`: the potential of Eqs. (3a)–(3c) of arXiv:2611.05475, with its orbit-space
  form (Eq. (4)) and invariance under the gauge group and the A₄ generators.
- `A4.LavouraMilagreConditions`: conditions (43a)–(47b). `A4.BFBConjecture : Prop` states the
  conjectured equivalence; it is a definition, not a theorem.
- **Necessity** (`A4.quarticTerm_nonneg_imp_lavouraMilagre`):
  `(∀ H, 0 ≤ quarticTerm par H) → LavouraMilagreConditions par`, proved from the explicit
  configurations of the paper (vertices A, B, C, C′, D, Ā; t-paths 1–3; q-paths).
- **S₄ equivalence** (`A4.S4_lavouraMilagre_iff_ivanovVazao`): at Λ₄ = 0 the Lavoura–Milagre
  conditions and the Ivanov–Vazão S₄ conditions (`A4.IvanovVazaoS4Conditions`) define the same
  subset of ℝ⁴. The paper checks this numerically. The theorem relates two sets of
  inequalities; it does not formalise Ivanov and Vazão's proof that their conditions
  characterise BFB.

**Open.** Sufficiency of the A₄ conditions is not proved here. For Λ₄ ≠ 0 it is the open
Lavoura–Milagre conjecture. For Λ₄ = 0 it would follow from the S₄ equivalence plus the
published Ivanov–Vazão result, which is not machine-checked here. `A4_NOTES.md` describes a
possible strategy and the obstacles.

## 3. Assumptions and scope

- Tree-level scalar potential, evaluated on constant field configurations
  H = (Φ₁, Φ₂, Φ₃) ∈ (ℂ²)³, using Physlib's `StandardModel.HiggsVec`.
- Exact Δ(54)- or A₄-invariant potential with quadratic part V₂ = μN (no soft breaking).
- BFB means V₄ ≥ 0 on all configurations, as in both papers, unless stated otherwise.
- `PAPER_MAP.md` maps every definition and theorem to the equations of arXiv:2605.07651v1.

## 4. Building

Versions: Lean `v4.36.0` (`lean-toolchain`), Physlib at commit `3a61c790632f` (pinned in
`lakefile.toml`), and the Mathlib version Physlib pins (`v4.36.0`, see `lake-manifest.json`).

```sh
# 1. Install elan (the Lean version manager), if needed:
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh

# 2. Fetch dependencies and the prebuilt Mathlib cache, then build:
lake exe cache get
lake build
```

The first build compiles the parts of Physlib that this project imports; Mathlib comes from the
cache. To check axioms and the absence of `sorry`:

```sh
python3 scripts/check_no_sorry.py ThreeHDM.lean ThreeHDM
lake env lean scripts/PrintAxioms.lean
```

**Optional local speed-up.** If you already have a built Physlib checkout at the pinned commit,
`PHYSLIB=/path/to/physlib bash scripts/link-physlib-packages.sh` links it and its packages into
`.lake/packages` so that nothing is downloaded or rebuilt. This is not needed for a normal
build.

Continuous integration (`.github/workflows/build.yml`) runs the `sorry` check, `lake exe cache
get`, `lake build`, and the axiom audit.

## 5. Repository layout

- `ThreeHDM/Basic.lean`: `ThreeHiggsDoublet`, gauge action, ω, bilinears `A`, invariants `N`,
  `Q`, `R`, and inequalities valid for any 3HDM (`R_le_Q`, `four_Q_sub_R_le`, `three_Q_le`).
- `ThreeHDM/Delta54.lean`: the Δ(54) model and all Δ(54) theorems above.
- `ThreeHDM/A4.lean`: the A₄ model, necessity, and the S₄ equivalence.
- `PAPER_MAP.md`: equation-by-equation map from arXiv:2605.07651v1 to Lean names.
- `A4_NOTES.md`: notes on the open A₄ sufficiency direction.
- `scripts/`: `sorry` and axiom checks, and the optional Physlib link script.

## 6. Axiom audit

`lake env lean scripts/PrintAxioms.lean` prints:

```text
'ThreeHiggsDoublet.R_le_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeHiggsDoublet.four_Q_sub_R_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeHiggsDoublet.three_Q_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeHiggsDoublet.Delta54.quarticTerm_nonneg_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeHiggsDoublet.Delta54.quarticTerm_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeHiggsDoublet.Delta54.minLamHat_mul_N_sq_le_quarticTerm' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeHiggsDoublet.Delta54.potentialIsStable_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeHiggsDoublet.Delta54.potentialIsStable_iff_of_mu_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeHiggsDoublet.Delta54.potentialIsStable_iff_of_mu_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeHiggsDoublet.Delta54.exists_nonneg_lamHat_not_potentialIsStable' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeHiggsDoublet.Delta54.potential_global_min_isLeast' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeHiggsDoublet.Delta54.global_min_orbit_eq_vertex' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeHiggsDoublet.Delta54.vertex_condition_irredundant' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeHiggsDoublet.Delta54.quarticTerm_nonneg_iff_cp' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeHiggsDoublet.Delta54.quarticTerm_nonneg_iff_U1xU1_S3' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeHiggsDoublet.Delta54.quarticTerm_nonneg_iff_Sigma36' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeHiggsDoublet.Delta54.quarticTerm_nonneg_iff_U3' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeHiggsDoublet.A4.quarticTerm_nonneg_imp_lavouraMilagre' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeHiggsDoublet.A4.S4_lavouraMilagre_iff_ivanovVazao' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 7. Motivation

The two-Higgs-doublet analogue of this problem is where formalisation in Physlib found a
marginal-case gap in a published stability criterion (Tooby-Smith,
[arXiv:2603.08139](https://arxiv.org/abs/2603.08139)). The 3HDM papers above stated their
conditions as conjectures checked numerically, which made them natural targets for a
machine-checked treatment. For Δ(54) the formal proof confirms the published result; for A₄ it
confirms necessity and leaves sufficiency open.

## 8. How to cite

Please cite the original papers:

- D. Jurčiukonis and L. Lavoura, *Conditions for boundedness from below of a Δ(54)-symmetric
  three-Higgs-doublet model*, Phys. Lett. B **880** (2026) 140760,
  doi:[10.1016/j.physletb.2026.140760](https://doi.org/10.1016/j.physletb.2026.140760),
  arXiv:2605.07651.
- L. Lavoura and A. Milagre, *Complete set of bounded-from-below conditions for the
  A₄-symmetric three-Higgs-doublet model*, arXiv:2611.05475.
- I. P. Ivanov and F. Vazão, JHEP **11** (2020) 104, arXiv:2006.00036.
- the earlier Lean proof of the Δ(54) result by J. A. Ibarra, credited in the published
  Jurčiukonis–Lavoura paper.

To cite this formalisation:

```bibtex
@software{threehdm_stability_lean,
  title  = {Stability of the {$\Delta(54)$}- and {$A_4$}-symmetric three-Higgs-doublet models in {Lean} 4},
  author = {{The authors}},
  year   = {2026},
  note   = {Lean 4 formalisation built on Mathlib and Physlib},
  url    = {<repository URL>}
}
```

This work builds on [Mathlib](https://github.com/leanprover-community/mathlib4) and
[Physlib](https://github.com/leanprover-community/physlib). It was developed with the help of
AI coding assistants; every proof is checked by the Lean kernel.

## 9. Licence

Apache License 2.0; see `LICENSE`. Mathlib and Physlib, which are dependencies fetched at build
time and not included in this repository, are also released under Apache 2.0. No third-party
files are included.
