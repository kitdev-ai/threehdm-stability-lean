# Paper Correspondence Map: arXiv:2605.07651 (Δ(54) 3HDM)

This table maps every Lean definition, invariant, vertex, inequality, and theorem in
`ThreeHDM/Basic.lean` and `ThreeHDM/Delta54.lean` to the exact equation numbers and sections of:

> D. Jurčiukonis and L. Lavoura, *Conditions for boundedness from below of a $\Delta(54)$-symmetric
> three-Higgs-doublet model*, Phys. Lett. B **880** (2026) 140760,
> [arXiv:2605.07651v1](https://arxiv.org/abs/2605.07651) (`54_v6.tex`).

Equation numbers refer to arXiv v1. The published version differs from v1 in footnotes 4, 7
and 8, in the paragraph on the concavity of the orbit space, and in the wording of Question 3.
Footnote 8 and the acknowledgements of the published version credit an earlier Lean 4 proof of
the main result by J. A. Ibarra; this repository is an independent second formalisation.

## 1. Configuration space, gauge group, and bilinears

| Paper reference | Paper notation / formula | Lean identifier | File |
|---|---|---|---|
| Sec. 1, Eqs. (1a)–(1c) | Three $SU(2)$ doublets $\Phi_1, \Phi_2, \Phi_3 \in \mathbb{C}^2$ with common hypercharge | `ThreeHiggsDoublet` (fields `Φ1`, `Φ2`, `Φ3 : StandardModel.HiggsVec`, where `HiggsVec := EuclideanSpace ℂ (Fin 2)`) | `ThreeHDM/Basic.lean` |
| Sec. 1 | $SU(2) \times U(1)$ gauge action | `SMul StandardModel.GaugeGroupI ThreeHiggsDoublet`, `MulAction StandardModel.GaugeGroupI ThreeHiggsDoublet` | `ThreeHDM/Basic.lean` |
| Sec. 1, Eq. (2) | $N := \sum_{k=1}^3 \Phi_k^\dagger \Phi_k$ | `ThreeHiggsDoublet.N` | `ThreeHDM/Basic.lean` |
| Sec. 1 (after Eq. (2)) | $A_{kl} := \Phi_k^\dagger \Phi_l$, $A_{lk} = A_{kl}^*$ | `ThreeHiggsDoublet.A`, `A_conj_symm` | `ThreeHDM/Basic.lean` |
| Sec. 1 (after Eq. (3b)) | $\omega := \exp(2i\pi / 3)$ | `ThreeHiggsDoublet.omega`, `omega_eq_exp` | `ThreeHDM/Basic.lean` |
| Sec. 1, Eq. (3a) | $\Phi_1 \to \Phi_2 \to \Phi_3 \to \Phi_1$ | `Delta54.cyclicShift` | `ThreeHDM/Delta54.lean` |
| Sec. 1, Eq. (3b) | $\Phi_2 \to \omega \Phi_2$, $\Phi_3 \to \omega^2 \Phi_3$ | `Delta54.phaseShift` | `ThreeHDM/Delta54.lean` |
| Sec. 1, Footnote 1 | Automatic $\Delta(27) \to \Delta(54)$ enhancement $\Phi_2 \leftrightarrow \Phi_3$ | `Delta54.swap23` | `ThreeHDM/Delta54.lean` |
| Sec. 1, Footnote 4 | Charge-conserving (neutral) condition $A_{kl} A_{lk} = A_{kk} A_{ll}$ ($x = 0$, i.e. $R = Q$) | `ThreeHiggsDoublet.IsNeutral` | `ThreeHDM/Basic.lean` |
| Sec. 4 | $CP$ symmetry ($\Phi_k \to \Phi_k^*$, setting $\lambda_5 = 0$) | `Delta54.cpConj`, `potential_cpConj_of_lam5_zero` | `ThreeHDM/Delta54.lean` |

*Inner-product convention note:* Mathlib's `InnerProductSpace ℂ HiggsVec` defines `⟪u, v⟫_ℂ`
conjugate-linear in the first argument and linear in the second (`star u ⬝ᵥ v`), matching
physics notation $u^\dagger v = \Phi_k^\dagger \Phi_l$ (`A_apply_coords`).

## 2. Invariants, scalar potential, and orbit-space coordinates

| Paper reference | Paper notation / formula | Lean identifier | File |
|---|---|---|---|
| Sec. 1, Eq. (4a) | $Q := A_{11} A_{22} + A_{11} A_{33} + A_{22} A_{33}$ | `ThreeHiggsDoublet.Q`, `Q_eq_A` | `ThreeHDM/Basic.lean` |
| Sec. 1, Eq. (4b) | $R := A_{12} A_{21} + A_{13} A_{31} + A_{23} A_{32}$ | `ThreeHiggsDoublet.R`, `R_eq_mul_conj_re` | `ThreeHDM/Basic.lean` |
| Sec. 1, Eq. (4c) | $P := A_{12} A_{13} + A_{21} A_{23} + A_{31} A_{32}$ | `Delta54.P` | `ThreeHDM/Delta54.lean` |
| Sec. 1, Eqs. (5a)–(5b) | Parameters $\mu, \lambda_1, \dots, \lambda_5 \in \mathbb{R}$ | `Delta54.PotentialParameters` (`μ`, `lam1`–`lam5`) | `ThreeHDM/Delta54.lean` |
| Sec. 1, Eq. (5a) | $V_2 = \mu N$ | `Delta54.massTerm` | `ThreeHDM/Delta54.lean` |
| Sec. 1, Eq. (5b) | $V_4 = \lambda_1 N^2 + \lambda_2 (R - Q) + 2\lambda_3 (\Re P - R) + \lambda_4 Q + 2\sqrt{3}\,\lambda_5 \Im P$ | `Delta54.quarticTerm` | `ThreeHDM/Delta54.lean` |
| Sec. 1, Eq. (6) | $x := (R-Q)/N^2$, $y := 2(\Re P - R)/N^2$, $q := Q/N^2$, $t := 2\sqrt{3}\,\Im P / N^2$ | `orbitX`, `orbitY`, `orbitQ`, `orbitT` | `ThreeHDM/Delta54.lean` |
| Sec. 1, Eq. (7) | $\hat{\lambda} := \lambda_1 + \lambda_2 x + \lambda_3 y + \lambda_4 q + \lambda_5 t$ | `Delta54.lamHatFun` | `ThreeHDM/Delta54.lean` |
| Sec. 1, Eq. (8) | $V = V_2 + V_4 = \mu N + \hat{\lambda} N^2$ | `Delta54.potential`, `potential_eq_mu_N_add_lamHat` | `ThreeHDM/Delta54.lean` |

*Field-name note:* Because `λ` is a reserved keyword in Lean 4, the five real quartic couplings
$\lambda_1, \dots, \lambda_5$ are named `lam1`, `lam2`, `lam3`, `lam4`, `lam5` in
`Delta54.PotentialParameters`.

## 3. Orbit-space inequalities and the 4D polytope

| Paper reference | Paper inequality / derivation | Lean theorem | Proof method in Lean |
|---|---|---|---|
| Sec. 2, Eqs. (11)–(12) | $A_{kk} A_{ll} - |A_{kl}|^2 = |ad - bc|^2 \ge 0 \implies Q \ge R$ ($x \le 0$) | `lagrange_identity`, `R_le_Q` | Exact sum of 3 `normSq` terms |
| Sec. 2 (bullet 2) | $R \ge 0 \implies x + q \ge 0$ | `ThreeHiggsDoublet.R_nonneg` | Sum of 3 `normSq` terms (also implied by Eq. (17)) |
| Sec. 2, Eq. (13) | $|A_{12} + A_{23} + A_{31}|^2 = R + 2\Re P \ge 0 \implies 3(x+q) + y \ge 0$ | `R_add_two_reP_nonneg` | Exact `normSq` identity |
| Sec. 2, Eq. (14a) | $|A_{12} + \omega A_{23} + \omega^2 A_{31}|^2 = R - \Re P - \sqrt{3}\,\Im P \ge 0 \implies t \le -y$ | `R_sub_reP_sub_sqrt3_imP_nonneg` | Exact sum of squares (`R_sub_reP_sub_nonneg` at $s = \sqrt{3}$) |
| Sec. 2, Eq. (14b) | $|A_{12} + \omega^2 A_{23} + \omega A_{31}|^2 = R - \Re P + \sqrt{3}\,\Im P \ge 0 \implies y \le t$ | `R_sub_reP_add_sqrt3_imP_nonneg` | Exact sum of squares (`R_sub_reP_sub_nonneg` at $s = -\sqrt{3}$) |
| Sec. 2, Eq. (15) | $Q \le N^2 / 3 \implies q \le 1/3$ | `three_Q_le` | $2(N^2 - 3Q) = \sum_{k<l} (\|\Phi_k\|^2 - \|\Phi_l\|^2)^2 \ge 0$ |
| Sec. 2, Eq. (16) | $Q - R \le N^2 / 4 \implies x \ge -1/4$ *(v1: "maximizing ... one finds"; published version cites Ivanov–Nishi 2010, footnote 7)* | `four_Q_sub_R_le` | Exact Cauchy–Binet / $2 \times 2$ Gram-matrix identity: $N^2 - 4(Q - R) = (\|a\|^2 - \|b\|^2)^2 + 4|\langle a, b \rangle|^2 \ge 0$ |
| Sec. 2, Eq. (17) | $-\frac{1}{4} \le x \le 0$, $3x + y + 3q \ge 0$, $q \le \frac{1}{3}$, $y \le t \le -y$ | `Delta54.InPolytope`, `orbit_inPolytope` | Combines the five inequalities above for any $H \neq 0$ |

## 4. The eight vertices, doublet realizations, and $\hat{\lambda}_1, \dots, \hat{\lambda}_8$

| Vertex | Paper coords | Paper config | Paper $\hat{\lambda}_i$ | Lean identifiers | Neutral? |
|---|---|---|---|---|---|
| $V_1$ | Eq. (9a): $(0, 0, 0, 0)$ | Eq. (10a): $(0,1),(0,0),(0,0)$ | Eq. (20a): $\lambda_1$ | `Vertex.V1`, `vertexCoords`, `vertexConfig`, `lamHat` | Yes (`x = 0`) |
| $V_2$ | Eq. (9b): $(0, 0, \frac{1}{3}, 0)$ | Eq. (10b): $(0,1),(0,1),(0,1)$ | Eq. (20b): $\lambda_1 + \frac{\lambda_4}{3}$ | `Vertex.V2` | Yes (`x = 0`) |
| $V_3$ | Eq. (18a): $(-\frac{1}{4}, 0, \frac{1}{3}, 0)$ | Eq. (19b): $(0,1), \frac{1}{2}(\sqrt{3},-1), \frac{1}{2}(-\sqrt{3},-1)$ | Eq. (20c): $\lambda_1 - \frac{\lambda_2}{4} + \frac{\lambda_4}{3}$ | `Vertex.V3` | No (`x = -1/4`) |
| $V_4$ | Eq. (18b): $(-\frac{1}{4}, 0, \frac{1}{4}, 0)$ | Eq. (19a): $(0,1),(1,0),(0,0)$ | Eq. (20d): $\lambda_1 - \frac{\lambda_2}{4} + \frac{\lambda_4}{4}$ | `Vertex.V4` | No (`x = -1/4`) |
| $V_5$ | Eq. (18c): $(-\frac{1}{4}, -\frac{1}{4}, \frac{1}{3}, \frac{1}{4})$ | Eq. (19c): $(0,1), \frac{1}{2}(\sqrt{3},-\omega^2), \frac{1}{2}(-\sqrt{3},-\omega^2)$ | Eq. (20e): $\lambda_1 - \frac{\lambda_2+\lambda_3}{4} + \frac{\lambda_4}{3} + \frac{\lambda_5}{4}$ | `Vertex.V5` | No (`x = -1/4`) |
| $V_6$ | Eq. (9c): $(0, -1, \frac{1}{3}, 1)$ | Eq. (10c): $(0,1),(0,1),(0,\omega)$ | Eq. (20f): $\lambda_1 - \lambda_3 + \frac{\lambda_4}{3} + \lambda_5$ | `Vertex.V6` | Yes (`x = 0`) |
| $V_7$ | Eq. (18d): $(-\frac{1}{4}, -\frac{1}{4}, \frac{1}{3}, -\frac{1}{4})$ | Eq. (19d): $(0,1), \frac{1}{2}(\sqrt{3},-\omega), \frac{1}{2}(-\sqrt{3},-\omega)$ | Eq. (20g): $\lambda_1 - \frac{\lambda_2+\lambda_3}{4} + \frac{\lambda_4}{3} - \frac{\lambda_5}{4}$ | `Vertex.V7` | No (`x = -1/4`) |
| $V_8$ | Eq. (9d): $(0, -1, \frac{1}{3}, -1)$ | Eq. (10d): $(0,1),(0,1),(0,\omega^2)$ | Eq. (20h): $\lambda_1 - \lambda_3 + \frac{\lambda_4}{3} - \lambda_5$ | `Vertex.V8` | Yes (`x = 0`) |

All eight evaluations are verified in `orbitCoords_vertexConfig`, `quarticTerm_vertexConfig`, and
`vertexConfig_isNeutral_iff`. Note that Eqs. (19a) and (19b) list $V_4$ before $V_3$, whereas
Eqs. (18a) and (18b) list $V_3$ before $V_4$; the Lean definitions follow the vertex names $V_1, \dots, V_8$.

## 5. Main theorems and special cases

| Paper claim / question | Paper reference | Lean theorem | Status / Notes |
|---|---|---|---|
| Question 1: quartic BFB ($V_4 \ge 0 \iff \forall i, \hat{\lambda}_i \ge 0$) | Abstract, Sec. 1 Q1, Sec. 3 item 1, Eqs. (20a)–(20h) | `Delta54.quarticTerm_nonneg_iff` | **Proved** (conjectured + numerically tested in paper) |
| Strict quartic BFB ($V_4 > 0$ for $H \ne 0 \iff \forall i, \hat{\lambda}_i > 0$) | Implicit in Sec. 1 after Eq. (8) | `Delta54.quarticTerm_pos_iff` | **Proved** |
| Full-potential BFB ($\exists c, \forall H, c \le V(H)$) | Sec. 1 ($\mu < 0$ assumption) + Sec. 3 item 1 | `Delta54.potentialIsStable_iff`, `potentialIsStable_iff_of_mu_neg`, `potentialIsStable_iff_of_mu_nonneg`, `exists_nonneg_lamHat_not_potentialIsStable` | **Proved.** Remark, not a correction: the paper defines BFB as $V_4 \ge 0$. For the full potential with $\mu < 0$, a vanishing $\hat{\lambda}_i$ gives the standard flat direction, so strict $\hat{\lambda}_i > 0$ is needed |
| Global minimum value $-\mu^2 / (4 \min_i \hat{\lambda}_i)$ | Sec. 1 after Eq. (8) | `Delta54.potential_global_min_isLeast` | **Proved** for $\mu < 0$ and $\forall v, \hat{\lambda}_v > 0$ |
| Questions 2 & 3: unique global minimum at $V_i$ when $\hat{\lambda}_i < \hat{\lambda}_j$ ($\forall j \ne i$) | Sec. 3 items 2–3 | `Delta54.global_min_orbit_eq_vertex`, `orbit_eq_vertexCoords_of_strict_min`, `vertex_condition_irredundant` | **Proved in the generic case** (a strictly smallest $\hat{\lambda}_i$). Ties between vertices are not treated. `vertex_condition_irredundant` shows each condition is independent of the others; realisability of each vertex as the unique global minimum is not stated as a separate theorem |
| $\Delta(54) \times CP$ ($\lambda_5 = 0$, 6 vertices $\tilde{V}_1, \dots, \tilde{V}_6$, $\tilde{\lambda}_1, \dots, \tilde{\lambda}_6$) | Sec. 4, Eqs. (22a)–(23c) | `CPVertex`, `lamTilde`, `quarticTerm_nonneg_iff_cp`, `quarticTerm_pos_iff_cp`, `potentialIsStable_iff_cp` | **Proved** *(minor paper typo at Sec. 4 item 3: mentions $\lambda_2, \dots, \lambda_5$ even though $\lambda_5 = 0$)* |
| $[U(1) \times U(1)] \rtimes S_3$ ($\lambda_3 = \lambda_5 = 0$) | Sec. 1 (citing Faro–Ivanov, Ref. [14]) | `quarticTerm_nonneg_iff_U1xU1_S3`, `quarticTerm_pos_iff_U1xU1_S3`, `potentialIsStable_iff_U1xU1_S3` | **Proved** (reduces to 4 conditions) |
| $\Sigma(36)$ ($\lambda_4 = \lambda_5 = 0$) | Sec. 1 (citing Yang–Ivanov, Ref. [15]) | `quarticTerm_nonneg_iff_Sigma36`, `quarticTerm_pos_iff_Sigma36`, `potentialIsStable_iff_Sigma36` | **Proved** (reduces to 4 conditions) |
| $U(3)$ ($\lambda_3 = \lambda_4 = \lambda_5 = 0$) | Sec. 1 | `quarticTerm_nonneg_iff_U3`, `quarticTerm_pos_iff_U3`, `potentialIsStable_iff_U3` | **Proved** (reduces to 2 conditions: $\lambda_1 \ge 0$ and $\lambda_1 - \lambda_2/4 \ge 0$) |

## 6. Notes on the proof method

1. The five orbit-space inequalities above are each proved as exact sum-of-squares identities
   over arbitrary complex components, with no gauge fixing or parametrisation.
2. **Explicit convex-combination certificate.** Each fixed-$x$ slice of Eq. (17) is a
   3-simplex interpolating linearly between $\{V_1, V_2, V_6, V_8\}$ at $x = 0$ and
   $\{V_4, V_3, V_5, V_7\}$ at $x = -1/4$. This gives an exact rational identity
   (`one_add_three_x_mul_lamHatFun`, `polytope_convex_coords`) writing $(1 + 3x)\hat{\lambda}$
   as a non-negative combination of $\hat{\lambda}_1, \dots, \hat{\lambda}_8$. That one identity
   yields weak BFB, strict BFB, the sharp bound `minLamHat * N² ≤ V₄`, full-potential
   stability, and uniqueness of the global minimum at a strictly minimal vertex.
3. **Convention for $\mu < 0$.** For the quartic term alone, the non-strict inequalities
   $\hat{\lambda}_i \ge 0$ are necessary and sufficient, which is the paper's statement. For the
   full potential $V = \mu N + V_4$ with $\mu < 0$, strict inequalities are needed because of the
   usual flat direction. This is the $V_4 \ge 0$ versus $V_4 > 0$ convention, not an error in
   the paper.
