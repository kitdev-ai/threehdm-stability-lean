# Notes on the $A_4$-Symmetric 3HDM BFB Conjecture (arXiv:2611.05475)

Reference: L. Lavoura and A. Milagre, *Complete set of bounded-from-below conditions for the
$A_4$-symmetric three-Higgs-doublet model*, [arXiv:2611.05475](https://arxiv.org/abs/2611.05475)
(3 November 2026).

## 1. What is already formalised and proved in `ThreeHDM/A4.lean`

All definitions and theorems in `ThreeHDM/A4.lean` compile with zero `sorry` and only the three
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Model and symmetries:** `A4.PotentialParameters` ($\mu, \Lambda_0, \dots, \Lambda_4$),
   `A4.S` ($S = A_{12}^2 + A_{23}^2 + A_{31}^2$), `A4.quarticTerm` (Eqs. (3a)–(3c)),
   equivalence with the $N^2$-factored orbit-space form (`quarticTerm_eq_invariants`, Eq. (4)),
   `StandardModel.GaugeGroupI` invariance, and invariance under the $A_4$ generators
   $\mathcal{T}_1, \mathcal{T}_2$ (Eqs. (1a)–(1b)).
2. **Conjecture statement:** `A4.LavouraMilagreConditions` (Eqs. (43a)–(47b)) and
   `A4.BFBConjecture : Prop` (`∀ par, (∀ H, 0 ≤ quarticTerm par H) ↔ LavouraMilagreConditions par`).
3. **Full Necessity Proof (`quarticTerm_nonneg_imp_lavouraMilagre`):**
   Every condition in Eqs. (43a)–(47b) is machine-checked directly from the explicit field
   configurations of Sections 2–3:
   - Neutral vertices $A, B, C, C'$ and circumference $D$ (Eqs. (43a)–(43d));
   - Charge-breaking vertex $\overline{A}$ (Eq. (43e));
   - $t$-paths 1, 2, and 3 (Eqs. (45), (46), (44), with $t$-path 2 derived cleanly from $t$-path 1
     via the $\Phi_1 \leftrightarrow \Phi_2$ swap `quarticTerm_swap12` that flips $\Lambda_4 \mapsto -\Lambda_4$);
   - $q$-paths (Eq. (47)), proved purely algebraically using an exact half-angle parameterization
     (`exists_unit_sq_eq`) of the unit circle without trigonometry.
4. **Exact $S_4$ Equivalence Theorem (`S4_lavouraMilagre_iff_ivanovVazao`):**
   At $\Lambda_4 = 0$ ($S_4$ symmetry), Section 5 of arXiv:2611.05475 writes:
   *"We have numerically checked that the two methods for guaranteeing BnessFB are in practice equivalent."*
   `S4_lavouraMilagre_iff_ivanovVazao` upgrades this to a complete machine-checked equivalence
   between Lavoura–Milagre's $\Lambda_4 = 0$ conditions (Eqs. (50)–(53)) and Ivanov–Vazão's
   $S_4$ conditions (Eqs. (54)–(56), JHEP 11 (2020) 104) for all $(\Lambda_0, \Lambda_1, \Lambda_2, \Lambda_3) \in \mathbb{R}^4$.
   Key algebraic insight: all denominators are strictly positive whenever their guard holds (in
   particular $\Lambda_0 + \Lambda_3 > 0$ follows from $\Lambda_0 + \Lambda_3/4 \ge 0$ and
   $\Lambda_3 > 0$), and the Ivanov–Vazão inequalities (54g)–(54h) follow from the rational
   conditions (55)–(56) via the exact sum-of-squares identities
   $$\frac{\Lambda_1 + 3\Lambda_2}{16} - \frac{\Lambda_1 \Lambda_2}{3\Lambda_1 + \Lambda_2}
     = \frac{3(\Lambda_1 - \Lambda_2)^2}{16(3\Lambda_1 + \Lambda_2)} \ge 0,
     \qquad
     \frac{\Lambda_3 + 3\Lambda_2}{16} - \frac{\Lambda_2 \Lambda_3}{\Lambda_2 + 3\Lambda_3}
     = \frac{3(\Lambda_3 - \Lambda_2)^2}{16(\Lambda_2 + 3\Lambda_3)} \ge 0.$$

## 2. Why $\Delta(54)$ closed directly while $A_4$ sufficiency is harder

In the $\Delta(54)$ model, the orbit space $\mathcal{O}_{\Delta(54)} \subset \mathbb{R}^4$ is
contained in a 4D **polytope** whose 8 vertices all lie in $\mathcal{O}_{\Delta(54)}$. Because a
linear functional $\hat{\lambda}$ on a set sandwiched between its vertices and their convex hull
attains its minimum at a vertex, sufficiency reduced to 5 algebraic inequalities (already linear in
the orbit coordinates) plus an explicit rational barycentric decomposition.

In the $A_4$ model, the orbit-space coordinates are
$$x = \frac{Q}{N^2}, \qquad x' = \frac{R}{N^2}, \qquad y + i z = \frac{A_{12}^2 + A_{23}^2 + A_{31}^2}{N^2},$$
and **the convex hull $\operatorname{conv}(\mathcal{O}_{A_4})$ is NOT a polytope**:

1. **Curved neutral boundary (circumference $D$):**
   Even on the neutral slice $x = x'$, the orbit space contains the circular arc
   $D(\alpha) = \frac{1}{4}(1, 1, \cos 2\alpha, \sin 2\alpha)$ (radius $1/4$ in the $(y, z)$-plane).
   Its support function is non-linear in the couplings: $\Sigma_D$ involves
   $R_\Lambda = \sqrt{(\Lambda_1 - \Lambda_2)^2 + \Lambda_4^2}$.
2. **Curved charge-breaking boundary ($t$-paths and $q$-paths):**
   The three $t$-paths lie on the slice $x = 1/3$ with $x' = (3u^2 + 1)/12$ and trace parabolic
   curves in $(x', y, z)$ connecting the neutral vertices $B, C, C'$ through the charge-breaking
   vertices $\overline{C}, \overline{C'}, \overline{B}$. Their support functions are rational
   quadratic expressions in $(\Lambda_1, \Lambda_2, \Lambda_4)$ (Eqs. (44)–(46)). Similarly, the
   $q$-paths trace a 1-parameter family (indexed by $\alpha$) of parabolas connecting $A$ to $D(\alpha)$
   through $\overline{D}(\alpha)$, giving the rational inequality (47).
3. **No finite vertex set:**
   Because the extreme points of $\operatorname{conv}(\mathcal{O}_{A_4})$ contain continuous
   curves ($D$, the three $t$-path arcs, and the $q$-path surface), sufficiency cannot be proved by
   a single coupling-independent convex combination of finitely many vertices.

## 3. Concrete proof strategy for $A_4$ sufficiency

To prove (or refute) the sufficiency half of `A4.BFBConjecture` in Lean:

### Step 1: Dual (supporting-hyperplane) reformulation of $\operatorname{conv}(\mathcal{O}_{A_4})$
The conjecture `A4.BFBConjecture` is equivalent to the geometric claim:
$$\mathcal{O}_{A_4} \subseteq \operatorname{conv}\Big( \{A, B, C, C', \overline{A}\} \cup D \cup \bigcup_{j=1}^3 \text{$t$-path}_j \cup \bigcup_{\alpha} \text{$q$-path}_\alpha \Big).$$
Equivalently, every orbit point $(x, x', y, z) \in \mathcal{O}_{A_4}$ satisfies **every**
supporting hyperplane inequality of that convex hull (parameterized by the active regimes of
Eqs. (43)–(47)).

### Step 2: Start with the neutral slice ($x = x'$) — already known (Buskin–Ivanov 2021)
On the neutral slice ($R = Q$, i.e. $\Phi_k = (0, z_k)$ with $z_k = r_k e^{i\theta_k}$):
- $A_{kl} = r_k r_l e^{i(\theta_l - \theta_k)}$, so $y + i z$ depends only on
  $(r_1^2, r_2^2, r_3^2)$ on the simplex and phase differences $\alpha = \theta_2 - \theta_1$,
  $\beta = \theta_3 - \theta_2$, $\gamma = \theta_1 - \theta_3$ with $\alpha + \beta + \gamma = 0$.
- The exact neutral BFB conditions are (43a)–(43d) (Buskin & Ivanov, J. Phys. A 54 (2021) 325401).
- Proving the neutral slice first in Lean is a natural self-contained milestone: it requires
  showing that for all $r_1, r_2, r_3 \ge 0$ and $\theta_1, \theta_2, \theta_3$, the quartic form
  in $(r_1^2, r_2^2, r_3^2)$ is copositive whenever (43a)–(43d) hold, which reduces to 3-variable
  copositivity (Ping–Li / Cottle–Habetler–Lemke) plus phase minimization of
  $a \cos 2\alpha + b \cos 2\beta + c \cos 2(\alpha+\beta)$.

### Step 3: Decompose the full 4D orbit space via $(x, x')$-slices or sum-of-squares (SOS)
For the full charge-breaking case, two complementary approaches are viable:

1. **Exact slice geometry / conic bounds on $(x, x', y, z)$:**
   - First, we already have the universal 3HDM bounds from `ThreeHDM/Basic.lean`:
     $$0 \le x' \le x \le \frac{1}{3}, \qquad x - x' \le \frac{1}{4}.$$
   - Next, bound $(y, z)$ for a given $(x, x')$! Notice trivially $|y + iz| = |A_{12}^2 + A_{23}^2 + A_{31}^2|/N^2 \le (|A_{12}|^2 + |A_{23}|^2 + |A_{31}|^2)/N^2 = x'$ (triangle inequality!), which already gives the cone $y^2 + z^2 \le (x')^2$.
   - However, $y^2 + z^2 \le (x')^2$ is **not sharp** near $x = 1/3$ (at $C, C'$ we have $x' = 1/3$ and $y + iz = \frac{1}{6}(-1 \pm i\sqrt{3})$, which has modulus $1/3$, while on the $t$-paths $y$ and $z$ are tightly coupled to $x'$ because the three complex numbers $A_{12}, A_{23}, A_{31}$ are inner products of three vectors in $\mathbb{C}^2$, so the $3 \times 3$ Gram matrix $G_{kl} = A_{kl}$ has **rank $\le 2$**, hence $\det G = 0$!).
   - **Crucial algebraic obstacle:** The rank-$\le 2$ constraint $\det(A_{kl}) = 0$ is
     $$A_{11} A_{22} A_{33} + 2\Re(A_{12} A_{23} A_{31}) = A_{11}|A_{23}|^2 + A_{22}|A_{31}|^2 + A_{33}|A_{12}|^2,$$
     which couples the *phases* of $A_{12}, A_{23}, A_{31}$ (through $\arg(A_{12} A_{23} A_{31})$)
     to their *moduli* and to $A_{kk}$. This rank-2 determinant constraint is what carves out the
     $t$-path and $q$-path boundaries and prevents $(y, z)$ from filling the full disk of radius $x'$.

2. **Parameter-regime SOS / copositivity certificates (recommended next step):**
   - Because $V_4$ is a quartic polynomial in the 12 real components of $(\Phi_1, \Phi_2, \Phi_3)$
     (or, after $SU(2) \times U(1)$ gauge fixing, in 8 real coordinates with $\Phi_1 = (0, r_1)$),
     any *particular* extreme ray of the feasible coupling cone defined by (43)–(47) can be tested
     for a sum-of-squares (SOS) decomposition $V_4(\Phi) = \sum_m p_m(\Phi)^2$ (or rational SOS
     multiplier $M(\Phi) V_4(\Phi) = \sum_m p_m(\Phi)^2$) using a numerical SDP solver (e.g.
     CVXPY/SCS/MOSEK) followed by exact rational rounding.
   - Because Eqs. (43)–(47) are piecewise algebraic, the boundary of the feasible coupling cone
     consists of finitely many smooth algebraic strata (one per active condition among (43a)–(47b)).
     If every extreme ray of the dual cone (equivalently, every boundary stratum of (43)–(47))
     admits a parametric SOS certificate in $(\Lambda_1, \dots, \Lambda_4)$, then Lean only needs to
     verify those parametric polynomial identities via `ring` + `positivity`, just as in `Delta54.lean`.
   - Conversely, if numerical SDP relaxation fails to certify positivity at some boundary point
     satisfying (43)–(47) (for instance, near the intersection of a $t$-path stratum and a
     $q$-path stratum where $\Lambda_4 \ne 0$), a targeted numerical minimization around that
     point could reveal a **counterexample** to the conjecture — something random uniform sampling
     on $S^4$ (as in arXiv:2611.05475) can easily miss if the violating pocket has small measure.

## 4. Recommended next milestones for $A_4$

1. **Formalise Buskin–Ivanov (2021) neutral-slice sufficiency** (`IsNeutral H → (43a–d) → 0 ≤ V₄`).
2. **Formalise Ivanov–Vazão (2020) $S_4$ sufficiency** (`Λ₄ = 0 → IvanovVazaoS4Conditions → ∀ H, 0 ≤ V₄`),
   which combined with our already-proved `S4_lavouraMilagre_iff_ivanovVazao` immediately proves the
   entire $\Lambda_4 = 0$ slice of `A4.BFBConjecture`!
3. **Run an SDP / SOS + adversarial boundary search on the $\Lambda_4 \ne 0$ strata** of
   Eqs. (43)–(47) to either extract parametric SOS certificates for Lean or find a counterexample
   near the curved boundary intersections.
