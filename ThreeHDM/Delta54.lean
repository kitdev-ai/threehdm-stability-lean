/-
Copyright (c) 2026 The authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ThreeHDM.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Bounds.Defs

/-!
# Vacuum Stability of the Δ(54)-Symmetric Three-Higgs-Doublet Model

This module gives a machine-checked proof of the bounded-from-below (BFB) conditions of
Jurčiukonis and Lavoura (Phys. Lett. B 880 (2026) 140760, arXiv:2605.07651) for the
`Δ(54)`-symmetric three-Higgs-doublet model (3HDM). It is an independent confirmation: the
published paper (footnote 8 and acknowledgements) credits an earlier Lean 4 proof of the same
result by J. A. Ibarra. Contents:

1. **Quartic BFB (main conjecture, `quarticTerm_nonneg_iff`)**:
   `(∀ H, 0 ≤ quarticTerm par H) ↔ ∀ v : Vertex, 0 ≤ lamHat par v`.
2. **Strict quartic BFB (`quarticTerm_pos_iff`)**:
   `(∀ H, H ≠ 0 → 0 < quarticTerm par H) ↔ ∀ v : Vertex, 0 < lamHat par v`.
3. **Full-potential stability (`potentialIsStable_iff`)**:
   `PotentialIsStable par ↔ (∀ v : Vertex, 0 ≤ lamHat par v) ∧ (par.μ < 0 → ∀ v : Vertex, 0 < lamHat par v)`.
   For `μ < 0` this is the standard flat-direction remark: if some `lamHat` vanishes, `V₄`
   vanishes along a ray and `μ N` runs to `-∞` along it
   (`exists_nonneg_lamHat_not_potentialIsStable`), so strict positivity is needed for the full
   potential (`potentialIsStable_iff_of_mu_neg`). The paper defines BFB as `V₄ ≥ 0`, which is
   item 1, so this does not contradict it.
4. **Global minimum value & unique vertex selection (`potential_global_min_isLeast`,
   `global_min_orbit_eq_vertex`)**: Questions 2 and 3 of arXiv:2605.07651 in the generic case
   (a strictly smallest `lamHat`); ties between vertices are not treated.
5. **Irredundancy (`vertex_condition_irredundant`)**: none of the eight conditions `0 ≤ lamHat par v`
   is implied by the other seven.
6. **Special-case corollaries**: `Δ(54) × CP` (`λ₅ = 0`), `[U(1) × U(1)] ⋊ S₃` (`λ₃ = λ₅ = 0`),
   `Σ(36)` (`λ₄ = λ₅ = 0`), and `U(3)` (`λ₃ = λ₄ = λ₅ = 0`).

## Proof Method

The four orbit-space coordinates `(x, y, q, t)` of any nonzero field configuration satisfy the six
linear inequalities of Eq. (17), cutting out a 4-dimensional polytope with eight vertices
`V₁, …, V₈`, all realized by explicit doublet configurations (Eqs. (10a)–(10d) and (19a)–(19d)).
Because every slice at fixed `x ∈ [-1/4, 0]` is a 3-simplex interpolating linearly between the
neutral tetrahedron `{V₁, V₂, V₆, V₈}` (`x = 0`) and the charge-breaking tetrahedron
`{V₄, V₃, V₅, V₇}` (`x = -1/4`), every point `(x, y, q, t)` of the polytope admits an explicit
closed-form rational convex combination with common denominator `1 + 3x ≥ 1/4 > 0`:
`(1 + 3x) · λ̂(x, y, q, t) = ∑ v, polytopeWeight x y q t v · lamHat par v`.
This single algebraic identity establishes weak BFB, strict BFB, the sharp lower bound
`minLamHat · N² ≤ V₄`, full-potential stability, and uniqueness of the global minimum at a vertex.
-/

@[expose] public section

namespace ThreeHiggsDoublet
namespace Delta54

open StandardModel InnerProductSpace

/-! ## A. The Δ(54) invariant `P` and symmetry actions -/

/-- The complex `Δ(54)`-invariant quartic polynomial
`P = A₁₂ A₁₃ + A₂₁ A₂₃ + A₃₁ A₃₂` (Eq. (4c) of arXiv:2605.07651). -/
noncomputable def P (H : ThreeHiggsDoublet) : ℂ :=
  H.A 0 1 * H.A 0 2 + H.A 1 0 * H.A 1 2 + H.A 2 0 * H.A 2 1

@[simp] lemma zero_P : P 0 = 0 := by simp [P]

@[simp] lemma gaugeGroupI_smul_P (g : StandardModel.GaugeGroupI) (H : ThreeHiggsDoublet) :
    P (g • H) = P H := by
  simp [P]

lemma smul_P (r : ℝ) (H : ThreeHiggsDoublet) : P (r • H) = (r : ℂ) ^ 4 * P H := by
  simp only [P, smul_A]
  ring

/-- Generator 1 of `Δ(54)`: cyclic permutation `Φ₁ → Φ₂ → Φ₃ → Φ₁` (Eq. (3a)). -/
def cyclicShift (H : ThreeHiggsDoublet) : ThreeHiggsDoublet :=
  ⟨H.Φ2, H.Φ3, H.Φ1⟩

/-- Generator 2 of `Δ(54)`: phase rotation `Φ₂ → ω Φ₂`, `Φ₃ → ω² Φ₃` (Eq. (3b)). -/
noncomputable def phaseShift (H : ThreeHiggsDoublet) : ThreeHiggsDoublet :=
  ⟨H.Φ1, omega • H.Φ2, (omega ^ 2) • H.Φ3⟩

/-- Automatic `Δ(54)` enhancement from Footnote 1: `Φ₂ ↔ Φ₃`. -/
def swap23 (H : ThreeHiggsDoublet) : ThreeHiggsDoublet :=
  ⟨H.Φ1, H.Φ3, H.Φ2⟩

/-- Standard `CP` conjugation acting componentwise by complex conjugation on each doublet. -/
noncomputable def cpConj (H : ThreeHiggsDoublet) : ThreeHiggsDoublet :=
  ⟨WithLp.toLp 2 (fun i => starRingEnd ℂ (H.Φ1 i)),
   WithLp.toLp 2 (fun i => starRingEnd ℂ (H.Φ2 i)),
   WithLp.toLp 2 (fun i => starRingEnd ℂ (H.Φ3 i))⟩

lemma N_cyclicShift (H : ThreeHiggsDoublet) : (cyclicShift H).N = H.N := by
  simp only [N, cyclicShift]; ring

lemma Q_cyclicShift (H : ThreeHiggsDoublet) : (cyclicShift H).Q = H.Q := by
  simp only [Q, cyclicShift]; ring

lemma R_cyclicShift (H : ThreeHiggsDoublet) : (cyclicShift H).R = H.R := by
  simp only [R, A, cyclicShift, doublet_zero, doublet_one, doublet_two]
  have h1 : Complex.normSq ⟪H.Φ3, H.Φ1⟫_ℂ = Complex.normSq ⟪H.Φ1, H.Φ3⟫_ℂ := by
    rw [← inner_conj_symm H.Φ1 H.Φ3, Complex.normSq_conj]
  have h2 : Complex.normSq ⟪H.Φ2, H.Φ1⟫_ℂ = Complex.normSq ⟪H.Φ1, H.Φ2⟫_ℂ := by
    rw [← inner_conj_symm H.Φ1 H.Φ2, Complex.normSq_conj]
  rw [h1, h2]; ring

lemma P_cyclicShift (H : ThreeHiggsDoublet) : P (cyclicShift H) = P H := by
  simp only [P, A, cyclicShift, doublet_zero, doublet_one, doublet_two]
  ring

private lemma norm_sq_csmul_omega (c : ℂ) (hc : Complex.normSq c = 1) (φ : HiggsVec) :
    ‖c • φ‖ ^ 2 = ‖φ‖ ^ 2 := by
  rw [norm_smul, mul_pow, ← Complex.normSq_eq_norm_sq, hc, one_mul]

lemma N_phaseShift (H : ThreeHiggsDoublet) : (phaseShift H).N = H.N := by
  have hw2 : Complex.normSq (omega ^ 2) = 1 := by
    rw [map_pow, normSq_omega, one_pow]
  simp only [N, phaseShift, norm_sq_csmul_omega omega normSq_omega,
    norm_sq_csmul_omega (omega ^ 2) hw2]

lemma Q_phaseShift (H : ThreeHiggsDoublet) : (phaseShift H).Q = H.Q := by
  have hw2 : Complex.normSq (omega ^ 2) = 1 := by
    rw [map_pow, normSq_omega, one_pow]
  simp only [Q, phaseShift, norm_sq_csmul_omega omega normSq_omega,
    norm_sq_csmul_omega (omega ^ 2) hw2]

lemma R_phaseShift (H : ThreeHiggsDoublet) : (phaseShift H).R = H.R := by
  have hw2 : Complex.normSq (omega ^ 2) = 1 := by
    rw [map_pow, normSq_omega, one_pow]
  have hw_conj : Complex.normSq (starRingEnd ℂ omega) = 1 := by
    rw [Complex.normSq_conj, normSq_omega]
  simp only [R, A, phaseShift, doublet_zero, doublet_one, doublet_two,
    inner_smul_left, inner_smul_right, map_mul, normSq_omega, hw2, hw_conj, one_mul]

lemma P_phaseShift (H : ThreeHiggsDoublet) : P (phaseShift H) = P H := by
  simp only [P, A, phaseShift, doublet_zero, doublet_one, doublet_two,
    inner_smul_left, inner_smul_right, map_pow, ← omega_sq_eq_conj]
  have hc : omega ^ 3 = 1 := omega_cube
  linear_combination
    (⟪H.Φ1, H.Φ2⟫_ℂ * ⟪H.Φ1, H.Φ3⟫_ℂ) * hc
    + (⟪H.Φ2, H.Φ1⟫_ℂ * ⟪H.Φ2, H.Φ3⟫_ℂ * (omega ^ 3 + 1)) * hc
    + (⟪H.Φ3, H.Φ1⟫_ℂ * ⟪H.Φ3, H.Φ2⟫_ℂ * (omega ^ 6 + omega ^ 3 + 1)) * hc

lemma N_swap23 (H : ThreeHiggsDoublet) : (swap23 H).N = H.N := by
  simp only [N, swap23]; ring

lemma Q_swap23 (H : ThreeHiggsDoublet) : (swap23 H).Q = H.Q := by
  simp only [Q, swap23]; ring

lemma R_swap23 (H : ThreeHiggsDoublet) : (swap23 H).R = H.R := by
  simp only [R, A, swap23, doublet_zero, doublet_one, doublet_two]
  have h1 : Complex.normSq ⟪H.Φ3, H.Φ2⟫_ℂ = Complex.normSq ⟪H.Φ2, H.Φ3⟫_ℂ := by
    rw [← inner_conj_symm H.Φ2 H.Φ3, Complex.normSq_conj]
  rw [h1]; ring

lemma P_swap23 (H : ThreeHiggsDoublet) : P (swap23 H) = P H := by
  simp only [P, A, swap23, doublet_zero, doublet_one, doublet_two]
  ring

private lemma cpConj_inner (φ ψ : HiggsVec) :
    ⟪(WithLp.toLp 2 (fun i => starRingEnd ℂ (φ i)) : HiggsVec),
     (WithLp.toLp 2 (fun i => starRingEnd ℂ (ψ i)) : HiggsVec)⟫_ℂ =
      starRingEnd ℂ ⟪φ, ψ⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]

private lemma cpConj_norm_sq (φ : HiggsVec) :
    ‖(WithLp.toLp 2 (fun i => starRingEnd ℂ (φ i)) : HiggsVec)‖ ^ 2 = ‖φ‖ ^ 2 := by
  rw [norm_sq_higgsVec, norm_sq_higgsVec]
  simp

lemma N_cpConj (H : ThreeHiggsDoublet) : (cpConj H).N = H.N := by
  simp only [N, cpConj, cpConj_norm_sq]

lemma Q_cpConj (H : ThreeHiggsDoublet) : (cpConj H).Q = H.Q := by
  simp only [Q, cpConj, cpConj_norm_sq]

lemma R_cpConj (H : ThreeHiggsDoublet) : (cpConj H).R = H.R := by
  simp only [R, A, cpConj, doublet_zero, doublet_one, doublet_two, cpConj_inner,
    Complex.normSq_conj]

lemma P_cpConj (H : ThreeHiggsDoublet) : P (cpConj H) = starRingEnd ℂ (P H) := by
  simp only [P, A, cpConj, doublet_zero, doublet_one, doublet_two, cpConj_inner,
    map_add, map_mul]

/-! ## B. The Δ(54)-invariant scalar potential -/

/-- The parameters `(μ, λ₁, λ₂, λ₃, λ₄, λ₅)` of the most general renormalizable
`Δ(54)`-invariant 3HDM scalar potential (Eqs. (5a)–(5b) of arXiv:2605.07651). -/
structure PotentialParameters where
  /-- Quadratic mass-squared coefficient `μ` in `V₂ = μ N`. -/
  μ : ℝ
  /-- Quartic coupling `λ₁` multiplying `N²`. -/
  lam1 : ℝ
  /-- Quartic coupling `λ₂` multiplying `R - Q`. -/
  lam2 : ℝ
  /-- Quartic coupling `λ₃` multiplying `2 (Re P - R)`. -/
  lam3 : ℝ
  /-- Quartic coupling `λ₄` multiplying `Q`. -/
  lam4 : ℝ
  /-- CP-violating quartic coupling `λ₅` multiplying `2 √3 Im P`. -/
  lam5 : ℝ

/-- The quadratic term `V₂ = μ N` (Eq. (5a) of arXiv:2605.07651). -/
noncomputable def massTerm (par : PotentialParameters) (H : ThreeHiggsDoublet) : ℝ :=
  par.μ * H.N

/-- The quartic term
`V₄ = λ₁ N² + λ₂ (R - Q) + 2 λ₃ (Re P - R) + λ₄ Q + 2 √3 λ₅ Im P`
(Eq. (5b) of arXiv:2605.07651). -/
noncomputable def quarticTerm (par : PotentialParameters) (H : ThreeHiggsDoublet) : ℝ :=
  par.lam1 * H.N ^ 2 + par.lam2 * (H.R - H.Q) + 2 * par.lam3 * ((P H).re - H.R) +
    par.lam4 * H.Q + 2 * Real.sqrt 3 * par.lam5 * (P H).im

/-- The full `Δ(54)`-invariant scalar potential `V = V₂ + V₄` (Eq. (8) of arXiv:2605.07651). -/
noncomputable def potential (par : PotentialParameters) (H : ThreeHiggsDoublet) : ℝ :=
  massTerm par H + quarticTerm par H

/-- Boundedness from below of the full scalar potential `V = V₂ + V₄`, matching Physlib's
`TwoHiggsDoublet.PotentialIsStable`. -/
def PotentialIsStable (par : PotentialParameters) : Prop :=
  ∃ c : ℝ, ∀ H : ThreeHiggsDoublet, c ≤ potential par H

@[simp] lemma massTerm_zero (par : PotentialParameters) : massTerm par 0 = 0 := by
  simp [massTerm]

@[simp] lemma quarticTerm_zero (par : PotentialParameters) : quarticTerm par 0 = 0 := by
  simp [quarticTerm]

@[simp] lemma potential_zero (par : PotentialParameters) : potential par 0 = 0 := by
  simp [potential]

@[simp] lemma gaugeGroupI_smul_massTerm (g : StandardModel.GaugeGroupI)
    (par : PotentialParameters) (H : ThreeHiggsDoublet) :
    massTerm par (g • H) = massTerm par H := by
  simp [massTerm]

@[simp] lemma gaugeGroupI_smul_quarticTerm (g : StandardModel.GaugeGroupI)
    (par : PotentialParameters) (H : ThreeHiggsDoublet) :
    quarticTerm par (g • H) = quarticTerm par H := by
  simp [quarticTerm]

@[simp] lemma gaugeGroupI_smul_potential (g : StandardModel.GaugeGroupI)
    (par : PotentialParameters) (H : ThreeHiggsDoublet) :
    potential par (g • H) = potential par H := by
  simp [potential]

lemma smul_massTerm (r : ℝ) (par : PotentialParameters) (H : ThreeHiggsDoublet) :
    massTerm par (r • H) = r ^ 2 * massTerm par H := by
  simp only [massTerm, smul_N]; ring

lemma smul_quarticTerm (r : ℝ) (par : PotentialParameters) (H : ThreeHiggsDoublet) :
    quarticTerm par (r • H) = r ^ 4 * quarticTerm par H := by
  simp only [quarticTerm, smul_N, smul_Q, smul_R, smul_P]
  have hr : ((r : ℂ) ^ 4 * P H).re = r ^ 4 * (P H).re := by
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have hi : ((r : ℂ) ^ 4 * P H).im = r ^ 4 * (P H).im := by
    rw [← Complex.ofReal_pow, Complex.im_ofReal_mul]
  rw [hr, hi]; ring

lemma smul_potential (r : ℝ) (par : PotentialParameters) (H : ThreeHiggsDoublet) :
    potential par (r • H) = r ^ 2 * massTerm par H + r ^ 4 * quarticTerm par H := by
  rw [potential, smul_massTerm, smul_quarticTerm]

lemma potential_cyclicShift (par : PotentialParameters) (H : ThreeHiggsDoublet) :
    potential par (cyclicShift H) = potential par H := by
  simp [potential, massTerm, quarticTerm, N_cyclicShift, Q_cyclicShift, R_cyclicShift,
    P_cyclicShift]

lemma potential_phaseShift (par : PotentialParameters) (H : ThreeHiggsDoublet) :
    potential par (phaseShift H) = potential par H := by
  simp [potential, massTerm, quarticTerm, N_phaseShift, Q_phaseShift, R_phaseShift,
    P_phaseShift]

lemma potential_swap23 (par : PotentialParameters) (H : ThreeHiggsDoublet) :
    potential par (swap23 H) = potential par H := by
  simp [potential, massTerm, quarticTerm, N_swap23, Q_swap23, R_swap23, P_swap23]

lemma potential_cpConj_of_lam5_zero (par : PotentialParameters) (h5 : par.lam5 = 0)
    (H : ThreeHiggsDoublet) :
    potential par (cpConj H) = potential par H := by
  simp [potential, massTerm, quarticTerm, h5, N_cpConj, Q_cpConj, R_cpConj, P_cpConj]

/-! ## C. Orbit-space coordinates `(x, y, q, t)` and `λ̂` -/

/-- Orbit-space coordinate `x = (R - Q) / N²` (Eq. (6) of arXiv:2605.07651). -/
noncomputable def orbitX (H : ThreeHiggsDoublet) : ℝ := (H.R - H.Q) / H.N ^ 2

/-- Orbit-space coordinate `y = 2 (Re P - R) / N²` (Eq. (6) of arXiv:2605.07651). -/
noncomputable def orbitY (H : ThreeHiggsDoublet) : ℝ := 2 * ((P H).re - H.R) / H.N ^ 2

/-- Orbit-space coordinate `q = Q / N²` (Eq. (6) of arXiv:2605.07651). -/
noncomputable def orbitQ (H : ThreeHiggsDoublet) : ℝ := H.Q / H.N ^ 2

/-- Orbit-space coordinate `t = 2 √3 Im P / N²` (Eq. (6) of arXiv:2605.07651). -/
noncomputable def orbitT (H : ThreeHiggsDoublet) : ℝ := 2 * Real.sqrt 3 * (P H).im / H.N ^ 2

/-- The linear functional `λ̂(x, y, q, t) = λ₁ + λ₂ x + λ₃ y + λ₄ q + λ₅ t`
(Eq. (7) of arXiv:2605.07651). -/
noncomputable def lamHatFun (par : PotentialParameters) (x y q t : ℝ) : ℝ :=
  par.lam1 + par.lam2 * x + par.lam3 * y + par.lam4 * q + par.lam5 * t

lemma quarticTerm_eq_N_sq_mul_lamHat (par : PotentialParameters) {H : ThreeHiggsDoublet}
    (hH : H ≠ 0) :
    quarticTerm par H = H.N ^ 2 * lamHatFun par (orbitX H) (orbitY H) (orbitQ H) (orbitT H) := by
  have hN : H.N ≠ 0 := (N_pos_of_ne_zero hH).ne'
  unfold quarticTerm lamHatFun orbitX orbitY orbitQ orbitT
  field_simp

lemma potential_eq_mu_N_add_lamHat (par : PotentialParameters) {H : ThreeHiggsDoublet}
    (hH : H ≠ 0) :
    potential par H =
      par.μ * H.N + lamHatFun par (orbitX H) (orbitY H) (orbitQ H) (orbitT H) * H.N ^ 2 := by
  rw [potential, massTerm, quarticTerm_eq_N_sq_mul_lamHat par hH]
  ring

/-! ## D. Δ(54) orbit-space inequalities and the 4D polytope (Eq. (17)) -/

/-- `R + 2 Re P = |A₁₂ + A₂₃ + A₃₁|² ≥ 0` (Eq. (13) of arXiv:2605.07651). -/
theorem R_add_two_reP_nonneg (H : ThreeHiggsDoublet) : 0 ≤ H.R + 2 * (P H).re := by
  have h : H.R + 2 * (P H).re = Complex.normSq (H.A 0 1 + H.A 1 2 + H.A 2 0) := by
    have h10 : H.A 1 0 = starRingEnd ℂ (H.A 0 1) := (H.A_conj_symm 0 1).symm
    have h21 : H.A 2 1 = starRingEnd ℂ (H.A 1 2) := (H.A_conj_symm 1 2).symm
    have h02 : H.A 0 2 = starRingEnd ℂ (H.A 2 0) := (H.A_conj_symm 2 0).symm
    simp only [R, P, h10, h21, h02, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [h]
  exact Complex.normSq_nonneg _

/-- Generalized form of Eqs. (14a)–(14b): `0 ≤ R - Re P - s Im P` for any real `s` with `s² = 3`.
Setting `s = √3` gives `|A₁₂ + ω A₂₃ + ω² A₃₁|² ≥ 0` (Eq. (14a)); setting `s = -√3` gives
`|A₁₂ + ω² A₂₃ + ω A₃₁|² ≥ 0` (Eq. (14b)). -/
theorem R_sub_reP_sub_nonneg (H : ThreeHiggsDoublet) (s : ℝ) (hs : s ^ 2 = 3) :
    0 ≤ H.R - (P H).re - s * (P H).im := by
  have h10 : H.A 1 0 = starRingEnd ℂ (H.A 0 1) := (H.A_conj_symm 0 1).symm
  have h21 : H.A 2 1 = starRingEnd ℂ (H.A 1 2) := (H.A_conj_symm 1 2).symm
  have h02 : H.A 0 2 = starRingEnd ℂ (H.A 2 0) := (H.A_conj_symm 2 0).symm
  let u := (H.A 0 1).re - (H.A 1 2).re / 2 - s * (H.A 1 2).im / 2
      - (H.A 2 0).re / 2 + s * (H.A 2 0).im / 2
  let v := (H.A 0 1).im - (H.A 1 2).im / 2 + s * (H.A 1 2).re / 2
      - (H.A 2 0).im / 2 - s * (H.A 2 0).re / 2
  have key : H.R - (P H).re - s * (P H).im =
      u ^ 2 + v ^ 2 -
      (((H.A 1 2).im - (H.A 2 0).im) ^ 2 + ((H.A 1 2).re - (H.A 2 0).re) ^ 2) / 4 *
        (s ^ 2 - 3) := by
    simp only [R, P, h10, h21, h02, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, u, v]
    ring
  rw [key, hs]
  have : 0 ≤ u ^ 2 + v ^ 2 := by positivity
  linarith

/-- Eq. (14a): `0 ≤ R - Re P - √3 Im P = |A₁₂ + ω A₂₃ + ω² A₃₁|²`. -/
theorem R_sub_reP_sub_sqrt3_imP_nonneg (H : ThreeHiggsDoublet) :
    0 ≤ H.R - (P H).re - Real.sqrt 3 * (P H).im :=
  R_sub_reP_sub_nonneg H (Real.sqrt 3) (Real.sq_sqrt (by norm_num))

/-- Eq. (14b): `0 ≤ R - Re P + √3 Im P = |A₁₂ + ω² A₂₃ + ω A₃₁|²`. -/
theorem R_sub_reP_add_sqrt3_imP_nonneg (H : ThreeHiggsDoublet) :
    0 ≤ H.R - (P H).re + Real.sqrt 3 * (P H).im := by
  have h := R_sub_reP_sub_nonneg H (-Real.sqrt 3) (by rw [neg_sq, Real.sq_sqrt (by norm_num)])
  linarith

/-- The 4-dimensional polytope defined by the six linear inequalities of Eq. (17) in
arXiv:2605.07651: `-1/4 ≤ x ≤ 0`, `3x + y + 3q ≥ 0`, `q ≤ 1/3`, and `y ≤ t ≤ -y`. -/
def InPolytope (x y q t : ℝ) : Prop :=
  -(1 / 4 : ℝ) ≤ x ∧ x ≤ 0 ∧ 0 ≤ 3 * x + y + 3 * q ∧ q ≤ 1 / 3 ∧ y ≤ t ∧ t ≤ -y

/-- Every nonzero field configuration has orbit-space coordinates inside the polytope (Eq. (17)). -/
theorem orbit_inPolytope {H : ThreeHiggsDoublet} (hH : H ≠ 0) :
    InPolytope (orbitX H) (orbitY H) (orbitQ H) (orbitT H) := by
  have hN2 : 0 < H.N ^ 2 := pow_pos (N_pos_of_ne_zero hH) 2
  unfold InPolytope orbitX orbitY orbitQ orbitT
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- -1/4 ≤ (R - Q) / N²
    rw [le_div_iff₀ hN2]
    linarith [H.four_Q_sub_R_le]
  · -- (R - Q) / N² ≤ 0
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [H.R_le_Q]) hN2.le
  · -- 0 ≤ 3x + y + 3q
    have hsum : 3 * ((H.R - H.Q) / H.N ^ 2) + 2 * ((P H).re - H.R) / H.N ^ 2 +
        3 * (H.Q / H.N ^ 2) = (H.R + 2 * (P H).re) / H.N ^ 2 := by ring
    rw [hsum]
    exact div_nonneg (R_add_two_reP_nonneg H) hN2.le
  · -- Q / N² ≤ 1/3
    rw [div_le_iff₀ hN2]
    linarith [H.three_Q_le]
  · -- y ≤ t
    rw [div_le_div_iff_of_pos_right hN2]
    linarith [R_sub_reP_add_sqrt3_imP_nonneg H]
  · -- t ≤ -y
    rw [← neg_div, div_le_div_iff_of_pos_right hN2]
    linarith [R_sub_reP_sub_sqrt3_imP_nonneg H]

/-! ## E. The eight vertices, explicit field configurations, and `λ̂₁, …, λ̂₈` -/

/-- The eight vertices `V₁, …, V₈` of the 4D polytope (Eqs. (9a)–(9d) and (18a)–(18d) of
arXiv:2605.07651). Vertices `V1, V2, V6, V8` are charge-conserving (neutral, `x = 0`);
vertices `V3, V4, V5, V7` are charge-breaking (`x = -1/4`). -/
inductive Vertex
  | V1 | V2 | V3 | V4 | V5 | V6 | V7 | V8
  deriving DecidableEq, Repr

instance : Nonempty Vertex := ⟨.V1⟩

instance : Fintype Vertex where
  elems := {.V1, .V2, .V3, .V4, .V5, .V6, .V7, .V8}
  complete v := by cases v <;> simp

/-- Orbit-space coordinates `(x, y, q, t)` of the eight vertices (Eqs. (9) and (18)). -/
noncomputable def vertexCoords : Vertex → ℝ × ℝ × ℝ × ℝ
  | .V1 => (0, 0, 0, 0)
  | .V2 => (0, 0, 1 / 3, 0)
  | .V3 => (-(1 / 4), 0, 1 / 3, 0)
  | .V4 => (-(1 / 4), 0, 1 / 4, 0)
  | .V5 => (-(1 / 4), -(1 / 4), 1 / 3, 1 / 4)
  | .V6 => (0, -1, 1 / 3, 1)
  | .V7 => (-(1 / 4), -(1 / 4), 1 / 3, -(1 / 4))
  | .V8 => (0, -1, 1 / 3, -1)

/-- The eight coupling combinations `λ̂₁, …, λ̂₈` of Eqs. (20a)–(20h) in arXiv:2605.07651. -/
noncomputable def lamHat (par : PotentialParameters) : Vertex → ℝ
  | .V1 => par.lam1
  | .V2 => par.lam1 + par.lam4 / 3
  | .V3 => par.lam1 - par.lam2 / 4 + par.lam4 / 3
  | .V4 => par.lam1 - par.lam2 / 4 + par.lam4 / 4
  | .V5 => par.lam1 - (par.lam2 + par.lam3) / 4 + par.lam4 / 3 + par.lam5 / 4
  | .V6 => par.lam1 - par.lam3 + par.lam4 / 3 + par.lam5
  | .V7 => par.lam1 - (par.lam2 + par.lam3) / 4 + par.lam4 / 3 - par.lam5 / 4
  | .V8 => par.lam1 - par.lam3 + par.lam4 / 3 - par.lam5

lemma lamHat_eq_lamHatFun (par : PotentialParameters) (v : Vertex) :
    lamHat par v =
      lamHatFun par (vertexCoords v).1 (vertexCoords v).2.1
        (vertexCoords v).2.2.1 (vertexCoords v).2.2.2 := by
  cases v <;> simp only [lamHat, lamHatFun, vertexCoords] <;> ring

/-- Explicit doublet configurations realizing the eight vertices (Eqs. (10a)–(10d) and
(19a)–(19d) of arXiv:2605.07651). -/
noncomputable def vertexConfig : Vertex → ThreeHiggsDoublet
  | .V1 => ⟨!₂[0, 1], !₂[0, 0], !₂[0, 0]⟩
  | .V2 => ⟨!₂[0, 1], !₂[0, 1], !₂[0, 1]⟩
  | .V3 => ⟨!₂[0, 1], !₂[(Real.sqrt 3 : ℂ) / 2, -(1 / 2)], !₂[-(Real.sqrt 3 : ℂ) / 2, -(1 / 2)]⟩
  | .V4 => ⟨!₂[0, 1], !₂[1, 0], !₂[0, 0]⟩
  | .V5 => ⟨!₂[0, 1], !₂[(Real.sqrt 3 : ℂ) / 2, -(omega ^ 2) / 2],
            !₂[-(Real.sqrt 3 : ℂ) / 2, -(omega ^ 2) / 2]⟩
  | .V6 => ⟨!₂[0, 1], !₂[0, 1], !₂[0, omega]⟩
  | .V7 => ⟨!₂[0, 1], !₂[(Real.sqrt 3 : ℂ) / 2, -omega / 2],
            !₂[-(Real.sqrt 3 : ℂ) / 2, -omega / 2]⟩
  | .V8 => ⟨!₂[0, 1], !₂[0, 1], !₂[0, omega ^ 2]⟩

private lemma norm_sq_vec2 (a b : ℂ) :
    ‖(!₂[a, b] : HiggsVec)‖ ^ 2 = a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 := by
  rw [norm_sq_higgsVec]
  rfl

private lemma inner_vec2 (a b c d : ℂ) :
    ⟪(!₂[a, b] : HiggsVec), (!₂[c, d] : HiggsVec)⟫_ℂ =
      starRingEnd ℂ a * c + starRingEnd ℂ b * d := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]
  ring

private lemma sq_sqrt_three : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma omega_sq_re : (omega ^ 2).re = -(1 / 2 : ℝ) := by
  rw [omega_sq_eq_conj]; simp [omega]

private lemma omega_sq_im : (omega ^ 2).im = -(Real.sqrt 3 / 2) := by
  rw [omega_sq_eq_conj]; simp [omega]

/-- Exact evaluation of `N` at each of the eight vertex configurations. -/
lemma N_vertexConfig (v : Vertex) :
    (vertexConfig v).N = match v with
      | .V1 => 1
      | .V4 => 2
      | _ => 3 := by
  cases v <;>
  · simp only [N, vertexConfig, norm_sq_vec2, Complex.zero_re, Complex.zero_im,
      Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im,
      omega_re, omega_im, omega_sq_re, omega_sq_im]
    nlinarith [sq_sqrt_three]

lemma vertexConfig_ne_zero (v : Vertex) : vertexConfig v ≠ 0 := by
  intro h
  have hN := congrArg ThreeHiggsDoublet.N h
  rw [zero_N, N_vertexConfig] at hN
  cases v <;> norm_num at hN

/-- Exact evaluation of `Q` at each of the eight vertex configurations. -/
lemma Q_vertexConfig (v : Vertex) :
    (vertexConfig v).Q = match v with
      | .V1 => 0
      | .V4 => 1
      | _ => 3 := by
  cases v <;>
  · simp only [Q, vertexConfig, norm_sq_vec2, Complex.zero_re, Complex.zero_im,
      Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im,
      omega_re, omega_im, omega_sq_re, omega_sq_im]
    nlinarith [sq_sqrt_three]

/-- Exact evaluation of `R` at each of the eight vertex configurations. -/
lemma R_vertexConfig (v : Vertex) :
    (vertexConfig v).R = match v with
      | .V1 => 0
      | .V2 => 3
      | .V3 => 3 / 4
      | .V4 => 0
      | .V5 => 3 / 4
      | .V6 => 3
      | .V7 => 3 / 4
      | .V8 => 3 := by
  cases v <;>
  · simp only [R, A, vertexConfig, doublet_zero, doublet_one, doublet_two, inner_vec2,
      Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
      omega_re, omega_im, omega_sq_re, omega_sq_im]
    nlinarith [sq_sqrt_three]

/-- Exact evaluation of `Re P` at each of the eight vertex configurations. -/
lemma reP_vertexConfig (v : Vertex) :
    (P (vertexConfig v)).re = match v with
      | .V1 => 0
      | .V2 => 3
      | .V3 => 3 / 4
      | .V4 => 0
      | .V5 => -(3 / 8)
      | .V6 => -(3 / 2)
      | .V7 => -(3 / 8)
      | .V8 => -(3 / 2) := by
  cases v <;>
  · simp only [P, A, vertexConfig, doublet_zero, doublet_one, doublet_two, inner_vec2,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
      omega_re, omega_im, omega_sq_re, omega_sq_im]
    nlinarith [sq_sqrt_three]

/-- Exact evaluation of `Im P` at each of the eight vertex configurations. -/
lemma imP_vertexConfig (v : Vertex) :
    (P (vertexConfig v)).im = match v with
      | .V1 => 0
      | .V2 => 0
      | .V3 => 0
      | .V4 => 0
      | .V5 => 3 * Real.sqrt 3 / 8
      | .V6 => 3 * Real.sqrt 3 / 2
      | .V7 => -(3 * Real.sqrt 3 / 8)
      | .V8 => -(3 * Real.sqrt 3 / 2) := by
  cases v <;>
  · simp only [P, A, vertexConfig, doublet_zero, doublet_one, doublet_two, inner_vec2,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
      omega_re, omega_im, omega_sq_re, omega_sq_im]
    nlinarith [sq_sqrt_three, Real.sqrt_nonneg 3]

/-- Every vertex configuration realizes the exact orbit-space coordinates of Eqs. (9) and (18). -/
theorem orbitCoords_vertexConfig (v : Vertex) :
    (orbitX (vertexConfig v), orbitY (vertexConfig v),
     orbitQ (vertexConfig v), orbitT (vertexConfig v)) = vertexCoords v := by
  cases v <;>
  · simp only [orbitX, orbitY, orbitQ, orbitT, vertexCoords,
      N_vertexConfig, Q_vertexConfig, R_vertexConfig, reP_vertexConfig, imP_vertexConfig,
      Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring, ?_⟩
    nlinarith [sq_sqrt_three]

/-- Evaluation of the quartic potential at each vertex configuration gives `N² · λ̂_v`. -/
theorem quarticTerm_vertexConfig (par : PotentialParameters) (v : Vertex) :
    quarticTerm par (vertexConfig v) = (vertexConfig v).N ^ 2 * lamHat par v := by
  rw [quarticTerm_eq_N_sq_mul_lamHat par (vertexConfig_ne_zero v)]
  have h := orbitCoords_vertexConfig v
  have hx : orbitX (vertexConfig v) = (vertexCoords v).1 := congrArg (·.1) h
  have hy : orbitY (vertexConfig v) = (vertexCoords v).2.1 := congrArg (·.2.1) h
  have hq : orbitQ (vertexConfig v) = (vertexCoords v).2.2.1 := congrArg (·.2.2.1) h
  have ht : orbitT (vertexConfig v) = (vertexCoords v).2.2.2 := congrArg (·.2.2.2) h
  rw [hx, hy, hq, ht, lamHat_eq_lamHatFun]

/-- Vertices `V1, V2, V6, V8` are charge-conserving (neutral); vertices `V3, V4, V5, V7` are
charge-breaking (Section 1–2 of arXiv:2605.07651). -/
lemma vertexConfig_isNeutral_iff (v : Vertex) :
    IsNeutral (vertexConfig v) ↔ v = .V1 ∨ v = .V2 ∨ v = .V6 ∨ v = .V8 := by
  cases v <;> simp only [IsNeutral, R_vertexConfig, Q_vertexConfig,
    reduceCtorEq, or_self, or_false, or_true, iff_false] <;>
    norm_num

/-! ## F. Exact rational convex-combination identity on the 4D polytope -/

/-- Unnormalized barycentric weights `w̃_v(x, y, q, t)` satisfying `∑ v, w̃_v = 1 + 3x` and
`(1 + 3x) · (x, y, q, t) = ∑ v, w̃_v · V_v`.
Each slice at fixed `x ∈ [-1/4, 0]` is a 3-simplex interpolating linearly between the
neutral tetrahedron `{V₁, V₂, V₆, V₈}` (`x = 0`) and the charge-breaking tetrahedron
`{V₄, V₃, V₅, V₇}` (`x = -1/4`). -/
noncomputable def polytopeWeight (x y q t : ℝ) : Vertex → ℝ
  | .V1 => (1 + 4 * x) * (1 - 3 * q)
  | .V2 => (1 + 4 * x) * (3 * x + y + 3 * q)
  | .V3 => (-4 * x) * (3 * x + y + 3 * q)
  | .V4 => (-4 * x) * (1 - 3 * q)
  | .V5 => (-4 * x) * (t - y) / 2
  | .V6 => (1 + 4 * x) * (t - y) / 2
  | .V7 => (-4 * x) * (-y - t) / 2
  | .V8 => (1 + 4 * x) * (-y - t) / 2

lemma one_add_three_x_pos {x y q t : ℝ} (h : InPolytope x y q t) : 0 < 1 + 3 * x := by
  linarith [h.1]

lemma polytopeWeight_nonneg {x y q t : ℝ} (h : InPolytope x y q t) (v : Vertex) :
    0 ≤ polytopeWeight x y q t v := by
  obtain ⟨hx4, hx0, hxyq, hq, hyt, hty⟩ := h
  have h1 : 0 ≤ 1 + 4 * x := by linarith
  have h2 : 0 ≤ -4 * x := by linarith
  have h3 : 0 ≤ 1 - 3 * q := by linarith
  have h4 : 0 ≤ t - y := by linarith
  have h5 : 0 ≤ -y - t := by linarith
  cases v <;> simp only [polytopeWeight] <;> positivity

private lemma sum_vertex_expand (f : Vertex → ℝ) :
    ∑ v : Vertex, f v =
      f .V1 + f .V2 + f .V3 + f .V4 + f .V5 + f .V6 + f .V7 + f .V8 := by
  have hfin : (Finset.univ : Finset Vertex) =
      {.V1, .V2, .V3, .V4, .V5, .V6, .V7, .V8} := rfl
  rw [hfin]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.sum_singleton, reduceCtorEq, or_self, not_false_eq_true]
  ring

lemma sum_polytopeWeight (x y q t : ℝ) :
    ∑ v : Vertex, polytopeWeight x y q t v = 1 + 3 * x := by
  rw [sum_vertex_expand]
  simp only [polytopeWeight]
  ring

/-- Exact polynomial identity decomposing `(1 + 3x) · λ̂(x, y, q, t)` as a nonnegative linear
combination of the eight vertex values `λ̂₁, …, λ̂₈`. -/
theorem one_add_three_x_mul_lamHatFun (par : PotentialParameters) (x y q t : ℝ) :
    (1 + 3 * x) * lamHatFun par x y q t =
      ∑ v : Vertex, polytopeWeight x y q t v * lamHat par v := by
  rw [sum_vertex_expand]
  simp only [lamHatFun, polytopeWeight, lamHat]
  ring

/-- Coordinate reconstruction identity: `(1 + 3x) · (x, y, q, t) = ∑ v, w̃_v · V_v`. -/
theorem polytope_convex_coords (x y q t : ℝ) :
    (1 + 3 * x) * x = ∑ v : Vertex, polytopeWeight x y q t v * (vertexCoords v).1 ∧
    (1 + 3 * x) * y = ∑ v : Vertex, polytopeWeight x y q t v * (vertexCoords v).2.1 ∧
    (1 + 3 * x) * q = ∑ v : Vertex, polytopeWeight x y q t v * (vertexCoords v).2.2.1 ∧
    (1 + 3 * x) * t = ∑ v : Vertex, polytopeWeight x y q t v * (vertexCoords v).2.2.2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [sum_vertex_expand]
    simp only [polytopeWeight, vertexCoords]
    ring

/-- Any lower bound `m ≤ lamHat par v` holding at all eight vertices holds everywhere on the
polytope. -/
theorem le_lamHatFun_of_vertices {par : PotentialParameters} {m x y q t : ℝ}
    (hP : InPolytope x y q t) (hm : ∀ v : Vertex, m ≤ lamHat par v) :
    m ≤ lamHatFun par x y q t := by
  have hs : 0 < 1 + 3 * x := one_add_three_x_pos hP
  have hle : (1 + 3 * x) * m ≤ (1 + 3 * x) * lamHatFun par x y q t := by
    rw [one_add_three_x_mul_lamHatFun, ← sum_polytopeWeight x y q t, Finset.sum_mul]
    exact Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (hm v) (polytopeWeight_nonneg hP v)
  exact le_of_mul_le_mul_left hle hs

/-- Any strict lower bound `m < lamHat par v` holding at all eight vertices holds strictly
everywhere on the polytope. -/
theorem lt_lamHatFun_of_vertices {par : PotentialParameters} {m x y q t : ℝ}
    (hP : InPolytope x y q t) (hm : ∀ v : Vertex, m < lamHat par v) :
    m < lamHatFun par x y q t := by
  have hs : 0 < 1 + 3 * x := one_add_three_x_pos hP
  have hlt : (1 + 3 * x) * m < (1 + 3 * x) * lamHatFun par x y q t := by
    rw [one_add_three_x_mul_lamHatFun, ← sum_polytopeWeight x y q t, Finset.sum_mul]
    have hne : ∃ v : Vertex, 0 < polytopeWeight x y q t v := by
      by_contra h
      push Not at h
      have hsum0 : ∑ v : Vertex, polytopeWeight x y q t v ≤ 0 :=
        Finset.sum_nonpos fun v _ => h v
      rw [sum_polytopeWeight] at hsum0
      linarith
    obtain ⟨v₀, hv₀⟩ := hne
    exact Finset.sum_lt_sum
      (fun v _ => mul_le_mul_of_nonneg_left (hm v).le (polytopeWeight_nonneg hP v))
      ⟨v₀, Finset.mem_univ v₀, mul_lt_mul_of_pos_left (hm v₀) hv₀⟩
  exact lt_of_mul_lt_mul_left hlt hs.le

/-- Uniqueness of a strict vertex minimizer on the polytope: if `lamHat par v < lamHat par w` for
all `w ≠ v`, then `v` is the unique point of the polytope where `lamHatFun` attains `lamHat par v`.
This proves the geometric core of Question 3 in arXiv:2605.07651. -/
theorem orbit_eq_vertexCoords_of_strict_min {par : PotentialParameters} {v : Vertex} {x y q t : ℝ}
    (hP : InPolytope x y q t)
    (hmin : ∀ w : Vertex, w ≠ v → lamHat par v < lamHat par w)
    (heq : lamHatFun par x y q t = lamHat par v) :
    (x, y, q, t) = vertexCoords v := by
  have hs : 0 < 1 + 3 * x := one_add_three_x_pos hP
  have hzero : ∑ w : Vertex, polytopeWeight x y q t w * (lamHat par w - lamHat par v) = 0 := by
    have h1 := one_add_three_x_mul_lamHatFun par x y q t
    rw [heq] at h1
    have h2 : ∑ w : Vertex, polytopeWeight x y q t w * lamHat par v =
        (1 + 3 * x) * lamHat par v := by
      rw [← Finset.sum_mul, sum_polytopeWeight]
    simp only [mul_sub, Finset.sum_sub_distrib, h2, ← h1, sub_self]
  have hterm_nn : ∀ w ∈ (Finset.univ : Finset Vertex),
      0 ≤ polytopeWeight x y q t w * (lamHat par w - lamHat par v) := by
    intro w _
    by_cases hw : w = v
    · subst hw; simp
    · exact mul_nonneg (polytopeWeight_nonneg hP w) (sub_nonneg.mpr (hmin w hw).le)
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hzero
  have hw_zero : ∀ w : Vertex, w ≠ v → polytopeWeight x y q t w = 0 := by
    intro w hw
    have hmul := hterm_zero w (Finset.mem_univ w)
    have hpos : 0 < lamHat par w - lamHat par v := sub_pos.mpr (hmin w hw)
    exact (mul_eq_zero.mp hmul).resolve_right hpos.ne'
  have hwv : polytopeWeight x y q t v = 1 + 3 * x := by
    have hsum := sum_polytopeWeight x y q t
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at hsum
    have herase : ∑ w ∈ Finset.univ.erase v, polytopeWeight x y q t w = 0 :=
      Finset.sum_eq_zero fun w hw => hw_zero w (Finset.ne_of_mem_erase hw)
    linarith
  have hsum_proj : ∀ f : Vertex → ℝ,
      ∑ w : Vertex, polytopeWeight x y q t w * f w = (1 + 3 * x) * f v := by
    intro f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), hwv]
    have herase : ∑ w ∈ Finset.univ.erase v, polytopeWeight x y q t w * f w = 0 :=
      Finset.sum_eq_zero fun w hw => by rw [hw_zero w (Finset.ne_of_mem_erase hw), zero_mul]
    linarith
  obtain ⟨hx, hy, hq, ht⟩ := polytope_convex_coords x y q t
  rw [hsum_proj] at hx hy hq ht
  exact Prod.ext (mul_left_cancel₀ hs.ne' hx)
    (Prod.ext (mul_left_cancel₀ hs.ne' hy)
      (Prod.ext (mul_left_cancel₀ hs.ne' hq) (mul_left_cancel₀ hs.ne' ht)))

/-! ## G. Main theorems: Δ(54) BFB conjecture, strict version, full potential, and global minima -/

/-- **Main Theorem 1 (Jurčiukonis–Lavoura Δ(54) BFB conditions)**:
The `Δ(54)`-symmetric quartic potential `V₄` is non-negative for all three-Higgs-doublet
configurations if and only if all eight vertex coupling combinations `λ̂₁, …, λ̂₈`
(Eqs. (20a)–(20h) of arXiv:2605.07651) are non-negative. -/
theorem quarticTerm_nonneg_iff (par : PotentialParameters) :
    (∀ H : ThreeHiggsDoublet, 0 ≤ quarticTerm par H) ↔ ∀ v : Vertex, 0 ≤ lamHat par v := by
  constructor
  · intro h v
    have hv := h (vertexConfig v)
    rw [quarticTerm_vertexConfig] at hv
    have hN2 : 0 < (vertexConfig v).N ^ 2 := pow_pos (N_pos_of_ne_zero (vertexConfig_ne_zero v)) 2
    exact nonneg_of_mul_nonneg_right hv hN2
  · intro h H
    by_cases hH : H = 0
    · subst hH; simp
    · rw [quarticTerm_eq_N_sq_mul_lamHat par hH]
      exact mul_nonneg (sq_nonneg _) (le_lamHatFun_of_vertices (orbit_inPolytope hH) h)

/-- **Main Theorem 2 (Strict quartic BFB)**:
The `Δ(54)`-symmetric quartic potential `V₄` is strictly positive on all nonzero configurations
if and only if all eight vertex coupling combinations `λ̂₁, …, λ̂₈` are strictly positive. -/
theorem quarticTerm_pos_iff (par : PotentialParameters) :
    (∀ H : ThreeHiggsDoublet, H ≠ 0 → 0 < quarticTerm par H) ↔
      ∀ v : Vertex, 0 < lamHat par v := by
  constructor
  · intro h v
    have hv := h (vertexConfig v) (vertexConfig_ne_zero v)
    rw [quarticTerm_vertexConfig] at hv
    have hN2 : 0 < (vertexConfig v).N ^ 2 := pow_pos (N_pos_of_ne_zero (vertexConfig_ne_zero v)) 2
    exact pos_of_mul_pos_right hv hN2.le
  · intro h H hH
    rw [quarticTerm_eq_N_sq_mul_lamHat par hH]
    exact mul_pos (pow_pos (N_pos_of_ne_zero hH) 2)
      (lt_lamHatFun_of_vertices (orbit_inPolytope hH) h)

/-- The minimum of `λ̂₁, …, λ̂₈` over all eight vertices. -/
noncomputable def minLamHat (par : PotentialParameters) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (lamHat par)

lemma minLamHat_le (par : PotentialParameters) (v : Vertex) :
    minLamHat par ≤ lamHat par v :=
  Finset.inf'_le (lamHat par) (Finset.mem_univ v)

lemma exists_vertex_eq_minLamHat (par : PotentialParameters) :
    ∃ v : Vertex, lamHat par v = minLamHat par := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (lamHat par)
  exact ⟨v, hv.symm⟩

lemma minLamHat_pos_iff (par : PotentialParameters) :
    0 < minLamHat par ↔ ∀ v : Vertex, 0 < lamHat par v := by
  simp [minLamHat, Finset.lt_inf'_iff]

lemma minLamHat_nonneg_iff (par : PotentialParameters) :
    0 ≤ minLamHat par ↔ ∀ v : Vertex, 0 ≤ lamHat par v := by
  simp [minLamHat, Finset.le_inf'_iff]

/-- **Main Theorem 3 (Sharp quartic lower bound)**:
For every field configuration `H`, `minLamHat par · N(H)² ≤ V₄(H)`, and equality is achieved
at a vertex configuration. -/
theorem minLamHat_mul_N_sq_le_quarticTerm (par : PotentialParameters) (H : ThreeHiggsDoublet) :
    minLamHat par * H.N ^ 2 ≤ quarticTerm par H := by
  by_cases hH : H = 0
  · subst hH; simp
  · rw [quarticTerm_eq_N_sq_mul_lamHat par hH, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (le_lamHatFun_of_vertices (orbit_inPolytope hH) (minLamHat_le par)) (sq_nonneg _)

/-- **Main Theorem 4 (Full-potential stability for all `μ ∈ ℝ`)**:
The full scalar potential `V = μ N + V₄` is bounded from below (in Physlib's sense
`∃ c, ∀ H, c ≤ V(H)`) if and only if all `λ̂_v ≥ 0` and, whenever `μ < 0`, all `λ̂_v > 0`. -/
theorem potentialIsStable_iff (par : PotentialParameters) :
    PotentialIsStable par ↔
      (∀ v : Vertex, 0 ≤ lamHat par v) ∧ (par.μ < 0 → ∀ v : Vertex, 0 < lamHat par v) := by
  constructor
  · rintro ⟨c, hc⟩
    have hnn : ∀ v : Vertex, 0 ≤ lamHat par v := by
      intro v
      by_contra hlt
      push Not at hlt
      let Hv := vertexConfig v
      have hN : 0 < Hv.N := N_pos_of_ne_zero (vertexConfig_ne_zero v)
      have hq : quarticTerm par Hv < 0 := by
        rw [quarticTerm_vertexConfig]
        exact mul_neg_of_pos_of_neg (pow_pos hN 2) hlt
      -- Along the ray `r • Hv`, `V(r • Hv) = r² (μ N) + r⁴ V₄ → -∞` as `r → ∞`.
      set a := massTerm par Hv
      set b := quarticTerm par Hv
      set R2 : ℝ := max 1 ((|a| + |c| + 1) / (-b))
      have hR2_ge1 : 1 ≤ R2 := le_max_left _ _
      have hR2_pos : 0 < R2 := lt_of_lt_of_le zero_lt_one hR2_ge1
      have hR2_ge : (|a| + |c| + 1) / (-b) ≤ R2 := le_max_right _ _
      have hnegb : 0 < -b := neg_pos.mpr hq
      have hmul : |a| + |c| + 1 ≤ R2 * (-b) := (div_le_iff₀ hnegb).mp hR2_ge
      let r : ℝ := Real.sqrt R2
      have hr2 : r ^ 2 = R2 := Real.sq_sqrt hR2_pos.le
      have hbound := hc (r • Hv)
      rw [smul_potential, show r ^ 4 = (r ^ 2) ^ 2 by ring, hr2] at hbound
      have ha_le : R2 * a ≤ R2 * |a| := mul_le_mul_of_nonneg_left (le_abs_self a) hR2_pos.le
      have hstep : R2 * (|a| - R2 * (-b)) ≤ -(|c| + 1) := by
        have h1 : |a| - R2 * (-b) ≤ -(|c| + 1) := by linarith
        nlinarith [abs_nonneg c]
      have hfinal : R2 * a + R2 ^ 2 * b ≤ -(|c| + 1) := by nlinarith
      linarith [neg_abs_le c]
    refine ⟨hnn, fun hμ v => ?_⟩
    apply lt_of_le_of_ne (hnn v)
    intro hzero
    let Hv := vertexConfig v
    have hN : 0 < Hv.N := N_pos_of_ne_zero (vertexConfig_ne_zero v)
    have hq0 : quarticTerm par Hv = 0 := by
      rw [quarticTerm_vertexConfig, ← hzero, mul_zero]
    have hμN : par.μ * Hv.N < 0 := mul_neg_of_neg_of_pos hμ hN
    let R2 : ℝ := (|c| + 1) / (-(par.μ * Hv.N))
    have hR2_pos : 0 < R2 := div_pos (by positivity) (neg_pos.mpr hμN)
    let r : ℝ := Real.sqrt R2
    have hbound := hc (r • Hv)
    rw [smul_potential, massTerm, hq0, mul_zero, add_zero, Real.sq_sqrt hR2_pos.le] at hbound
    have hval : R2 * (par.μ * Hv.N) = -(|c| + 1) := by
      dsimp [R2]
      field_simp [hμ.ne, hN.ne']
    rw [hval] at hbound
    linarith [neg_abs_le c]
  · rintro ⟨hnn, hstrict⟩
    by_cases hμ : par.μ < 0
    · have hpos : 0 < minLamHat par := (minLamHat_pos_iff par).mpr (hstrict hμ)
      refine ⟨-(par.μ ^ 2) / (4 * minLamHat par), fun H => ?_⟩
      have hq := minLamHat_mul_N_sq_le_quarticTerm par H
      have hsq : 0 ≤ minLamHat par * (H.N + par.μ / (2 * minLamHat par)) ^ 2 := by positivity
      have hid : par.μ * H.N + minLamHat par * H.N ^ 2 =
          minLamHat par * (H.N + par.μ / (2 * minLamHat par)) ^ 2 -
            par.μ ^ 2 / (4 * minLamHat par) := by
        field_simp [hpos.ne']
        ring
      rw [potential, massTerm, neg_div]
      linarith
    · push Not at hμ
      refine ⟨0, fun H => ?_⟩
      rw [potential, massTerm]
      have h1 : 0 ≤ par.μ * H.N := mul_nonneg hμ H.N_nonneg
      have h2 : 0 ≤ quarticTerm par H := (quarticTerm_nonneg_iff par).mpr hnn H
      linarith

/-- Full-potential BFB characterization in the physically relevant regime `μ < 0`
(the standing assumption of arXiv:2605.07651): strict positivity `∀ v, 0 < lamHat par v`
is both necessary and sufficient. -/
theorem potentialIsStable_iff_of_mu_neg {par : PotentialParameters} (hμ : par.μ < 0) :
    PotentialIsStable par ↔ ∀ v : Vertex, 0 < lamHat par v := by
  rw [potentialIsStable_iff]
  exact ⟨fun h => h.2 hμ, fun h => ⟨fun v => (h v).le, fun _ => h⟩⟩

/-- Full-potential BFB characterization when `μ ≥ 0`: non-strict `∀ v, 0 ≤ lamHat par v`
is both necessary and sufficient. -/
theorem potentialIsStable_iff_of_mu_nonneg {par : PotentialParameters} (hμ : 0 ≤ par.μ) :
    PotentialIsStable par ↔ ∀ v : Vertex, 0 ≤ lamHat par v := by
  rw [potentialIsStable_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, fun hlt => absurd hlt (not_lt.mpr hμ)⟩⟩

/-- **Flat direction with `μ < 0`** (standard remark): when `μ < 0`, the non-strict conditions
`0 ≤ lamHat par v` do not make the full potential `V = μ N + V₄` bounded from below, because `V₄`
can vanish along a ray.
Concretely, `μ = -1, λ₁ = 0, λ₂ = 0, λ₃ = 0, λ₄ = 3, λ₅ = 0` satisfies `lamHat V₁ = 0` and
`lamHat v > 0` for all `v ≠ V₁`, yet `V(r • Φ_{V₁}) = -r² → -∞`. -/
theorem exists_nonneg_lamHat_not_potentialIsStable :
    ∃ par : PotentialParameters,
      par.μ < 0 ∧ (∀ v : Vertex, 0 ≤ lamHat par v) ∧ ¬ PotentialIsStable par := by
  refine ⟨⟨-1, 0, 0, 0, 3, 0⟩, by norm_num, ?_, ?_⟩
  · intro v; cases v <;> (simp only [lamHat]; norm_num)
  · rw [potentialIsStable_iff_of_mu_neg (by norm_num)]
    push Not
    exact ⟨.V1, by simp [lamHat]⟩

/-- **Exact global minimum value**: when `μ < 0` and `∀ v, 0 < lamHat par v`, the full potential
attains its exact global minimum `-μ² / (4 · min_v λ̂_v)` (confirming Eq. (8) discussion in
arXiv:2605.07651). -/
theorem potential_global_min_isLeast {par : PotentialParameters}
    (hμ : par.μ < 0) (hpos : ∀ v : Vertex, 0 < lamHat par v) :
    IsLeast (Set.range (potential par)) (-(par.μ ^ 2) / (4 * minLamHat par)) := by
  have hm_pos : 0 < minLamHat par := (minLamHat_pos_iff par).mpr hpos
  constructor
  · obtain ⟨v, hv⟩ := exists_vertex_eq_minLamHat par
    let Hv := vertexConfig v
    have hN : 0 < Hv.N := N_pos_of_ne_zero (vertexConfig_ne_zero v)
    let r : ℝ := Real.sqrt (-par.μ / (2 * minLamHat par * Hv.N))
    have hr_nn : 0 ≤ -par.μ / (2 * minLamHat par * Hv.N) :=
      div_nonneg (neg_nonneg.mpr hμ.le) (by positivity)
    refine ⟨r • Hv, ?_⟩
    rw [smul_potential, massTerm, quarticTerm_vertexConfig, hv,
        show r ^ 4 = (r ^ 2) ^ 2 by ring, Real.sq_sqrt hr_nn]
    field_simp [hm_pos.ne', hN.ne']
    ring
  · rintro _ ⟨H, rfl⟩
    have hq := minLamHat_mul_N_sq_le_quarticTerm par H
    have hsq : 0 ≤ minLamHat par * (H.N + par.μ / (2 * minLamHat par)) ^ 2 := by positivity
    have hid : par.μ * H.N + minLamHat par * H.N ^ 2 =
        minLamHat par * (H.N + par.μ / (2 * minLamHat par)) ^ 2 -
          par.μ ^ 2 / (4 * minLamHat par) := by
      field_simp [hm_pos.ne']
      ring
    rw [potential, massTerm, neg_div]
    linarith

/-- **Question 3 of arXiv:2605.07651 (Unique orbit-space global minimum)**:
If `μ < 0`, `0 < λ̂_v`, and `λ̂_v < λ̂_w` for all `w ≠ v`, then every global minimizer `H` of
`V = μ N + V₄` is nonzero, lies at the exact orbit-space vertex `V_v`, and has squared norm
`N(H) = -μ / (2 λ̂_v)`. -/
theorem global_min_orbit_eq_vertex {par : PotentialParameters} {v : Vertex}
    (hμ : par.μ < 0) (hpos : 0 < lamHat par v)
    (hmin : ∀ w : Vertex, w ≠ v → lamHat par v < lamHat par w)
    {H : ThreeHiggsDoublet}
    (hH : potential par H = -(par.μ ^ 2) / (4 * lamHat par v)) :
    H ≠ 0 ∧
    (orbitX H, orbitY H, orbitQ H, orbitT H) = vertexCoords v ∧
    H.N = -par.μ / (2 * lamHat par v) := by
  have hall_le : ∀ w : Vertex, lamHat par v ≤ lamHat par w := fun w => by
    by_cases hw : w = v
    · subst hw; exact le_rfl
    · exact (hmin w hw).le
  have hH_ne : H ≠ 0 := by
    intro h0
    subst h0
    rw [potential_zero] at hH
    have hneg : -(par.μ ^ 2) / (4 * lamHat par v) < 0 :=
      div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_neg hμ)) (by linarith)
    linarith
  have hP : InPolytope (orbitX H) (orbitY H) (orbitQ H) (orbitT H) := orbit_inPolytope hH_ne
  have hlam_ge : lamHat par v ≤ lamHatFun par (orbitX H) (orbitY H) (orbitQ H) (orbitT H) :=
    le_lamHatFun_of_vertices hP hall_le
  set L := lamHatFun par (orbitX H) (orbitY H) (orbitQ H) (orbitT H)
  have hpot : par.μ * H.N + L * H.N ^ 2 = -(par.μ ^ 2) / (4 * lamHat par v) := by
    rw [← potential_eq_mu_N_add_lamHat par hH_ne, hH]
  have hid : par.μ * H.N + lamHat par v * H.N ^ 2 =
      lamHat par v * (H.N + par.μ / (2 * lamHat par v)) ^ 2 -
        par.μ ^ 2 / (4 * lamHat par v) := by
    field_simp [hpos.ne']
    ring
  have hdiff : (L - lamHat par v) * H.N ^ 2 +
      lamHat par v * (H.N + par.μ / (2 * lamHat par v)) ^ 2 = 0 := by
    rw [neg_div] at hpot
    linarith
  have hN2_pos : 0 < H.N ^ 2 := pow_pos (N_pos_of_ne_zero hH_ne) 2
  have ht1 : 0 ≤ (L - lamHat par v) * H.N ^ 2 := mul_nonneg (sub_nonneg.mpr hlam_ge) hN2_pos.le
  have ht2 : 0 ≤ lamHat par v * (H.N + par.μ / (2 * lamHat par v)) ^ 2 := by positivity
  have ht1_zero : (L - lamHat par v) * H.N ^ 2 = 0 := by linarith
  have ht2_zero : lamHat par v * (H.N + par.μ / (2 * lamHat par v)) ^ 2 = 0 := by linarith
  have hL_eq : L = lamHat par v :=
    sub_eq_zero.mp ((mul_eq_zero.mp ht1_zero).resolve_right hN2_pos.ne')
  have hN_eq : H.N = -par.μ / (2 * lamHat par v) := by
    have hsq0 : (H.N + par.μ / (2 * lamHat par v)) ^ 2 = 0 :=
      (mul_eq_zero.mp ht2_zero).resolve_left hpos.ne'
    have hsum0 : H.N + par.μ / (2 * lamHat par v) = 0 := sq_eq_zero_iff.mp hsq0
    rw [neg_div]
    linarith
  exact ⟨hH_ne, orbit_eq_vertexCoords_of_strict_min hP hmin hL_eq, hN_eq⟩

/-- **Irredundancy of all eight BFB conditions**: for each vertex `v ∈ {V₁, …, V₈}`, there exists
a `Δ(54)` parameter vector violating `0 ≤ lamHat par v` while strictly satisfying all seven other
conditions `0 < lamHat par w` (`w ≠ v`). Consequently, no subset of seven conditions suffices,
and (shifting `λ₁` upward) every vertex is realizable as a unique global minimum. -/
theorem vertex_condition_irredundant (v : Vertex) :
    ∃ par : PotentialParameters,
      lamHat par v < 0 ∧ ∀ w : Vertex, w ≠ v → 0 < lamHat par w := by
  cases v with
  | V1 =>
    refine ⟨⟨0, -1, 24, -12, 36, 0⟩, by simp [lamHat], fun w hw => ?_⟩
    cases w <;> simp [lamHat] at hw ⊢ <;> norm_num
  | V2 =>
    refine ⟨⟨0, 3, -12, -24, -12, 0⟩, by simp [lamHat]; norm_num, fun w hw => ?_⟩
    cases w <;> simp [lamHat] at hw ⊢ <;> norm_num
  | V3 =>
    refine ⟨⟨0, 20, 36, -72, -36, 0⟩, by simp [lamHat]; norm_num, fun w hw => ?_⟩
    cases w <;> simp [lamHat] at hw ⊢ <;> norm_num
  | V4 =>
    refine ⟨⟨0, 2, 48, -12, 36, 0⟩, by simp [lamHat]; norm_num, fun w hw => ?_⟩
    cases w <;> simp [lamHat] at hw ⊢ <;> norm_num
  | V5 =>
    refine ⟨⟨0, 20, 144, 0, 72, -36⟩, by simp [lamHat]; norm_num, fun w hw => ?_⟩
    cases w <;> simp [lamHat] at hw ⊢ <;> norm_num
  | V6 =>
    refine ⟨⟨0, 3, 24, 0, 24, -12⟩, by simp [lamHat]; norm_num, fun w hw => ?_⟩
    cases w <;> simp [lamHat] at hw ⊢ <;> norm_num
  | V7 =>
    refine ⟨⟨0, 20, 144, 0, 72, 36⟩, by simp [lamHat]; norm_num, fun w hw => ?_⟩
    cases w <;> simp [lamHat] at hw ⊢ <;> norm_num
  | V8 =>
    refine ⟨⟨0, 3, 24, 0, 24, 12⟩, by simp [lamHat]; norm_num, fun w hw => ?_⟩
    cases w <;> simp [lamHat] at hw ⊢ <;> norm_num

/-! ## H. Special-case corollaries (Sections 1 and 4 of arXiv:2605.07651) -/

/-! ### H.1. `Δ(54) × CP` (`λ₅ = 0`, Section 4, Eqs. (22)–(23)) -/

/-- The six vertices `Ṽ₁, …, Ṽ₆` of the 3D `CP`-invariant orbit space (Eqs. (22a)–(22f)). -/
inductive CPVertex
  | V1 | V2 | V3 | V4 | V5 | V6
  deriving DecidableEq, Repr

instance : Fintype CPVertex where
  elems := {.V1, .V2, .V3, .V4, .V5, .V6}
  complete v := by cases v <;> simp

/-- The six coupling combinations `λ̃₁, …, λ̃₆` for `Δ(54) × CP` (Eqs. (23a)–(23c)). -/
noncomputable def lamTilde (par : PotentialParameters) : CPVertex → ℝ
  | .V1 => par.lam1
  | .V2 => par.lam1 + par.lam4 / 3
  | .V3 => par.lam1 - par.lam2 / 4 + par.lam4 / 3
  | .V4 => par.lam1 - par.lam2 / 4 + par.lam4 / 4
  | .V5 => par.lam1 - (par.lam2 + par.lam3) / 4 + par.lam4 / 3
  | .V6 => par.lam1 - par.lam3 + par.lam4 / 3

private lemma forall_lamHat_iff_lamTilde {par : PotentialParameters} (h5 : par.lam5 = 0)
    (P_rel : ℝ → Prop) :
    (∀ v : Vertex, P_rel (lamHat par v)) ↔ ∀ v : CPVertex, P_rel (lamTilde par v) := by
  constructor
  · intro h v
    cases v with
    | V1 => simpa [lamHat, lamTilde] using h .V1
    | V2 => simpa [lamHat, lamTilde] using h .V2
    | V3 => simpa [lamHat, lamTilde] using h .V3
    | V4 => simpa [lamHat, lamTilde] using h .V4
    | V5 => simpa [lamHat, lamTilde, h5] using h .V5
    | V6 => simpa [lamHat, lamTilde, h5] using h .V6
  · intro h v
    cases v with
    | V1 => simpa [lamHat, lamTilde] using h .V1
    | V2 => simpa [lamHat, lamTilde] using h .V2
    | V3 => simpa [lamHat, lamTilde] using h .V3
    | V4 => simpa [lamHat, lamTilde] using h .V4
    | V5 => simpa [lamHat, lamTilde, h5] using h .V5
    | V6 => simpa [lamHat, lamTilde, h5] using h .V6
    | V7 => simpa [lamHat, lamTilde, h5] using h .V5
    | V8 => simpa [lamHat, lamTilde, h5] using h .V6

/-- Corollary (`Δ(54) × CP`, weak quartic BFB, Section 4 item 1). -/
theorem quarticTerm_nonneg_iff_cp {par : PotentialParameters} (h5 : par.lam5 = 0) :
    (∀ H : ThreeHiggsDoublet, 0 ≤ quarticTerm par H) ↔
      ∀ v : CPVertex, 0 ≤ lamTilde par v := by
  rw [quarticTerm_nonneg_iff, forall_lamHat_iff_lamTilde h5]

/-- Corollary (`Δ(54) × CP`, strict quartic BFB). -/
theorem quarticTerm_pos_iff_cp {par : PotentialParameters} (h5 : par.lam5 = 0) :
    (∀ H : ThreeHiggsDoublet, H ≠ 0 → 0 < quarticTerm par H) ↔
      ∀ v : CPVertex, 0 < lamTilde par v := by
  rw [quarticTerm_pos_iff, forall_lamHat_iff_lamTilde h5]

/-- Corollary (`Δ(54) × CP`, full-potential stability). -/
theorem potentialIsStable_iff_cp {par : PotentialParameters} (h5 : par.lam5 = 0) :
    PotentialIsStable par ↔
      (∀ v : CPVertex, 0 ≤ lamTilde par v) ∧
      (par.μ < 0 → ∀ v : CPVertex, 0 < lamTilde par v) := by
  rw [potentialIsStable_iff, forall_lamHat_iff_lamTilde h5, forall_lamHat_iff_lamTilde h5]

/-! ### H.2. `[U(1) × U(1)] ⋊ S₃` (`λ₃ = λ₅ = 0`, Section 1) -/

private lemma forall_lamHat_iff_U1xU1_S3 {par : PotentialParameters}
    (h3 : par.lam3 = 0) (h5 : par.lam5 = 0) (P_rel : ℝ → Prop) :
    (∀ v : Vertex, P_rel (lamHat par v)) ↔
      P_rel par.lam1 ∧
      P_rel (par.lam1 + par.lam4 / 3) ∧
      P_rel (par.lam1 - par.lam2 / 4 + par.lam4 / 3) ∧
      P_rel (par.lam1 - par.lam2 / 4 + par.lam4 / 4) := by
  constructor
  · intro h
    exact ⟨h .V1, h .V2, h .V3, h .V4⟩
  · rintro ⟨h1, h2, h3', h4⟩ v
    cases v <;> simp only [lamHat, h3, h5, add_zero, sub_zero, zero_div]
    · exact h1
    · exact h2
    · exact h3'
    · exact h4
    · exact h3'
    · exact h2
    · exact h3'
    · exact h2

/-- Corollary (`[U(1) × U(1)] ⋊ S₃`, weak quartic BFB): reduces to four conditions. -/
theorem quarticTerm_nonneg_iff_U1xU1_S3 {par : PotentialParameters}
    (h3 : par.lam3 = 0) (h5 : par.lam5 = 0) :
    (∀ H : ThreeHiggsDoublet, 0 ≤ quarticTerm par H) ↔
      0 ≤ par.lam1 ∧
      0 ≤ par.lam1 + par.lam4 / 3 ∧
      0 ≤ par.lam1 - par.lam2 / 4 + par.lam4 / 3 ∧
      0 ≤ par.lam1 - par.lam2 / 4 + par.lam4 / 4 := by
  rw [quarticTerm_nonneg_iff, forall_lamHat_iff_U1xU1_S3 h3 h5]

/-- Corollary (`[U(1) × U(1)] ⋊ S₃`, strict quartic BFB). -/
theorem quarticTerm_pos_iff_U1xU1_S3 {par : PotentialParameters}
    (h3 : par.lam3 = 0) (h5 : par.lam5 = 0) :
    (∀ H : ThreeHiggsDoublet, H ≠ 0 → 0 < quarticTerm par H) ↔
      0 < par.lam1 ∧
      0 < par.lam1 + par.lam4 / 3 ∧
      0 < par.lam1 - par.lam2 / 4 + par.lam4 / 3 ∧
      0 < par.lam1 - par.lam2 / 4 + par.lam4 / 4 := by
  rw [quarticTerm_pos_iff, forall_lamHat_iff_U1xU1_S3 h3 h5]

/-- Corollary (`[U(1) × U(1)] ⋊ S₃`, full-potential stability). -/
theorem potentialIsStable_iff_U1xU1_S3 {par : PotentialParameters}
    (h3 : par.lam3 = 0) (h5 : par.lam5 = 0) :
    PotentialIsStable par ↔
      (0 ≤ par.lam1 ∧ 0 ≤ par.lam1 + par.lam4 / 3 ∧
        0 ≤ par.lam1 - par.lam2 / 4 + par.lam4 / 3 ∧ 0 ≤ par.lam1 - par.lam2 / 4 + par.lam4 / 4) ∧
      (par.μ < 0 → 0 < par.lam1 ∧ 0 < par.lam1 + par.lam4 / 3 ∧
        0 < par.lam1 - par.lam2 / 4 + par.lam4 / 3 ∧ 0 < par.lam1 - par.lam2 / 4 + par.lam4 / 4) := by
  rw [potentialIsStable_iff, forall_lamHat_iff_U1xU1_S3 h3 h5,
    forall_lamHat_iff_U1xU1_S3 h3 h5]

/-! ### H.3. `Σ(36)` (`λ₄ = λ₅ = 0`, Section 1) -/

private lemma forall_lamHat_iff_Sigma36 {par : PotentialParameters}
    (h4 : par.lam4 = 0) (h5 : par.lam5 = 0) (P_rel : ℝ → Prop) :
    (∀ v : Vertex, P_rel (lamHat par v)) ↔
      P_rel par.lam1 ∧
      P_rel (par.lam1 - par.lam2 / 4) ∧
      P_rel (par.lam1 - (par.lam2 + par.lam3) / 4) ∧
      P_rel (par.lam1 - par.lam3) := by
  constructor
  · intro h
    refine ⟨h .V1, ?_, ?_, ?_⟩
    · simpa [lamHat, h4] using h .V3
    · simpa [lamHat, h4, h5] using h .V5
    · simpa [lamHat, h4, h5] using h .V6
  · rintro ⟨h1, h2, h3', h4'⟩ v
    cases v <;> simp only [lamHat, h4, h5, zero_div, add_zero, sub_zero]
    · exact h1
    · exact h1
    · exact h2
    · exact h2
    · exact h3'
    · exact h4'
    · exact h3'
    · exact h4'

/-- Corollary (`Σ(36)`, weak quartic BFB): reduces to four conditions. -/
theorem quarticTerm_nonneg_iff_Sigma36 {par : PotentialParameters}
    (h4 : par.lam4 = 0) (h5 : par.lam5 = 0) :
    (∀ H : ThreeHiggsDoublet, 0 ≤ quarticTerm par H) ↔
      0 ≤ par.lam1 ∧
      0 ≤ par.lam1 - par.lam2 / 4 ∧
      0 ≤ par.lam1 - (par.lam2 + par.lam3) / 4 ∧
      0 ≤ par.lam1 - par.lam3 := by
  rw [quarticTerm_nonneg_iff, forall_lamHat_iff_Sigma36 h4 h5]

/-- Corollary (`Σ(36)`, strict quartic BFB). -/
theorem quarticTerm_pos_iff_Sigma36 {par : PotentialParameters}
    (h4 : par.lam4 = 0) (h5 : par.lam5 = 0) :
    (∀ H : ThreeHiggsDoublet, H ≠ 0 → 0 < quarticTerm par H) ↔
      0 < par.lam1 ∧
      0 < par.lam1 - par.lam2 / 4 ∧
      0 < par.lam1 - (par.lam2 + par.lam3) / 4 ∧
      0 < par.lam1 - par.lam3 := by
  rw [quarticTerm_pos_iff, forall_lamHat_iff_Sigma36 h4 h5]

/-- Corollary (`Σ(36)`, full-potential stability). -/
theorem potentialIsStable_iff_Sigma36 {par : PotentialParameters}
    (h4 : par.lam4 = 0) (h5 : par.lam5 = 0) :
    PotentialIsStable par ↔
      (0 ≤ par.lam1 ∧ 0 ≤ par.lam1 - par.lam2 / 4 ∧
        0 ≤ par.lam1 - (par.lam2 + par.lam3) / 4 ∧ 0 ≤ par.lam1 - par.lam3) ∧
      (par.μ < 0 → 0 < par.lam1 ∧ 0 < par.lam1 - par.lam2 / 4 ∧
        0 < par.lam1 - (par.lam2 + par.lam3) / 4 ∧ 0 < par.lam1 - par.lam3) := by
  rw [potentialIsStable_iff, forall_lamHat_iff_Sigma36 h4 h5,
    forall_lamHat_iff_Sigma36 h4 h5]

/-! ### H.4. `U(3)` (`λ₃ = λ₄ = λ₅ = 0`, Section 1) -/

private lemma forall_lamHat_iff_U3 {par : PotentialParameters}
    (h3 : par.lam3 = 0) (h4 : par.lam4 = 0) (h5 : par.lam5 = 0) (P_rel : ℝ → Prop) :
    (∀ v : Vertex, P_rel (lamHat par v)) ↔
      P_rel par.lam1 ∧ P_rel (par.lam1 - par.lam2 / 4) := by
  rw [forall_lamHat_iff_Sigma36 h4 h5, h3]
  simp only [add_zero, sub_zero]
  tauto

/-- Corollary (`U(3)`, weak quartic BFB): reduces to `0 ≤ λ₁` and `0 ≤ λ₁ - λ₂ / 4`. -/
theorem quarticTerm_nonneg_iff_U3 {par : PotentialParameters}
    (h3 : par.lam3 = 0) (h4 : par.lam4 = 0) (h5 : par.lam5 = 0) :
    (∀ H : ThreeHiggsDoublet, 0 ≤ quarticTerm par H) ↔
      0 ≤ par.lam1 ∧ 0 ≤ par.lam1 - par.lam2 / 4 := by
  rw [quarticTerm_nonneg_iff, forall_lamHat_iff_U3 h3 h4 h5]

/-- Corollary (`U(3)`, strict quartic BFB). -/
theorem quarticTerm_pos_iff_U3 {par : PotentialParameters}
    (h3 : par.lam3 = 0) (h4 : par.lam4 = 0) (h5 : par.lam5 = 0) :
    (∀ H : ThreeHiggsDoublet, H ≠ 0 → 0 < quarticTerm par H) ↔
      0 < par.lam1 ∧ 0 < par.lam1 - par.lam2 / 4 := by
  rw [quarticTerm_pos_iff, forall_lamHat_iff_U3 h3 h4 h5]

/-- Corollary (`U(3)`, full-potential stability). -/
theorem potentialIsStable_iff_U3 {par : PotentialParameters}
    (h3 : par.lam3 = 0) (h4 : par.lam4 = 0) (h5 : par.lam5 = 0) :
    PotentialIsStable par ↔
      (0 ≤ par.lam1 ∧ 0 ≤ par.lam1 - par.lam2 / 4) ∧
      (par.μ < 0 → 0 < par.lam1 ∧ 0 < par.lam1 - par.lam2 / 4) := by
  rw [potentialIsStable_iff, forall_lamHat_iff_U3 h3 h4 h5,
    forall_lamHat_iff_U3 h3 h4 h5]

end Delta54
end ThreeHiggsDoublet
