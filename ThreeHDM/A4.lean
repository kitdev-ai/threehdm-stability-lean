/-
Copyright (c) 2026 The authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ThreeHDM.Basic

/-!
# The `A₄`-Symmetric Three-Higgs-Doublet Model: Conjecture Statement, Necessity Proof, and `S₄` Equivalence

This module formalises the `A₄`-symmetric 3HDM scalar potential and bounded-from-below (BFB)
conjecture of Lavoura and Milagre (arXiv:2611.05475, November 2026), building on `ThreeHDM.Basic`.

## Main Results (all fully proved, zero `sorry`)

1. **Definitions & Symmetries**:
   - `A4.PotentialParameters` (`μ, Λ₀, Λ₁, Λ₂, Λ₃, Λ₄`), `A4.quarticTerm` (Eqs. (3)–(4)),
     `A4.potential`, gauge invariance under `StandardModel.GaugeGroupI`, and invariance under the
     `A₄` generators `𝒯₁, 𝒯₂` (Eqs. (1a)–(1b)).
   - `A4.LavouraMilagreConditions` (Eqs. (43)–(47)) and `A4.BFBConjecture : Prop` (Section 4).
   - `A4.IvanovVazaoS4Conditions` (Eqs. (54)–(56), Ivanov & Vazão, JHEP 11 (2020) 104).
2. **Full Necessity Theorem (`quarticTerm_nonneg_imp_lavouraMilagre`)**:
   Every `A₄`-symmetric quartic potential satisfying `∀ H, 0 ≤ quarticTerm par H` satisfies all
   conditions (43a)–(47b) of Lavoura and Milagre. This verifies the entire derivation of
   Sections 2–4 of arXiv:2611.05475 directly from explicit field configurations (`A, B, C, C', D`,
   `Ā`, `t`-paths 1–3, and `q`-paths).
3. **`S₄` Equivalence Theorem (`S4_lavouraMilagre_iff_ivanovVazao`)**:
   At `Λ₄ = 0` (`S₄` symmetry), the Lavoura–Milagre conditions (Eqs. (50)–(53)) and the
   Ivanov–Vazão conditions (Eqs. (54)–(56)) are algebraically equivalent for all real
   `(Λ₀, Λ₁, Λ₂, Λ₃)`. Section 5 of arXiv:2611.05475 checks this numerically.

Necessity verifies a derivation the paper already presents. The reverse (sufficiency) direction
of `A4.BFBConjecture` is not proved here: for `Λ₄ ≠ 0` it is an open conjecture, and for
`Λ₄ = 0` it rests on the published (not machine-checked) result of Ivanov and Vazão. See
`A4_NOTES.md` for a proof strategy and the obstacles.

## References

* L. Lavoura and A. Milagre, *Complete set of bounded-from-below conditions for the A₄-symmetric
  three-Higgs-doublet model*, arXiv:2611.05475 (2026).
* I. P. Ivanov and F. Vazão, *Yet another lesson on the stability conditions in multi-Higgs
  potentials*, JHEP 11 (2020) 104, arXiv:2006.00036.
-/

@[expose] public section

namespace ThreeHiggsDoublet
namespace A4

open StandardModel InnerProductSpace

/-! ## A. The `A₄`-invariant polynomial `S` and symmetry generators -/

/-- The complex `A₄`-invariant quartic combination
`S = A₁₂² + A₂₃² + A₃₁²` (Eq. (3) and Eq. (5d) of arXiv:2611.05475). -/
noncomputable def S (H : ThreeHiggsDoublet) : ℂ :=
  H.A 0 1 ^ 2 + H.A 1 2 ^ 2 + H.A 2 0 ^ 2

@[simp] lemma zero_S : S 0 = 0 := by simp [S]

@[simp] lemma gaugeGroupI_smul_S (g : StandardModel.GaugeGroupI) (H : ThreeHiggsDoublet) :
    S (g • H) = S H := by
  simp [S]

/-- Generator `𝒯₁` of `A₄`: `Φ₂ → -Φ₂`, `Φ₃ → -Φ₃` (Eq. (1a) of arXiv:2611.05475). -/
def genT1 (H : ThreeHiggsDoublet) : ThreeHiggsDoublet :=
  ⟨H.Φ1, -H.Φ2, -H.Φ3⟩

/-- Generator `𝒯₂` of `A₄`: cyclic permutation `Φ₁ → Φ₂ → Φ₃ → Φ₁` (Eq. (1b)). -/
def genT2 (H : ThreeHiggsDoublet) : ThreeHiggsDoublet :=
  ⟨H.Φ2, H.Φ3, H.Φ1⟩

lemma N_genT1 (H : ThreeHiggsDoublet) : (genT1 H).N = H.N := by
  simp [N, genT1]

lemma Q_genT1 (H : ThreeHiggsDoublet) : (genT1 H).Q = H.Q := by
  simp [Q, genT1]

lemma R_genT1 (H : ThreeHiggsDoublet) : (genT1 H).R = H.R := by
  simp [R, A, genT1]

lemma S_genT1 (H : ThreeHiggsDoublet) : S (genT1 H) = S H := by
  simp [S, A, genT1]

lemma N_genT2 (H : ThreeHiggsDoublet) : (genT2 H).N = H.N := by
  simp only [N, genT2]; ring

lemma Q_genT2 (H : ThreeHiggsDoublet) : (genT2 H).Q = H.Q := by
  simp only [Q, genT2]; ring

lemma R_genT2 (H : ThreeHiggsDoublet) : (genT2 H).R = H.R := by
  simp only [R, A, genT2, doublet_zero, doublet_one, doublet_two]
  have h1 : Complex.normSq ⟪H.Φ3, H.Φ1⟫_ℂ = Complex.normSq ⟪H.Φ1, H.Φ3⟫_ℂ := by
    rw [← inner_conj_symm H.Φ1 H.Φ3, Complex.normSq_conj]
  have h2 : Complex.normSq ⟪H.Φ2, H.Φ1⟫_ℂ = Complex.normSq ⟪H.Φ1, H.Φ2⟫_ℂ := by
    rw [← inner_conj_symm H.Φ1 H.Φ2, Complex.normSq_conj]
  rw [h1, h2]; ring

lemma S_genT2 (H : ThreeHiggsDoublet) : S (genT2 H) = S H := by
  simp only [S, A, genT2, doublet_zero, doublet_one, doublet_two]
  ring

/-! ## B. The `A₄`-symmetric scalar potential (Eqs. (3)–(4) of arXiv:2611.05475) -/

/-- Parameters `(μ, Λ₀, Λ₁, Λ₂, Λ₃, Λ₄)` of the most general renormalizable `A₄`-symmetric
3HDM scalar potential (Eqs. (3a)–(3c) of arXiv:2611.05475). -/
structure PotentialParameters where
  μ : ℝ
  Λ₀ : ℝ
  Λ₁ : ℝ
  Λ₂ : ℝ
  Λ₃ : ℝ
  Λ₄ : ℝ

/-- Quadratic term `V₂ = μ N`. -/
noncomputable def massTerm (par : PotentialParameters) (H : ThreeHiggsDoublet) : ℝ :=
  par.μ * H.N

/-- Quartic term `V₄` in the original form of Eqs. (3a)–(3c) of arXiv:2611.05475. -/
noncomputable def quarticTerm (par : PotentialParameters) (H : ThreeHiggsDoublet) : ℝ :=
  (par.Λ₀ + par.Λ₃) / 3 * (‖H.Φ1‖ ^ 4 + ‖H.Φ2‖ ^ 4 + ‖H.Φ3‖ ^ 4)
  + (2 * par.Λ₀ - par.Λ₃) / 3 * H.Q
  + (par.Λ₁ + par.Λ₂) / 2 * H.R
  + (par.Λ₁ - par.Λ₂) / 2 * (S H).re
  + par.Λ₄ / 2 * (S H).im

/-- Full `A₄`-symmetric scalar potential `V = V₂ + V₄`. -/
noncomputable def potential (par : PotentialParameters) (H : ThreeHiggsDoublet) : ℝ :=
  massTerm par H + quarticTerm par H

/-- Equivalence of Eqs. (3a)–(3c) and the `N²`-factored form of Eq. (4) in arXiv:2611.05475:
`V₄ = ((Λ₀ + Λ₃)/3) N² - Λ₃ Q + ((Λ₁ + Λ₂)/2) R + ((Λ₁ - Λ₂)/2) Re S + (Λ₄/2) Im S`. -/
lemma quarticTerm_eq_invariants (par : PotentialParameters) (H : ThreeHiggsDoublet) :
    quarticTerm par H =
      (par.Λ₀ + par.Λ₃) / 3 * H.N ^ 2
      - par.Λ₃ * H.Q
      + (par.Λ₁ + par.Λ₂) / 2 * H.R
      + (par.Λ₁ - par.Λ₂) / 2 * (S H).re
      + par.Λ₄ / 2 * (S H).im := by
  unfold quarticTerm N Q
  ring

@[simp] lemma gaugeGroupI_smul_quarticTerm (g : StandardModel.GaugeGroupI)
    (par : PotentialParameters) (H : ThreeHiggsDoublet) :
    quarticTerm par (g • H) = quarticTerm par H := by
  simp [quarticTerm_eq_invariants]

lemma quarticTerm_genT1 (par : PotentialParameters) (H : ThreeHiggsDoublet) :
    quarticTerm par (genT1 H) = quarticTerm par H := by
  simp [quarticTerm_eq_invariants, N_genT1, Q_genT1, R_genT1, S_genT1]

lemma quarticTerm_genT2 (par : PotentialParameters) (H : ThreeHiggsDoublet) :
    quarticTerm par (genT2 H) = quarticTerm par H := by
  simp [quarticTerm_eq_invariants, N_genT2, Q_genT2, R_genT2, S_genT2]

/-! ## C. Lavoura–Milagre conjectured BFB conditions (Eqs. (43)–(47)) -/

/-- Auxiliary quantity `R_Λ = √((Λ₁ - Λ₂)² + Λ₄²)` (Eq. (10) of arXiv:2611.05475). -/
noncomputable def R_param (Λ₁ Λ₂ Λ₄ : ℝ) : ℝ :=
  Real.sqrt ((Λ₁ - Λ₂) ^ 2 + Λ₄ ^ 2)

/-- The complete set of conjectured BFB conditions (43a)–(47b) of Lavoura and Milagre
(arXiv:2611.05475, Section 4). -/
def LavouraMilagreConditions (par : PotentialParameters) : Prop :=
  -- Eqs. (43a)–(43e): neutral vertices A, B, C/C', D and charge-breaking vertex Ā
  0 ≤ par.Λ₀ + par.Λ₃ ∧
  0 ≤ par.Λ₀ + par.Λ₁ ∧
  0 ≤ par.Λ₀ + (par.Λ₁ + 3 * par.Λ₂ - Real.sqrt 3 * |par.Λ₄|) / 4 ∧
  0 ≤ par.Λ₀ + par.Λ₃ / 4 + 3 * (par.Λ₁ + par.Λ₂ - R_param par.Λ₁ par.Λ₂ par.Λ₄) / 8 ∧
  0 ≤ par.Λ₀ + par.Λ₃ / 4 ∧
  -- Eq. (44): t-path 3
  (|par.Λ₄| - 2 * Real.sqrt 3 * par.Λ₂ < 0 →
    0 ≤ par.Λ₀ + (4 * par.Λ₁ * par.Λ₂ - par.Λ₄ ^ 2) / (16 * par.Λ₂)) ∧
  -- Eq. (45): t-path 1
  (|3 * (par.Λ₂ - par.Λ₁) - Real.sqrt 3 * par.Λ₄| -
      3 * (3 * par.Λ₁ + par.Λ₂ - Real.sqrt 3 * par.Λ₄) < 0 →
    0 ≤ par.Λ₀ + (4 * par.Λ₁ * par.Λ₂ - par.Λ₄ ^ 2) /
      (4 * (3 * par.Λ₁ + par.Λ₂ - Real.sqrt 3 * par.Λ₄))) ∧
  -- Eq. (46): t-path 2
  (|3 * (par.Λ₂ - par.Λ₁) + Real.sqrt 3 * par.Λ₄| -
      3 * (3 * par.Λ₁ + par.Λ₂ + Real.sqrt 3 * par.Λ₄) < 0 →
    0 ≤ par.Λ₀ + (4 * par.Λ₁ * par.Λ₂ - par.Λ₄ ^ 2) /
      (4 * (3 * par.Λ₁ + par.Λ₂ + Real.sqrt 3 * par.Λ₄))) ∧
  -- Eq. (47): q-paths
  (max 0 (2 * par.Λ₀) - par.Λ₃ < 0 →
    ¬ (max (-par.Λ₁ - par.Λ₂ - 2 * par.Λ₃)
        (par.Λ₁ + par.Λ₂ + 6 * par.Λ₀ * par.Λ₃ / (par.Λ₀ + par.Λ₃)) -
        R_param par.Λ₁ par.Λ₂ par.Λ₄ < 0))

/-- **The `A₄` BFB Conjecture** of Lavoura and Milagre (arXiv:2611.05475, Section 4):
necessity is proved below (`quarticTerm_nonneg_imp_lavouraMilagre`); sufficiency remains open. -/
def BFBConjecture : Prop :=
  ∀ par : PotentialParameters,
    (∀ H : ThreeHiggsDoublet, 0 ≤ quarticTerm par H) ↔ LavouraMilagreConditions par

/-! ## D. Complete proof of necessity (Sections 2–4 of arXiv:2611.05475) -/

private lemma norm_sq_vec2 (a b : ℂ) :
    ‖(!₂[a, b] : HiggsVec)‖ ^ 2 = a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 := by
  rw [norm_sq_higgsVec]; rfl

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

/-- Elementary algebraic half-angle construction: given any unit vector `(u, v)` with
`u² + v² = 1`, there exists a unit complex number `ζ` with `|ζ|² = 1` and `ζ² = u + i v`. -/
private lemma exists_unit_sq_eq (u v : ℝ) (huv : u ^ 2 + v ^ 2 = 1) :
    ∃ ζ : ℂ, Complex.normSq ζ = 1 ∧ (ζ ^ 2).re = u ∧ (ζ ^ 2).im = v := by
  have h1p : 0 ≤ (1 + u) / 2 := by nlinarith [sq_nonneg v]
  have h1m : 0 ≤ (1 - u) / 2 := by nlinarith [sq_nonneg v]
  let c : ℝ := Real.sqrt ((1 + u) / 2)
  let s0 : ℝ := Real.sqrt ((1 - u) / 2)
  let s : ℝ := if 0 ≤ v then s0 else -s0
  have hc2 : c ^ 2 = (1 + u) / 2 := Real.sq_sqrt h1p
  have hs02 : s0 ^ 2 = (1 - u) / 2 := Real.sq_sqrt h1m
  have hs2 : s ^ 2 = (1 - u) / 2 := by
    by_cases hv : 0 ≤ v <;> simp [s, hv, hs02]
  have hprod_sq : (2 * c * s) ^ 2 = v ^ 2 := by
    calc (2 * c * s) ^ 2 = 4 * c ^ 2 * s ^ 2 := by ring
      _ = 4 * ((1 + u) / 2) * ((1 - u) / 2) := by rw [hc2, hs2]
      _ = 1 - u ^ 2 := by ring
      _ = v ^ 2 := by linarith
  have hprod : 2 * c * s = v := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hprod_sq with h | h
    · exact h
    · by_cases hv : 0 ≤ v
      · have hnn : 0 ≤ 2 * c * s := by simp only [s, hv, ↓reduceIte]; positivity
        linarith
      · have hnp : 2 * c * s ≤ 0 := by
          simp only [s, hv, ↓reduceIte]
          have : 0 ≤ 2 * c * s0 := by positivity
          linarith
        linarith [not_le.mp hv]
  refine ⟨⟨c, s⟩, ?_, ?_, ?_⟩
  · rw [Complex.normSq_apply]; dsimp; linarith
  · simp only [sq, Complex.mul_re]; linarith
  · simp only [sq, Complex.mul_im]; linarith

/-- Helper: quadratic non-negativity on `[-1, 1]` implies non-negativity at the interior minimum
`-k / a` whenever `|k| < a` (Section 3.1 of arXiv:2611.05475). -/
private lemma quad_interior_min_nonneg {a k c : ℝ}
    (hquad : ∀ u : ℝ, -1 ≤ u → u ≤ 1 → 0 ≤ a * u ^ 2 + 2 * k * u + c)
    (ha : |k| < a) :
    0 ≤ c - k ^ 2 / a := by
  have ha_pos : 0 < a := lt_of_le_of_lt (abs_nonneg k) ha
  have hka : -a < k ∧ k < a := abs_lt.mp ha
  have hu_ge : -1 ≤ -k / a := by rw [le_div_iff₀ ha_pos]; linarith
  have hu_le : -k / a ≤ 1 := by rw [div_le_iff₀ ha_pos]; linarith
  have hval := hquad (-k / a) hu_ge hu_le
  have hid : a * (-k / a) ^ 2 + 2 * k * (-k / a) + c = c - k ^ 2 / a := by
    field_simp [ha_pos.ne']; ring
  linarith

private lemma ofReal_sqrt_sq {x : ℝ} (hx : 0 ≤ x) :
    (↑(Real.sqrt x) : ℂ) * (↑(Real.sqrt x) : ℂ) = (x : ℂ) := by
  rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt hx]

/-- Evaluation of `quarticTerm` at `t`-path 1 (ansatz Eq. (16), values Eqs. (17)–(18) of arXiv:2611.05475). -/
private lemma quarticTerm_tPath1 (par : PotentialParameters) {u : ℝ} (h1 : -1 ≤ u) (h2 : u ≤ 1) :
    let sp : ℂ := ↑(Real.sqrt (1 + u))
    let sm : ℂ := ↑(Real.sqrt (1 - u))
    let H : ThreeHiggsDoublet :=
      ⟨!₂[omega * sp, sm], !₂[omega ^ 2 * sp, sm], !₂[sp, sm]⟩
    quarticTerm par H =
      12 * ((9 * par.Λ₁ + 3 * par.Λ₂ - 3 * Real.sqrt 3 * par.Λ₄) / 16 * u ^ 2
        + 2 * ((-3 * par.Λ₁ + 3 * par.Λ₂ - Real.sqrt 3 * par.Λ₄) / 16) * u
        + (par.Λ₀ + (par.Λ₁ + 3 * par.Λ₂ + Real.sqrt 3 * par.Λ₄) / 16)) := by
  intro sp sm H
  have hsp : Real.sqrt (1 + u) ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
  have hsm : Real.sqrt (1 - u) ^ 2 = 1 - u := Real.sq_sqrt (by linarith)
  have hsp_c : sp * sp = ((1 + u : ℝ) : ℂ) := ofReal_sqrt_sq (by linarith)
  have hsm_c : sm * sm = ((1 - u : ℝ) : ℂ) := ofReal_sqrt_sq (by linarith)
  have hΦ1 : ‖H.Φ1‖ ^ 2 = 2 := by
    simp only [H, sp, sm, norm_sq_vec2, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, omega_re, omega_im]
    nlinarith [hsp, hsm, sq_sqrt_three]
  have hΦ2 : ‖H.Φ2‖ ^ 2 = 2 := by
    simp only [H, sp, sm, norm_sq_vec2, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, omega_sq_re, omega_sq_im]
    nlinarith [hsp, hsm, sq_sqrt_three]
  have hΦ3 : ‖H.Φ3‖ ^ 2 = 2 := by
    simp only [H, sp, sm, norm_sq_vec2, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [hsp, hsm]
  have hN : H.N = 6 := by unfold N; linarith
  have hQ : H.Q = 12 := by unfold Q; nlinarith
  -- Compute the common off-diagonal inner product `z = A₁₂ = A₂₃ = A₃₁ = (1 - u) + ω (1 + u)`
  let z : ℂ := ((1 - u : ℝ) : ℂ) + omega * ((1 + u : ℝ) : ℂ)
  have hA01 : H.A 0 1 = z := by
    simp only [A, H, doublet_zero, doublet_one, inner_vec2, map_mul, Complex.conj_ofReal, sp, sm]
    rw [← omega_sq_eq_conj]
    calc omega ^ 2 * ↑(Real.sqrt (1 + u)) * (omega ^ 2 * ↑(Real.sqrt (1 + u))) +
            ↑(Real.sqrt (1 - u)) * ↑(Real.sqrt (1 - u))
        = (omega ^ 3 * omega) * (sp * sp) + (sm * sm) := by ring
      _ = z := by rw [omega_cube, hsp_c, hsm_c]; dsimp [z]; ring
  have hA12 : H.A 1 2 = z := by
    simp only [A, H, doublet_one, doublet_two, inner_vec2, map_mul, map_pow, Complex.conj_ofReal,
      sp, sm]
    rw [← omega_sq_eq_conj]
    calc (omega ^ 2) ^ 2 * ↑(Real.sqrt (1 + u)) * ↑(Real.sqrt (1 + u)) +
            ↑(Real.sqrt (1 - u)) * ↑(Real.sqrt (1 - u))
        = (omega ^ 3 * omega) * (sp * sp) + (sm * sm) := by ring
      _ = z := by rw [omega_cube, hsp_c, hsm_c]; dsimp [z]; ring
  have hA20 : H.A 2 0 = z := by
    simp only [A, H, doublet_two, doublet_zero, inner_vec2, Complex.conj_ofReal, sp, sm]
    calc ↑(Real.sqrt (1 + u)) * (omega * ↑(Real.sqrt (1 + u))) +
            ↑(Real.sqrt (1 - u)) * ↑(Real.sqrt (1 - u))
        = omega * (sp * sp) + (sm * sm) := by ring
      _ = z := by rw [hsp_c, hsm_c]; dsimp [z]; ring
  have hz_re : z.re = (1 - 3 * u) / 2 := by
    simp only [z, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      omega_re, omega_im]
    ring
  have hz_im : z.im = Real.sqrt 3 * (1 + u) / 2 := by
    simp only [z, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      omega_re, omega_im]
    ring
  have hR : H.R = 3 * (3 * u ^ 2 + 1) := by
    have h02 : Complex.normSq (H.A 0 2) = Complex.normSq (H.A 2 0) := by
      rw [← H.A_conj_symm 2 0, Complex.normSq_conj]
    rw [R, h02, hA01, hA12, hA20, Complex.normSq_apply, hz_re, hz_im]
    nlinarith [sq_sqrt_three]
  have hSre : (S H).re = 3 * (3 * u ^ 2 - 6 * u - 1) / 2 := by
    rw [S, hA01, hA12, hA20]
    simp only [sq, Complex.add_re, Complex.mul_re, hz_re, hz_im]
    nlinarith [sq_sqrt_three]
  have hSim : (S H).im = 3 * Real.sqrt 3 * (-3 * u ^ 2 - 2 * u + 1) / 2 := by
    rw [S, hA01, hA12, hA20]
    simp only [sq, Complex.add_im, Complex.mul_im, hz_re, hz_im]
    ring
  rw [quarticTerm_eq_invariants, hN, hQ, hR, hSre, hSim]
  ring

/-- Swapping `Φ₁ ↔ Φ₂` preserves `N, Q, R` and conjugates `S`, i.e. flips `Λ₄ ↦ -Λ₄`
(Section 3.2.2 of arXiv:2611.05475). -/
private lemma quarticTerm_swap12 (par : PotentialParameters) (H : ThreeHiggsDoublet) :
    quarticTerm par ⟨H.Φ2, H.Φ1, H.Φ3⟩ =
      quarticTerm ⟨par.μ, par.Λ₀, par.Λ₁, par.Λ₂, par.Λ₃, -par.Λ₄⟩ H := by
  let H' : ThreeHiggsDoublet := ⟨H.Φ2, H.Φ1, H.Φ3⟩
  have hN : H'.N = H.N := by simp only [N, H']; ring
  have hQ : H'.Q = H.Q := by simp only [Q, H']; ring
  have hR : H'.R = H.R := by
    simp only [R, A, H', doublet_zero, doublet_one, doublet_two]
    have h1 : Complex.normSq ⟪H.Φ2, H.Φ1⟫_ℂ = Complex.normSq ⟪H.Φ1, H.Φ2⟫_ℂ := by
      rw [← inner_conj_symm H.Φ1 H.Φ2, Complex.normSq_conj]
    rw [h1]; ring
  have hS : S H' = starRingEnd ℂ (S H) := by
    simp only [S, A, H', doublet_zero, doublet_one, doublet_two, map_add, map_pow,
      inner_conj_symm]
    ring
  rw [quarticTerm_eq_invariants, quarticTerm_eq_invariants, hN, hQ, hR, hS]
  simp only [Complex.conj_re, Complex.conj_im]
  ring

/-- Evaluation of `quarticTerm` at `t`-path 3 (Eqs. (26)–(28) of arXiv:2611.05475). -/
private lemma quarticTerm_tPath3 (par : PotentialParameters) {u : ℝ} (h1 : -1 ≤ u) (h2 : u ≤ 1) :
    let sp : ℂ := ↑(Real.sqrt (1 + u))
    let sm : ℂ := ↑(Real.sqrt (1 - u))
    let H : ThreeHiggsDoublet :=
      ⟨!₂[omega ^ 2 * sp, omega * sm], !₂[omega * sp, omega ^ 2 * sm], !₂[sp, sm]⟩
    quarticTerm par H =
      12 * ((3 * par.Λ₂ / 4) * u ^ 2
        + 2 * (Real.sqrt 3 * par.Λ₄ / 8) * u
        + (par.Λ₀ + par.Λ₁ / 4)) := by
  intro sp sm H
  have hsp : Real.sqrt (1 + u) ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
  have hsm : Real.sqrt (1 - u) ^ 2 = 1 - u := Real.sq_sqrt (by linarith)
  have hsp_c : sp * sp = ((1 + u : ℝ) : ℂ) := ofReal_sqrt_sq (by linarith)
  have hsm_c : sm * sm = ((1 - u : ℝ) : ℂ) := ofReal_sqrt_sq (by linarith)
  have hΦ1 : ‖H.Φ1‖ ^ 2 = 2 := by
    simp only [H, sp, sm, norm_sq_vec2, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, omega_re, omega_im, omega_sq_re, omega_sq_im]
    nlinarith [hsp, hsm, sq_sqrt_three]
  have hΦ2 : ‖H.Φ2‖ ^ 2 = 2 := by
    simp only [H, sp, sm, norm_sq_vec2, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, omega_re, omega_im, omega_sq_re, omega_sq_im]
    nlinarith [hsp, hsm, sq_sqrt_three]
  have hΦ3 : ‖H.Φ3‖ ^ 2 = 2 := by
    simp only [H, sp, sm, norm_sq_vec2, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [hsp, hsm]
  have hN : H.N = 6 := by unfold N; linarith
  have hQ : H.Q = 12 := by unfold Q; nlinarith
  -- Compute common inner product `z = A₁₂ = A₂₃ = A₃₁ = ω² (1 + u) + ω (1 - u) = -1 - i u √3`
  let z : ℂ := omega ^ 2 * ((1 + u : ℝ) : ℂ) + omega * ((1 - u : ℝ) : ℂ)
  have hA01 : H.A 0 1 = z := by
    simp only [A, H, doublet_zero, doublet_one, inner_vec2, map_mul, map_pow, Complex.conj_ofReal,
      sp, sm]
    rw [← omega_sq_eq_conj]
    calc (omega ^ 2) ^ 2 * ↑(Real.sqrt (1 + u)) * (omega * ↑(Real.sqrt (1 + u))) +
            omega ^ 2 * ↑(Real.sqrt (1 - u)) * (omega ^ 2 * ↑(Real.sqrt (1 - u)))
        = (omega ^ 3 * omega ^ 2) * (sp * sp) + (omega ^ 3 * omega) * (sm * sm) := by ring
      _ = z := by rw [omega_cube, hsp_c, hsm_c]; dsimp [z]; ring
  have hA12 : H.A 1 2 = z := by
    simp only [A, H, doublet_one, doublet_two, inner_vec2, map_mul, map_pow, Complex.conj_ofReal,
      sp, sm]
    rw [← omega_sq_eq_conj]
    calc omega ^ 2 * ↑(Real.sqrt (1 + u)) * ↑(Real.sqrt (1 + u)) +
            (omega ^ 2) ^ 2 * ↑(Real.sqrt (1 - u)) * ↑(Real.sqrt (1 - u))
        = omega ^ 2 * (sp * sp) + (omega ^ 3 * omega) * (sm * sm) := by ring
      _ = z := by rw [omega_cube, hsp_c, hsm_c]; dsimp [z]; ring
  have hA20 : H.A 2 0 = z := by
    simp only [A, H, doublet_two, doublet_zero, inner_vec2, Complex.conj_ofReal, sp, sm]
    calc ↑(Real.sqrt (1 + u)) * (omega ^ 2 * ↑(Real.sqrt (1 + u))) +
            ↑(Real.sqrt (1 - u)) * (omega * ↑(Real.sqrt (1 - u)))
        = omega ^ 2 * (sp * sp) + omega * (sm * sm) := by ring
      _ = z := by rw [hsp_c, hsm_c]
  have hz_re : z.re = -1 := by
    simp only [z, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      omega_re, omega_im, omega_sq_re, omega_sq_im]
    ring
  have hz_im : z.im = -(Real.sqrt 3 * u) := by
    simp only [z, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      omega_re, omega_im, omega_sq_re, omega_sq_im]
    ring
  have hR : H.R = 3 * (3 * u ^ 2 + 1) := by
    have h02 : Complex.normSq (H.A 0 2) = Complex.normSq (H.A 2 0) := by
      rw [← H.A_conj_symm 2 0, Complex.normSq_conj]
    rw [R, h02, hA01, hA12, hA20, Complex.normSq_apply, hz_re, hz_im]
    nlinarith [sq_sqrt_three]
  have hSre : (S H).re = 3 * (-3 * u ^ 2 + 1) := by
    rw [S, hA01, hA12, hA20]
    simp only [sq, Complex.add_re, Complex.mul_re, hz_re, hz_im]
    nlinarith [sq_sqrt_three]
  have hSim : (S H).im = 6 * Real.sqrt 3 * u := by
    rw [S, hA01, hA12, hA20]
    simp only [sq, Complex.add_im, Complex.mul_im, hz_re, hz_im]
    ring
  rw [quarticTerm_eq_invariants, hN, hQ, hR, hSre, hSim]
  ring

/-- Evaluation of `quarticTerm` along a `q`-path (ansatz Eq. (33), values Eqs. (34)–(36) of arXiv:2611.05475) for any
unit complex number `ζ` (`|ζ|² = 1`) and `u ∈ [-1, 1]`. -/
private lemma quarticTerm_qPath (par : PotentialParameters) (ζ : ℂ)
    (hζ : Complex.normSq ζ = 1) {u : ℝ} (h1 : -1 ≤ u) (h2 : u ≤ 1) :
    let sp : ℂ := ↑(Real.sqrt (1 + u))
    let sm : ℂ := ↑(Real.sqrt (2 * (1 - u)))
    let H : ThreeHiggsDoublet := ⟨!₂[0, sm], !₂[sp, 0], !₂[ζ * sp, 0]⟩
    let sVal : ℝ := (par.Λ₁ * (1 + (ζ ^ 2).re) + par.Λ₂ * (1 - (ζ ^ 2).re) +
        par.Λ₄ * (ζ ^ 2).im) / 2
    quarticTerm par H =
      (16 / 3) * (((9 * par.Λ₃ + 3 * sVal) / 16) * u ^ 2
        + 2 * ((-3 * par.Λ₃ + 3 * sVal) / 16) * u
        + (par.Λ₀ + (par.Λ₃ + 3 * sVal) / 16)) := by
  intro sp sm H sVal
  have hsp : Real.sqrt (1 + u) ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
  have hsm : Real.sqrt (2 * (1 - u)) ^ 2 = 2 * (1 - u) := Real.sq_sqrt (by linarith)
  have hsp_c : sp * sp = ((1 + u : ℝ) : ℂ) := ofReal_sqrt_sq (by linarith)
  have hζ_norm : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    rw [Complex.normSq_apply] at hζ; linarith
  have hΦ1 : ‖H.Φ1‖ ^ 2 = 2 * (1 - u) := by
    simp only [H, sm, norm_sq_vec2, Complex.zero_re, Complex.zero_im,
      Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [hsm]
  have hΦ2 : ‖H.Φ2‖ ^ 2 = 1 + u := by
    simp only [H, sp, norm_sq_vec2, Complex.zero_re, Complex.zero_im,
      Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [hsp]
  have hΦ3 : ‖H.Φ3‖ ^ 2 = 1 + u := by
    simp only [H, sp, norm_sq_vec2, Complex.zero_re, Complex.zero_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [hsp, hζ_norm]
  have hN : H.N = 4 := by unfold N; linarith
  have hQ : H.Q = -3 * u ^ 2 + 2 * u + 5 := by unfold Q; nlinarith
  have hA01 : H.A 0 1 = 0 := by simp [A, H, inner_vec2]
  have hA02 : H.A 0 2 = 0 := by simp [A, H, inner_vec2]
  have hA20 : H.A 2 0 = 0 := by simp [A, H, inner_vec2]
  have hA12 : H.A 1 2 = ζ * ((1 + u : ℝ) : ℂ) := by
    simp only [A, H, doublet_one, doublet_two, inner_vec2, map_zero, zero_mul, add_zero,
      Complex.conj_ofReal, sp]
    calc ↑(Real.sqrt (1 + u)) * (ζ * ↑(Real.sqrt (1 + u)))
        = ζ * (sp * sp) := by ring
      _ = ζ * ((1 + u : ℝ) : ℂ) := by rw [hsp_c]
  have hR : H.R = (1 + u) ^ 2 := by
    rw [R, hA01, hA02, hA12, Complex.normSq_zero, zero_add, zero_add,
      map_mul, hζ, one_mul, Complex.normSq_ofReal]
    ring
  have hS : S H = ζ ^ 2 * (((1 + u) ^ 2 : ℝ) : ℂ) := by
    rw [S, hA01, hA20, hA12]
    push_cast; ring
  have hSre : (S H).re = (1 + u) ^ 2 * (ζ ^ 2).re := by
    rw [hS, Complex.re_mul_ofReal]; ring
  have hSim : (S H).im = (1 + u) ^ 2 * (ζ ^ 2).im := by
    rw [hS, Complex.im_mul_ofReal]; ring
  rw [quarticTerm_eq_invariants, hN, hQ, hR, hSre, hSim]
  dsimp [sVal]
  ring

/-- Necessity of condition (47) from the `q`-paths (Section 3.3 of arXiv:2611.05475). -/
private lemma lavouraMilagre_47_of_nonneg (par : PotentialParameters)
    (h43e : 0 ≤ par.Λ₀ + par.Λ₃ / 4)
    (hqPath_unit : ∀ (u0 v0 : ℝ), u0 ^ 2 + v0 ^ 2 = 1 →
      ∀ u : ℝ, -1 ≤ u → u ≤ 1 →
        let sVal := (par.Λ₁ + par.Λ₂ + (par.Λ₁ - par.Λ₂) * u0 + par.Λ₄ * v0) / 2;
        0 ≤ ((9 * par.Λ₃ + 3 * sVal) / 16) * u ^ 2
          + 2 * ((-3 * par.Λ₃ + 3 * sVal) / 16) * u
          + (par.Λ₀ + (par.Λ₃ + 3 * sVal) / 16)) :
    max 0 (2 * par.Λ₀) - par.Λ₃ < 0 →
      ¬ (max (-par.Λ₁ - par.Λ₂ - 2 * par.Λ₃)
          (par.Λ₁ + par.Λ₂ + 6 * par.Λ₀ * par.Λ₃ / (par.Λ₀ + par.Λ₃)) -
          R_param par.Λ₁ par.Λ₂ par.Λ₄ < 0) := by
  intro hL3 hbad
  have hL3_pos : 0 < par.Λ₃ := by linarith [le_max_left (0 : ℝ) (2 * par.Λ₀)]
  have h2L0_lt : 2 * par.Λ₀ < par.Λ₃ := by linarith [le_max_right (0 : ℝ) (2 * par.Λ₀)]
  have hL0L3_pos : 0 < par.Λ₀ + par.Λ₃ := by linarith
  set R := R_param par.Λ₁ par.Λ₂ par.Λ₄
  have hlow_lt : -par.Λ₃ < (par.Λ₁ + par.Λ₂ + R) / 2 := by
    have := lt_of_le_of_lt (le_max_left _ _) (sub_lt_zero.mp hbad)
    linarith
  have hhigh_gt : (par.Λ₁ + par.Λ₂ - R) / 2 < -3 * par.Λ₀ * par.Λ₃ / (par.Λ₀ + par.Λ₃) := by
    have := lt_of_le_of_lt (le_max_right _ _) (sub_lt_zero.mp hbad)
    have h6 : 6 * par.Λ₀ * par.Λ₃ / (par.Λ₀ + par.Λ₃) =
        -2 * (-3 * par.Λ₀ * par.Λ₃ / (par.Λ₀ + par.Λ₃)) := by ring
    linarith
  have hinterval_nonempty : -par.Λ₃ < -3 * par.Λ₀ * par.Λ₃ / (par.Λ₀ + par.Λ₃) := by
    rw [lt_div_iff₀ hL0L3_pos]
    nlinarith
  have hcontra : ∀ (u0 v0 : ℝ), u0 ^ 2 + v0 ^ 2 = 1 →
      let s_t := (par.Λ₁ + par.Λ₂ + (par.Λ₁ - par.Λ₂) * u0 + par.Λ₄ * v0) / 2;
      -par.Λ₃ < s_t → s_t < -3 * par.Λ₀ * par.Λ₃ / (par.Λ₀ + par.Λ₃) → False := by
    intro u0 v0 huv s_t hst_lo hst_hi
    have hquad := hqPath_unit u0 v0 huv
    have hlt : |(-3 * par.Λ₃ + 3 * s_t) / 16| < (9 * par.Λ₃ + 3 * s_t) / 16 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      rw [div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 16), abs_lt]
      constructor <;> linarith
    have hmin := quad_interior_min_nonneg hquad hlt
    have hden_pos : 0 < 3 * par.Λ₃ + s_t := by linarith
    have hid : par.Λ₀ + (par.Λ₃ + 3 * s_t) / 16 -
        ((-3 * par.Λ₃ + 3 * s_t) / 16) ^ 2 / ((9 * par.Λ₃ + 3 * s_t) / 16) =
        ((par.Λ₀ + par.Λ₃) * s_t + 3 * par.Λ₀ * par.Λ₃) / (3 * par.Λ₃ + s_t) := by
      set D := 3 * par.Λ₃ + s_t
      have hD3 : (9 * par.Λ₃ + 3 * s_t) / 16 = 3 * D / 16 := by dsimp [D]; ring
      rw [hD3]
      apply mul_left_cancel₀ (show 48 * D ≠ 0 by positivity)
      have h1 : 48 * D * (((-3 * par.Λ₃ + 3 * s_t) / 16) ^ 2 / (3 * D / 16)) =
          (-3 * par.Λ₃ + 3 * s_t) ^ 2 := by
        have h3D : 3 * D / 16 ≠ 0 := by positivity
        have hfac : 48 * D = 256 * (3 * D / 16) := by ring
        rw [hfac, mul_assoc, mul_div_cancel₀ _ h3D]; ring
      have h2 : 48 * D * (((par.Λ₀ + par.Λ₃) * s_t + 3 * par.Λ₀ * par.Λ₃) / D) =
          48 * ((par.Λ₀ + par.Λ₃) * s_t + 3 * par.Λ₀ * par.Λ₃) := by
        rw [mul_assoc, mul_div_cancel₀ _ hden_pos.ne']
      rw [mul_sub, h1, h2]
      dsimp [D]; ring
    have hnum_nn : 0 ≤ (par.Λ₀ + par.Λ₃) * s_t + 3 * par.Λ₀ * par.Λ₃ := by
      rw [hid, le_div_iff₀ hden_pos] at hmin
      linarith
    have hhi_mul : (par.Λ₀ + par.Λ₃) * s_t < -3 * par.Λ₀ * par.Λ₃ := by
      have := (lt_div_iff₀ hL0L3_pos).mp hst_hi
      linarith
    linarith
  by_cases hR : R = 0
  · have hsum0 : (par.Λ₁ - par.Λ₂) ^ 2 + par.Λ₄ ^ 2 = 0 := by
      have hsq : R ^ 2 = (par.Λ₁ - par.Λ₂) ^ 2 + par.Λ₄ ^ 2 := Real.sq_sqrt (by positivity)
      nlinarith
    have h12 : par.Λ₁ = par.Λ₂ := by nlinarith [sq_nonneg (par.Λ₁ - par.Λ₂), sq_nonneg par.Λ₄]
    have h4 : par.Λ₄ = 0 := by nlinarith [sq_nonneg (par.Λ₁ - par.Λ₂), sq_nonneg par.Λ₄]
    refine hcontra 1 0 (by norm_num) ?_ ?_
    · rw [h12, h4]; rw [hR, h12] at hlow_lt; linarith
    · rw [h12, h4]; rw [hR, h12] at hhigh_gt; linarith
  · have hRpos : 0 < R := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR)
    have hRne : R ≠ 0 := hRpos.ne'
    have hRsq : R ^ 2 = (par.Λ₁ - par.Λ₂) ^ 2 + par.Λ₄ ^ 2 := Real.sq_sqrt (by positivity)
    set lo : ℝ := max (-par.Λ₃) ((par.Λ₁ + par.Λ₂ - R) / 2)
    set hi : ℝ := min (-3 * par.Λ₀ * par.Λ₃ / (par.Λ₀ + par.Λ₃)) ((par.Λ₁ + par.Λ₂ + R) / 2)
    have hlo_lt_hi : lo < hi := by
      simp only [lo, hi, lt_min_iff, max_lt_iff]
      exact ⟨⟨hinterval_nonempty, hhigh_gt⟩, ⟨hlow_lt, by linarith⟩⟩
    let s_target : ℝ := (lo + hi) / 2
    have hst_gt_lo : lo < s_target := by dsimp [s_target]; linarith
    have hst_lt_hi : s_target < hi := by dsimp [s_target]; linarith
    have hst_lo : -par.Λ₃ < s_target := lt_of_le_of_lt (le_max_left _ _) hst_gt_lo
    have hst_hi : s_target < -3 * par.Λ₀ * par.Λ₃ / (par.Λ₀ + par.Λ₃) :=
      lt_of_lt_of_le hst_lt_hi (min_le_left _ _)
    have hst_rlo : (par.Λ₁ + par.Λ₂ - R) / 2 ≤ s_target :=
      (lt_of_le_of_lt (le_max_right _ _) hst_gt_lo).le
    have hst_rhi : s_target ≤ (par.Λ₁ + par.Λ₂ + R) / 2 :=
      (lt_of_lt_of_le hst_lt_hi (min_le_right _ _)).le
    let t : ℝ := (2 * s_target - (par.Λ₁ + par.Λ₂)) / R
    have ht_ge : -1 ≤ t := by dsimp [t]; rw [le_div_iff₀ hRpos]; linarith
    have ht_le : t ≤ 1 := by dsimp [t]; rw [div_le_iff₀ hRpos]; linarith
    have h1t2 : 0 ≤ 1 - t ^ 2 := by nlinarith
    let r : ℝ := Real.sqrt (1 - t ^ 2)
    have hr2 : r ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t2
    let e1 : ℝ := (par.Λ₁ - par.Λ₂) / R
    let e2 : ℝ := par.Λ₄ / R
    have he12 : e1 ^ 2 + e2 ^ 2 = 1 := by
      apply mul_left_cancel₀ (show R ^ 2 ≠ 0 by positivity)
      have h1 : R ^ 2 * e1 ^ 2 = (par.Λ₁ - par.Λ₂) ^ 2 := by
        dsimp [e1]; rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hRne)]
      have h2 : R ^ 2 * e2 ^ 2 = par.Λ₄ ^ 2 := by
        dsimp [e2]; rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hRne)]
      rw [mul_add, h1, h2]; linarith
    let u0 : ℝ := t * e1 - r * e2
    let v0 : ℝ := t * e2 + r * e1
    have huv : u0 ^ 2 + v0 ^ 2 = 1 := by
      have : u0 ^ 2 + v0 ^ 2 = (t ^ 2 + r ^ 2) * (e1 ^ 2 + e2 ^ 2) := by
        dsimp [u0, v0]; ring
      rw [this, hr2, he12]; ring
    have hst_eq : (par.Λ₁ + par.Λ₂ + (par.Λ₁ - par.Λ₂) * u0 + par.Λ₄ * v0) / 2 = s_target := by
      have hlin : (par.Λ₁ - par.Λ₂) * u0 + par.Λ₄ * v0 = R * t := by
        have hl1 : par.Λ₁ - par.Λ₂ = R * e1 := by dsimp [e1]; rw [mul_div_cancel₀ _ hRne]
        have hl2 : par.Λ₄ = R * e2 := by dsimp [e2]; rw [mul_div_cancel₀ _ hRne]
        rw [hl1, hl2]
        have : R * e1 * u0 + R * e2 * v0 = R * t * (e1 ^ 2 + e2 ^ 2) := by
          dsimp [u0, v0]; ring
        rw [this, he12, mul_one]
      have hRt : R * t = 2 * s_target - (par.Λ₁ + par.Λ₂) := by
        dsimp [t]; rw [mul_div_cancel₀ _ hRne]
      linarith
    exact hcontra u0 v0 huv (by rw [hst_eq]; exact hst_lo) (by rw [hst_eq]; exact hst_hi)

/-- **Full Necessity Theorem for the `A₄` BFB Conjecture**:
if `0 ≤ quarticTerm par H` for all `H : ThreeHiggsDoublet`, then all conjectured conditions
(43a)–(47b) of Lavoura and Milagre (arXiv:2611.05475) hold. -/
theorem quarticTerm_nonneg_imp_lavouraMilagre (par : PotentialParameters)
    (hV : ∀ H : ThreeHiggsDoublet, 0 ≤ quarticTerm par H) :
    LavouraMilagreConditions par := by
  -- (43a): neutral vertex A: (0,1), (0,0), (0,0) -> V₄ = (Λ₀ + Λ₃) / 3
  have h43a : 0 ≤ par.Λ₀ + par.Λ₃ := by
    let HA : ThreeHiggsDoublet := ⟨!₂[0, 1], !₂[0, 0], !₂[0, 0]⟩
    have h := hV HA
    have hN : HA.N = 1 := by simp [HA, N, norm_sq_vec2]
    have hQ : HA.Q = 0 := by simp [HA, Q, norm_sq_vec2]
    have hR : HA.R = 0 := by simp [HA, R, A, inner_vec2]
    have hS : S HA = 0 := by simp [HA, S, A, inner_vec2]
    rw [quarticTerm_eq_invariants, hN, hQ, hR, hS] at h
    simp only [one_pow, mul_one, mul_zero, sub_zero, add_zero, Complex.zero_re, Complex.zero_im] at h
    linarith
  -- (43b): neutral vertex B (t-path 1 at u = -1)
  have h43b : 0 ≤ par.Λ₀ + par.Λ₁ := by
    have h := hV ⟨!₂[omega * ↑(Real.sqrt (1 + (-1))), ↑(Real.sqrt (1 - (-1)))],
                  !₂[omega ^ 2 * ↑(Real.sqrt (1 + (-1))), ↑(Real.sqrt (1 - (-1)))],
                  !₂[↑(Real.sqrt (1 + (-1))), ↑(Real.sqrt (1 - (-1)))]⟩
    rw [quarticTerm_tPath1 par (by norm_num) (by norm_num)] at h
    linarith
  -- (43c): neutral vertices C' (t-path 1 at u = 1) and C (t-path 2 at u = 1)
  have h43c_minus : 0 ≤ par.Λ₀ + (par.Λ₁ + 3 * par.Λ₂ - Real.sqrt 3 * par.Λ₄) / 4 := by
    have h := hV ⟨!₂[omega * ↑(Real.sqrt (1 + 1)), ↑(Real.sqrt (1 - 1))],
                  !₂[omega ^ 2 * ↑(Real.sqrt (1 + 1)), ↑(Real.sqrt (1 - 1))],
                  !₂[↑(Real.sqrt (1 + 1)), ↑(Real.sqrt (1 - 1))]⟩
    rw [quarticTerm_tPath1 par (by norm_num) (by norm_num)] at h
    linarith
  have h43c_plus : 0 ≤ par.Λ₀ + (par.Λ₁ + 3 * par.Λ₂ + Real.sqrt 3 * par.Λ₄) / 4 := by
    have hV_flip : ∀ H, 0 ≤ quarticTerm ⟨par.μ, par.Λ₀, par.Λ₁, par.Λ₂, par.Λ₃, -par.Λ₄⟩ H := by
      intro H; rw [← quarticTerm_swap12]; exact hV _
    have h := hV_flip ⟨!₂[omega * ↑(Real.sqrt (1 + 1)), ↑(Real.sqrt (1 - 1))],
                       !₂[omega ^ 2 * ↑(Real.sqrt (1 + 1)), ↑(Real.sqrt (1 - 1))],
                       !₂[↑(Real.sqrt (1 + 1)), ↑(Real.sqrt (1 - 1))]⟩
    rw [quarticTerm_tPath1 ⟨par.μ, par.Λ₀, par.Λ₁, par.Λ₂, par.Λ₃, -par.Λ₄⟩
      (by norm_num) (by norm_num)] at h
    dsimp at h
    linarith
  have h43c : 0 ≤ par.Λ₀ + (par.Λ₁ + 3 * par.Λ₂ - Real.sqrt 3 * |par.Λ₄|) / 4 := by
    rcases le_or_gt 0 par.Λ₄ with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_neg h]; linarith
  -- Helper: any unit (u0, v0) gives sVal = (Λ₁ + Λ₂ + (Λ₁ - Λ₂) u0 + Λ₄ v0) / 2 along q-path
  have hqPath_unit : ∀ (u0 v0 : ℝ), u0 ^ 2 + v0 ^ 2 = 1 →
      ∀ u : ℝ, -1 ≤ u → u ≤ 1 →
        let sVal := (par.Λ₁ + par.Λ₂ + (par.Λ₁ - par.Λ₂) * u0 + par.Λ₄ * v0) / 2;
        0 ≤ ((9 * par.Λ₃ + 3 * sVal) / 16) * u ^ 2
          + 2 * ((-3 * par.Λ₃ + 3 * sVal) / 16) * u
          + (par.Λ₀ + (par.Λ₃ + 3 * sVal) / 16) := by
    intro u0 v0 huv u hu1 hu2
    obtain ⟨ζ, hζ, hζre, hζim⟩ := exists_unit_sq_eq u0 v0 huv
    have h := hV ⟨!₂[0, ↑(Real.sqrt (2 * (1 - u)))],
                  !₂[↑(Real.sqrt (1 + u)), 0],
                  !₂[ζ * ↑(Real.sqrt (1 + u)), 0]⟩
    rw [quarticTerm_qPath par ζ hζ hu1 hu2, hζre, hζim] at h
    have hs_eq : (par.Λ₁ * (1 + u0) + par.Λ₂ * (1 - u0) + par.Λ₄ * v0) / 2 =
        (par.Λ₁ + par.Λ₂ + (par.Λ₁ - par.Λ₂) * u0 + par.Λ₄ * v0) / 2 := by ring
    dsimp only at h ⊢
    rw [hs_eq] at h
    linarith
  -- (43d): circumference D (q-path at u = 1, minimizing sVal to (Λ₁ + Λ₂ - R) / 2)
  have h43d : 0 ≤ par.Λ₀ + par.Λ₃ / 4 +
      3 * (par.Λ₁ + par.Λ₂ - R_param par.Λ₁ par.Λ₂ par.Λ₄) / 8 := by
    set R := R_param par.Λ₁ par.Λ₂ par.Λ₄
    by_cases hR : R = 0
    · have hsum0 : (par.Λ₁ - par.Λ₂) ^ 2 + par.Λ₄ ^ 2 = 0 := by
        have hsq : R ^ 2 = (par.Λ₁ - par.Λ₂) ^ 2 + par.Λ₄ ^ 2 :=
          Real.sq_sqrt (by positivity)
        nlinarith
      have h12 : par.Λ₁ = par.Λ₂ := by nlinarith [sq_nonneg (par.Λ₁ - par.Λ₂), sq_nonneg par.Λ₄]
      have h4 : par.Λ₄ = 0 := by nlinarith [sq_nonneg (par.Λ₁ - par.Λ₂), sq_nonneg par.Λ₄]
      have hq := hqPath_unit 1 0 (by norm_num) 1 (by norm_num) (by norm_num)
      dsimp only at hq
      rw [h12, h4] at hq
      rw [hR, h12]
      linarith
    · have hRpos : 0 < R := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR)
      have hRne : R ≠ 0 := hRpos.ne'
      have hRsq : R ^ 2 = (par.Λ₁ - par.Λ₂) ^ 2 + par.Λ₄ ^ 2 := Real.sq_sqrt (by positivity)
      have huv : (-(par.Λ₁ - par.Λ₂) / R) ^ 2 + (-par.Λ₄ / R) ^ 2 = 1 := by
        field_simp; linarith
      have hq := hqPath_unit (-(par.Λ₁ - par.Λ₂) / R) (-par.Λ₄ / R) huv 1
        (by norm_num) (by norm_num)
      dsimp only at hq
      have hsval : (par.Λ₁ + par.Λ₂ + (par.Λ₁ - par.Λ₂) * (-(par.Λ₁ - par.Λ₂) / R) +
          par.Λ₄ * (-par.Λ₄ / R)) / 2 = (par.Λ₁ + par.Λ₂ - R) / 2 := by
        field_simp; nlinarith
      rw [hsval] at hq
      linarith
  -- (43e): charge-breaking vertex Ā: (0,1), (1,0), (0,0) -> V₄ = (4/3)(Λ₀ + Λ₃/4)
  have h43e : 0 ≤ par.Λ₀ + par.Λ₃ / 4 := by
    let HoA : ThreeHiggsDoublet := ⟨!₂[0, 1], !₂[1, 0], !₂[0, 0]⟩
    have h := hV HoA
    have hN : HoA.N = 2 := by simp [HoA, N, norm_sq_vec2]; ring
    have hQ : HoA.Q = 1 := by simp [HoA, Q, norm_sq_vec2]
    have hR : HoA.R = 0 := by simp [HoA, R, A, inner_vec2]
    have hS : S HoA = 0 := by simp [HoA, S, A, inner_vec2]
    rw [quarticTerm_eq_invariants, hN, hQ, hR, hS] at h
    simp only [mul_zero, add_zero, Complex.zero_re, Complex.zero_im] at h
    linarith
  -- (44): t-path 3
  have h44 : |par.Λ₄| - 2 * Real.sqrt 3 * par.Λ₂ < 0 →
      0 ≤ par.Λ₀ + (4 * par.Λ₁ * par.Λ₂ - par.Λ₄ ^ 2) / (16 * par.Λ₂) := by
    intro hguard
    have hquad : ∀ u : ℝ, -1 ≤ u → u ≤ 1 →
        0 ≤ (3 * par.Λ₂ / 4) * u ^ 2 + 2 * (Real.sqrt 3 * par.Λ₄ / 8) * u +
          (par.Λ₀ + par.Λ₁ / 4) := by
      intro u hu1 hu2
      have h := hV ⟨!₂[omega ^ 2 * ↑(Real.sqrt (1 + u)), omega * ↑(Real.sqrt (1 - u))],
                    !₂[omega * ↑(Real.sqrt (1 + u)), omega ^ 2 * ↑(Real.sqrt (1 - u))],
                    !₂[↑(Real.sqrt (1 + u)), ↑(Real.sqrt (1 - u))]⟩
      rw [quarticTerm_tPath3 par hu1 hu2] at h
      linarith
    have hlt : |Real.sqrt 3 * par.Λ₄ / 8| < 3 * par.Λ₂ / 4 := by
      have hsq3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      rw [abs_div, abs_mul, abs_of_pos hsq3_pos, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      nlinarith [sq_sqrt_three, hguard, hsq3_pos]
    have hmin := quad_interior_min_nonneg hquad hlt
    have hL2_pos : 0 < par.Λ₂ := by
      have : 0 < 3 * par.Λ₂ / 4 := lt_of_le_of_lt (abs_nonneg _) hlt
      linarith
    have hL2_ne : par.Λ₂ ≠ 0 := hL2_pos.ne'
    have hid : par.Λ₀ + par.Λ₁ / 4 - (Real.sqrt 3 * par.Λ₄ / 8) ^ 2 / (3 * par.Λ₂ / 4) =
        par.Λ₀ + (4 * par.Λ₁ * par.Λ₂ - par.Λ₄ ^ 2) / (16 * par.Λ₂) := by
      field_simp
      nlinarith [sq_sqrt_three]
    linarith
  -- (45): t-path 1
  have h45 : |3 * (par.Λ₂ - par.Λ₁) - Real.sqrt 3 * par.Λ₄| -
      3 * (3 * par.Λ₁ + par.Λ₂ - Real.sqrt 3 * par.Λ₄) < 0 →
      0 ≤ par.Λ₀ + (4 * par.Λ₁ * par.Λ₂ - par.Λ₄ ^ 2) /
        (4 * (3 * par.Λ₁ + par.Λ₂ - Real.sqrt 3 * par.Λ₄)) := by
    intro hguard
    have hquad : ∀ u : ℝ, -1 ≤ u → u ≤ 1 →
        0 ≤ (9 * par.Λ₁ + 3 * par.Λ₂ - 3 * Real.sqrt 3 * par.Λ₄) / 16 * u ^ 2
          + 2 * ((-3 * par.Λ₁ + 3 * par.Λ₂ - Real.sqrt 3 * par.Λ₄) / 16) * u
          + (par.Λ₀ + (par.Λ₁ + 3 * par.Λ₂ + Real.sqrt 3 * par.Λ₄) / 16) := by
      intro u hu1 hu2
      have h := hV ⟨!₂[omega * ↑(Real.sqrt (1 + u)), ↑(Real.sqrt (1 - u))],
                    !₂[omega ^ 2 * ↑(Real.sqrt (1 + u)), ↑(Real.sqrt (1 - u))],
                    !₂[↑(Real.sqrt (1 + u)), ↑(Real.sqrt (1 - u))]⟩
      rw [quarticTerm_tPath1 par hu1 hu2] at h
      linarith
    have hlt : |(-3 * par.Λ₁ + 3 * par.Λ₂ - Real.sqrt 3 * par.Λ₄) / 16| <
        (9 * par.Λ₁ + 3 * par.Λ₂ - 3 * Real.sqrt 3 * par.Λ₄) / 16 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      have heq : -3 * par.Λ₁ + 3 * par.Λ₂ - Real.sqrt 3 * par.Λ₄ =
          3 * (par.Λ₂ - par.Λ₁) - Real.sqrt 3 * par.Λ₄ := by ring
      rw [heq]; linarith
    have hmin := quad_interior_min_nonneg hquad hlt
    have hden_pos : 0 < 3 * par.Λ₁ + par.Λ₂ - Real.sqrt 3 * par.Λ₄ := by
      have : 0 < (9 * par.Λ₁ + 3 * par.Λ₂ - 3 * Real.sqrt 3 * par.Λ₄) / 16 :=
        lt_of_le_of_lt (abs_nonneg _) hlt
      linarith
    have hden_ne : 3 * par.Λ₁ + par.Λ₂ - Real.sqrt 3 * par.Λ₄ ≠ 0 := hden_pos.ne'
    have hid : par.Λ₀ + (par.Λ₁ + 3 * par.Λ₂ + Real.sqrt 3 * par.Λ₄) / 16 -
        ((-3 * par.Λ₁ + 3 * par.Λ₂ - Real.sqrt 3 * par.Λ₄) / 16) ^ 2 /
          ((9 * par.Λ₁ + 3 * par.Λ₂ - 3 * Real.sqrt 3 * par.Λ₄) / 16) =
        par.Λ₀ + (4 * par.Λ₁ * par.Λ₂ - par.Λ₄ ^ 2) /
          (4 * (3 * par.Λ₁ + par.Λ₂ - Real.sqrt 3 * par.Λ₄)) := by
      set D := 3 * par.Λ₁ + par.Λ₂ - Real.sqrt 3 * par.Λ₄
      have hD3 : (9 * par.Λ₁ + 3 * par.Λ₂ - 3 * Real.sqrt 3 * par.Λ₄) / 16 = 3 * D / 16 := by
        dsimp [D]; ring
      rw [hD3]
      apply mul_left_cancel₀ (show 48 * D ≠ 0 by positivity)
      have h1 : 48 * D * (((-3 * par.Λ₁ + 3 * par.Λ₂ - Real.sqrt 3 * par.Λ₄) / 16) ^ 2 / (3 * D / 16)) =
          (-3 * par.Λ₁ + 3 * par.Λ₂ - Real.sqrt 3 * par.Λ₄) ^ 2 := by
        have h3D : 3 * D / 16 ≠ 0 := by positivity
        have hfac : 48 * D = 256 * (3 * D / 16) := by ring
        rw [hfac, mul_assoc, mul_div_cancel₀ _ h3D]; ring
      have h2 : 48 * D * ((4 * par.Λ₁ * par.Λ₂ - par.Λ₄ ^ 2) / (4 * D)) =
          12 * (4 * par.Λ₁ * par.Λ₂ - par.Λ₄ ^ 2) := by
        have h4D : 4 * D ≠ 0 := by positivity
        have hfac : 48 * D = 12 * (4 * D) := by ring
        rw [hfac, mul_assoc, mul_div_cancel₀ _ h4D]
      rw [mul_sub, mul_add (48 * D), mul_add (48 * D), h1, h2]
      dsimp [D]
      nlinarith [sq_sqrt_three]
    linarith
  -- (46): t-path 2 (via swap12, flipping Λ₄ ↦ -Λ₄)
  have h46 : |3 * (par.Λ₂ - par.Λ₁) + Real.sqrt 3 * par.Λ₄| -
      3 * (3 * par.Λ₁ + par.Λ₂ + Real.sqrt 3 * par.Λ₄) < 0 →
      0 ≤ par.Λ₀ + (4 * par.Λ₁ * par.Λ₂ - par.Λ₄ ^ 2) /
        (4 * (3 * par.Λ₁ + par.Λ₂ + Real.sqrt 3 * par.Λ₄)) := by
    intro hguard
    let par' : PotentialParameters := ⟨par.μ, par.Λ₀, par.Λ₁, par.Λ₂, par.Λ₃, -par.Λ₄⟩
    have hV' : ∀ H, 0 ≤ quarticTerm par' H := fun H => by
      rw [← quarticTerm_swap12]; exact hV _
    have hquad : ∀ u : ℝ, -1 ≤ u → u ≤ 1 →
        0 ≤ (9 * par.Λ₁ + 3 * par.Λ₂ + 3 * Real.sqrt 3 * par.Λ₄) / 16 * u ^ 2
          + 2 * ((-3 * par.Λ₁ + 3 * par.Λ₂ + Real.sqrt 3 * par.Λ₄) / 16) * u
          + (par.Λ₀ + (par.Λ₁ + 3 * par.Λ₂ - Real.sqrt 3 * par.Λ₄) / 16) := by
      intro u hu1 hu2
      have h := hV' ⟨!₂[omega * ↑(Real.sqrt (1 + u)), ↑(Real.sqrt (1 - u))],
                     !₂[omega ^ 2 * ↑(Real.sqrt (1 + u)), ↑(Real.sqrt (1 - u))],
                     !₂[↑(Real.sqrt (1 + u)), ↑(Real.sqrt (1 - u))]⟩
      rw [quarticTerm_tPath1 par' hu1 hu2] at h
      dsimp [par'] at h
      linarith
    have hlt : |(-3 * par.Λ₁ + 3 * par.Λ₂ + Real.sqrt 3 * par.Λ₄) / 16| <
        (9 * par.Λ₁ + 3 * par.Λ₂ + 3 * Real.sqrt 3 * par.Λ₄) / 16 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      have heq : -3 * par.Λ₁ + 3 * par.Λ₂ + Real.sqrt 3 * par.Λ₄ =
          3 * (par.Λ₂ - par.Λ₁) + Real.sqrt 3 * par.Λ₄ := by ring
      rw [heq]; linarith
    have hmin := quad_interior_min_nonneg hquad hlt
    have hden_pos : 0 < 3 * par.Λ₁ + par.Λ₂ + Real.sqrt 3 * par.Λ₄ := by
      have : 0 < (9 * par.Λ₁ + 3 * par.Λ₂ + 3 * Real.sqrt 3 * par.Λ₄) / 16 :=
        lt_of_le_of_lt (abs_nonneg _) hlt
      linarith
    have hden_ne : 3 * par.Λ₁ + par.Λ₂ + Real.sqrt 3 * par.Λ₄ ≠ 0 := hden_pos.ne'
    have hid : par.Λ₀ + (par.Λ₁ + 3 * par.Λ₂ - Real.sqrt 3 * par.Λ₄) / 16 -
        ((-3 * par.Λ₁ + 3 * par.Λ₂ + Real.sqrt 3 * par.Λ₄) / 16) ^ 2 /
          ((9 * par.Λ₁ + 3 * par.Λ₂ + 3 * Real.sqrt 3 * par.Λ₄) / 16) =
        par.Λ₀ + (4 * par.Λ₁ * par.Λ₂ - par.Λ₄ ^ 2) /
          (4 * (3 * par.Λ₁ + par.Λ₂ + Real.sqrt 3 * par.Λ₄)) := by
      set D := 3 * par.Λ₁ + par.Λ₂ + Real.sqrt 3 * par.Λ₄
      have hD3 : (9 * par.Λ₁ + 3 * par.Λ₂ + 3 * Real.sqrt 3 * par.Λ₄) / 16 = 3 * D / 16 := by
        dsimp [D]; ring
      rw [hD3]
      apply mul_left_cancel₀ (show 48 * D ≠ 0 by positivity)
      have h1 : 48 * D * (((-3 * par.Λ₁ + 3 * par.Λ₂ + Real.sqrt 3 * par.Λ₄) / 16) ^ 2 / (3 * D / 16)) =
          (-3 * par.Λ₁ + 3 * par.Λ₂ + Real.sqrt 3 * par.Λ₄) ^ 2 := by
        have h3D : 3 * D / 16 ≠ 0 := by positivity
        have hfac : 48 * D = 256 * (3 * D / 16) := by ring
        rw [hfac, mul_assoc, mul_div_cancel₀ _ h3D]; ring
      have h2 : 48 * D * ((4 * par.Λ₁ * par.Λ₂ - par.Λ₄ ^ 2) / (4 * D)) =
          12 * (4 * par.Λ₁ * par.Λ₂ - par.Λ₄ ^ 2) := by
        have h4D : 4 * D ≠ 0 := by positivity
        have hfac : 48 * D = 12 * (4 * D) := by ring
        rw [hfac, mul_assoc, mul_div_cancel₀ _ h4D]
      rw [mul_sub, mul_add (48 * D), mul_add (48 * D), h1, h2]
      dsimp [D]
      nlinarith [sq_sqrt_three]
    linarith
  -- (47): q-paths (Section 3.3 of arXiv:2611.05475)
  have h47 := lavouraMilagre_47_of_nonneg par h43e hqPath_unit
  exact ⟨h43a, h43b, h43c, h43d, h43e, h44, h45, h46, h47⟩

/-! ## E. Exact `S₄` equivalence theorem (`Λ₄ = 0`, Section 5 of arXiv:2611.05475) -/

/-- The `S₄`-symmetric BFB conditions of Ivanov and Vazão (JHEP 11 (2020) 104,
reproduced as Eqs. (54a)–(56b) of arXiv:2611.05475). -/
def IvanovVazaoS4Conditions (Λ₀ Λ₁ Λ₂ Λ₃ : ℝ) : Prop :=
  0 ≤ Λ₀ + Λ₁ ∧
  0 ≤ Λ₀ + Λ₃ ∧
  0 ≤ Λ₀ + (Λ₁ + 3 * Λ₂) / 4 ∧
  0 ≤ Λ₀ + (Λ₃ + 3 * Λ₂) / 4 ∧
  0 ≤ Λ₀ + Λ₁ / 4 ∧
  0 ≤ Λ₀ + Λ₃ / 4 ∧
  0 ≤ Λ₀ + (Λ₁ + 3 * Λ₂) / 16 ∧
  0 ≤ Λ₀ + (Λ₃ + 3 * Λ₂) / 16 ∧
  (|Λ₂| < Λ₁ → 0 ≤ Λ₀ + Λ₁ * Λ₂ / (3 * Λ₁ + Λ₂)) ∧
  (|Λ₂| < Λ₃ → 0 ≤ Λ₀ + Λ₂ * Λ₃ / (Λ₂ + 3 * Λ₃))

/-- **Exact `S₄` Equivalence Theorem** (Section 5 of arXiv:2611.05475):
At `Λ₄ = 0`, the Lavoura–Milagre conditions (Eqs. (50)–(53)) and the Ivanov–Vazão conditions
(Eqs. (54)–(56)) define the exact same subset of `ℝ⁴`. This upgrades the numerical check of
arXiv:2611.05475 ("We have numerically checked that the two methods for guaranteeing BnessFB
are in practice equivalent") to a machine-checked theorem. -/
theorem S4_lavouraMilagre_iff_ivanovVazao (Λ₀ Λ₁ Λ₂ Λ₃ : ℝ) :
    LavouraMilagreConditions ⟨0, Λ₀, Λ₁, Λ₂, Λ₃, 0⟩ ↔
      IvanovVazaoS4Conditions Λ₀ Λ₁ Λ₂ Λ₃ := by
  have hR_abs : R_param Λ₁ Λ₂ 0 = |Λ₁ - Λ₂| := by
    simp [R_param, Real.sqrt_sq_eq_abs]
  have hmin_eq : (Λ₁ + Λ₂ - |Λ₁ - Λ₂|) / 2 = min Λ₁ Λ₂ := by
    rcases le_or_gt Λ₁ Λ₂ with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h.le, abs_of_pos (by linarith)]; ring
  have hmax_eq : (Λ₁ + Λ₂ + |Λ₁ - Λ₂|) / 2 = max Λ₁ Λ₂ := by
    rcases le_or_gt Λ₁ Λ₂ with h | h
    · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left h.le, abs_of_pos (by linarith)]; ring
  constructor
  · -- Direction 1: Lavoura–Milagre (Λ₄ = 0) → Ivanov–Vazão
    rintro ⟨lm1, lm2, lm3, lm4, lm5, lm6, lm7, _, lm8⟩
    dsimp only at lm1 lm2 lm3 lm4 lm5 lm6 lm7 lm8
    simp only [abs_zero, mul_zero, sub_zero, zero_sub, sq, hR_abs] at lm3 lm4 lm6 lm7 lm8
    have lm4' : 0 ≤ Λ₀ + Λ₃ / 4 + 3 * min Λ₁ Λ₂ / 4 := by
      have : 3 * (Λ₁ + Λ₂ - |Λ₁ - Λ₂|) / 8 = 3 * min Λ₁ Λ₂ / 4 := by linarith
      linarith
    have iv4 : 0 ≤ Λ₀ + (Λ₃ + 3 * Λ₂) / 4 := by linarith [min_le_right Λ₁ Λ₂]
    have iv5 : 0 ≤ Λ₀ + Λ₁ / 4 := by
      rcases lt_or_ge 0 Λ₂ with h2 | h2
      · have hguard : -(2 * Real.sqrt 3 * Λ₂) < 0 := by
          have : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
          nlinarith
        have h := lm6 hguard
        have h2ne : Λ₂ ≠ 0 := h2.ne'
        have heq : 4 * Λ₁ * Λ₂ / (16 * Λ₂) = Λ₁ / 4 := by field_simp; ring
        linarith
      · rcases le_or_gt 0 Λ₀ with h0 | h0 <;> linarith
    have lm7_clean : 0 < Λ₁ → 0 < Λ₁ + Λ₂ → 0 ≤ Λ₀ + Λ₁ * Λ₂ / (3 * Λ₁ + Λ₂) := by
      intro h1 h12
      have hguard : |3 * (Λ₂ - Λ₁)| - 3 * (3 * Λ₁ + Λ₂) < 0 := by
        rw [sub_lt_zero, abs_lt]; constructor <;> linarith
      have h := lm7 hguard
      have hden : 0 < 3 * Λ₁ + Λ₂ := by linarith
      have hden_ne : 3 * Λ₁ + Λ₂ ≠ 0 := hden.ne'
      have heq : 4 * Λ₁ * Λ₂ / (4 * (3 * Λ₁ + Λ₂)) = Λ₁ * Λ₂ / (3 * Λ₁ + Λ₂) := by
        field_simp
      linarith
    have iv7 : 0 ≤ Λ₀ + (Λ₁ + 3 * Λ₂) / 16 := by
      rcases le_or_gt 0 Λ₀ with h0 | h0
      · linarith
      · have h1_pos : 0 < Λ₁ := by linarith
        have h12_pos : 0 < Λ₁ + Λ₂ := by linarith
        have h312_pos : 0 < 3 * Λ₁ + Λ₂ := by linarith
        have h312_ne : 3 * Λ₁ + Λ₂ ≠ 0 := h312_pos.ne'
        have h7 := lm7_clean h1_pos h12_pos
        have hdiff : (Λ₁ + 3 * Λ₂) / 16 - Λ₁ * Λ₂ / (3 * Λ₁ + Λ₂) =
            3 * (Λ₁ - Λ₂) ^ 2 / (16 * (3 * Λ₁ + Λ₂)) := by
          apply mul_left_cancel₀ (show 16 * (3 * Λ₁ + Λ₂) ≠ 0 by positivity)
          have h1 : 16 * (3 * Λ₁ + Λ₂) * (Λ₁ * Λ₂ / (3 * Λ₁ + Λ₂)) = 16 * (Λ₁ * Λ₂) := by
            rw [mul_assoc, mul_div_cancel₀ _ h312_ne]
          have h2 : 16 * (3 * Λ₁ + Λ₂) * (3 * (Λ₁ - Λ₂) ^ 2 / (16 * (3 * Λ₁ + Λ₂))) =
              3 * (Λ₁ - Λ₂) ^ 2 := mul_div_cancel₀ _ (by positivity)
          rw [mul_sub, h1, h2]; ring
        have hnn : 0 ≤ 3 * (Λ₁ - Λ₂) ^ 2 / (16 * (3 * Λ₁ + Λ₂)) := by positivity
        linarith
    have iv9 : |Λ₂| < Λ₁ → 0 ≤ Λ₀ + Λ₁ * Λ₂ / (3 * Λ₁ + Λ₂) := by
      intro h
      obtain ⟨hneg, hpos⟩ := abs_lt.mp h
      exact lm7_clean (by linarith) (by linarith)
    have hlm8_prod : max 0 (2 * Λ₀) < Λ₃ → -Λ₃ < max Λ₁ Λ₂ →
        0 ≤ (Λ₀ + Λ₃) * min Λ₁ Λ₂ + 3 * Λ₀ * Λ₃ := by
      intro hL3 hmax
      have hL3_pos : 0 < Λ₃ := lt_of_le_of_lt (le_max_left _ _) hL3
      have hL0L3_pos : 0 < Λ₀ + Λ₃ := by linarith
      have hnot := lm8 (sub_lt_zero.mpr hL3)
      push Not at hnot
      have hnot' : |Λ₁ - Λ₂| ≤ max (-Λ₁ - Λ₂ - 2 * Λ₃)
          (Λ₁ + Λ₂ + 6 * Λ₀ * Λ₃ / (Λ₀ + Λ₃)) := by linarith
      have hbranch1 : -Λ₁ - Λ₂ - 2 * Λ₃ < |Λ₁ - Λ₂| := by linarith [hmax_eq]
      have hbranch2 : |Λ₁ - Λ₂| ≤ Λ₁ + Λ₂ + 6 * Λ₀ * Λ₃ / (Λ₀ + Λ₃) := by
        rcases le_max_iff.mp hnot' with h | h
        · linarith
        · exact h
      have h6 : 6 * Λ₀ * Λ₃ / (Λ₀ + Λ₃) = -2 * (-3 * Λ₀ * Λ₃ / (Λ₀ + Λ₃)) := by ring
      have hmin_ge : -3 * Λ₀ * Λ₃ / (Λ₀ + Λ₃) ≤ min Λ₁ Λ₂ := by linarith [hmin_eq, h6]
      have hmul := (div_le_iff₀ hL0L3_pos).mp hmin_ge
      linarith
    have iv10 : |Λ₂| < Λ₃ → 0 ≤ Λ₀ + Λ₂ * Λ₃ / (Λ₂ + 3 * Λ₃) := by
      intro h
      obtain ⟨hneg, hpos⟩ := abs_lt.mp h
      have hL3_pos : 0 < Λ₃ := by linarith
      have hden_pos : 0 < Λ₂ + 3 * Λ₃ := by linarith
      have hden_ne : Λ₂ + 3 * Λ₃ ≠ 0 := hden_pos.ne'
      suffices hnum : 0 ≤ Λ₀ * (Λ₂ + 3 * Λ₃) + Λ₂ * Λ₃ by
        have heq : Λ₀ + Λ₂ * Λ₃ / (Λ₂ + 3 * Λ₃) =
            (Λ₀ * (Λ₂ + 3 * Λ₃) + Λ₂ * Λ₃) / (Λ₂ + 3 * Λ₃) := by
          rw [add_div, mul_div_cancel_right₀ _ hden_ne]
        rw [heq]; exact div_nonneg hnum hden_pos.le
      rcases le_or_gt Λ₃ (2 * Λ₀) with hge | hlt
      · nlinarith
      · have hL3_guard : max 0 (2 * Λ₀) < Λ₃ := max_lt hL3_pos hlt
        have hmax_gt : -Λ₃ < max Λ₁ Λ₂ := lt_of_lt_of_le hneg (le_max_right _ _)
        have hprod := hlm8_prod hL3_guard hmax_gt
        have hL0L3_pos : 0 < Λ₀ + Λ₃ := by linarith
        have hle : (Λ₀ + Λ₃) * min Λ₁ Λ₂ ≤ (Λ₀ + Λ₃) * Λ₂ :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hL0L3_pos.le
        linarith
    have iv8 : 0 ≤ Λ₀ + (Λ₃ + 3 * Λ₂) / 16 := by
      rcases le_or_gt 0 Λ₀ with h0 | h0
      · linarith
      · have hL3_pos : 0 < Λ₃ := by linarith
        have hL1_pos : 0 < Λ₁ := by linarith
        have hL0L3_pos : 0 < Λ₀ + Λ₃ := by linarith
        have hL3_guard : max 0 (2 * Λ₀) < Λ₃ := max_lt hL3_pos (by linarith)
        have hmax_gt : -Λ₃ < max Λ₁ Λ₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
        have hprod := hlm8_prod hL3_guard hmax_gt
        have hle : (Λ₀ + Λ₃) * min Λ₁ Λ₂ ≤ (Λ₀ + Λ₃) * Λ₂ :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hL0L3_pos.le
        have hden_pos : 0 < Λ₂ + 3 * Λ₃ := by linarith
        have hden_ne : Λ₂ + 3 * Λ₃ ≠ 0 := hden_pos.ne'
        have hnum : 0 ≤ Λ₀ * (Λ₂ + 3 * Λ₃) + Λ₂ * Λ₃ := by linarith
        have hrat : 0 ≤ Λ₀ + Λ₂ * Λ₃ / (Λ₂ + 3 * Λ₃) := by
          have heq : Λ₀ + Λ₂ * Λ₃ / (Λ₂ + 3 * Λ₃) =
              (Λ₀ * (Λ₂ + 3 * Λ₃) + Λ₂ * Λ₃) / (Λ₂ + 3 * Λ₃) := by
            rw [add_div, mul_div_cancel_right₀ _ hden_ne]
          rw [heq]; exact div_nonneg hnum hden_pos.le
        have hdiff : (Λ₃ + 3 * Λ₂) / 16 - Λ₂ * Λ₃ / (Λ₂ + 3 * Λ₃) =
            3 * (Λ₃ - Λ₂) ^ 2 / (16 * (Λ₂ + 3 * Λ₃)) := by
          apply mul_left_cancel₀ (show 16 * (Λ₂ + 3 * Λ₃) ≠ 0 by positivity)
          have h1 : 16 * (Λ₂ + 3 * Λ₃) * (Λ₂ * Λ₃ / (Λ₂ + 3 * Λ₃)) = 16 * (Λ₂ * Λ₃) := by
            rw [mul_assoc, mul_div_cancel₀ _ hden_ne]
          have h2 : 16 * (Λ₂ + 3 * Λ₃) * (3 * (Λ₃ - Λ₂) ^ 2 / (16 * (Λ₂ + 3 * Λ₃))) =
              3 * (Λ₃ - Λ₂) ^ 2 := mul_div_cancel₀ _ (by positivity)
          rw [mul_sub, h1, h2]; ring
        have hnn : 0 ≤ 3 * (Λ₃ - Λ₂) ^ 2 / (16 * (Λ₂ + 3 * Λ₃)) := by positivity
        linarith
    exact ⟨lm2, lm1, lm3, iv4, iv5, lm5, iv7, iv8, iv9, iv10⟩
  · -- Direction 2: Ivanov–Vazão → Lavoura–Milagre (Λ₄ = 0)
    rintro ⟨iv1, iv2, iv3, iv4, iv5, iv6, _, _, iv9, iv10⟩
    unfold LavouraMilagreConditions
    dsimp only
    simp only [abs_zero, mul_zero, sub_zero, add_zero, zero_sub, sq, hR_abs]
    have lm4 : 0 ≤ Λ₀ + Λ₃ / 4 + 3 * (Λ₁ + Λ₂ - |Λ₁ - Λ₂|) / 8 := by
      have : 3 * (Λ₁ + Λ₂ - |Λ₁ - Λ₂|) / 8 = 3 * min Λ₁ Λ₂ / 4 := by linarith
      rw [this]
      rcases le_or_gt Λ₁ Λ₂ with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h.le]; linarith
    have lm6 : -(2 * Real.sqrt 3 * Λ₂) < 0 → 0 ≤ Λ₀ + 4 * Λ₁ * Λ₂ / (16 * Λ₂) := by
      intro h
      have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hL2_pos : 0 < Λ₂ := by nlinarith
      have hL2_ne : Λ₂ ≠ 0 := hL2_pos.ne'
      have heq : 4 * Λ₁ * Λ₂ / (16 * Λ₂) = Λ₁ / 4 := by field_simp; ring
      linarith
    have lm7 : |3 * (Λ₂ - Λ₁)| - 3 * (3 * Λ₁ + Λ₂) < 0 →
        0 ≤ Λ₀ + 4 * Λ₁ * Λ₂ / (4 * (3 * Λ₁ + Λ₂)) := by
      intro hguard
      have habs : |3 * (Λ₂ - Λ₁)| < 3 * (3 * Λ₁ + Λ₂) := sub_lt_zero.mp hguard
      obtain ⟨h1, h2⟩ := abs_lt.mp habs
      have hL1_pos : 0 < Λ₁ := by linarith
      have hL12_pos : 0 < Λ₁ + Λ₂ := by linarith
      have hden_pos : 0 < 3 * Λ₁ + Λ₂ := by linarith
      have hden_ne : 3 * Λ₁ + Λ₂ ≠ 0 := hden_pos.ne'
      have heq : 4 * Λ₁ * Λ₂ / (4 * (3 * Λ₁ + Λ₂)) = Λ₁ * Λ₂ / (3 * Λ₁ + Λ₂) := by
        field_simp
      rw [heq]
      rcases lt_or_ge Λ₂ Λ₁ with hlt | hge
      · exact iv9 (abs_lt.mpr ⟨by linarith, hlt⟩)
      · have hdiff : Λ₁ * Λ₂ / (3 * Λ₁ + Λ₂) - Λ₁ / 4 =
            3 * Λ₁ * (Λ₂ - Λ₁) / (4 * (3 * Λ₁ + Λ₂)) := by
          apply mul_left_cancel₀ (show 4 * (3 * Λ₁ + Λ₂) ≠ 0 by positivity)
          have h1 : 4 * (3 * Λ₁ + Λ₂) * (Λ₁ * Λ₂ / (3 * Λ₁ + Λ₂)) = 4 * (Λ₁ * Λ₂) := by
            rw [mul_assoc, mul_div_cancel₀ _ hden_ne]
          have h2 : 4 * (3 * Λ₁ + Λ₂) * (3 * Λ₁ * (Λ₂ - Λ₁) / (4 * (3 * Λ₁ + Λ₂))) =
              3 * Λ₁ * (Λ₂ - Λ₁) := mul_div_cancel₀ _ (by positivity)
          rw [mul_sub, h1, h2]; ring
        have hnn : 0 ≤ 3 * Λ₁ * (Λ₂ - Λ₁) / (4 * (3 * Λ₁ + Λ₂)) :=
          div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hge)) (by positivity)
        linarith
    have lm8 : max 0 (2 * Λ₀) - Λ₃ < 0 →
        ¬ (max (-Λ₁ - Λ₂ - 2 * Λ₃) (Λ₁ + Λ₂ + 6 * Λ₀ * Λ₃ / (Λ₀ + Λ₃)) - |Λ₁ - Λ₂| < 0) := by
      intro hL3 hbad
      have hL3_pos : 0 < Λ₃ := by linarith [le_max_left (0 : ℝ) (2 * Λ₀)]
      have h2L0_lt : 2 * Λ₀ < Λ₃ := by linarith [le_max_right (0 : ℝ) (2 * Λ₀)]
      have hL0L3_pos : 0 < Λ₀ + Λ₃ := by linarith
      have hbranch2 : Λ₁ + Λ₂ + 6 * Λ₀ * Λ₃ / (Λ₀ + Λ₃) < |Λ₁ - Λ₂| :=
        lt_of_le_of_lt (le_max_right _ _) (sub_lt_zero.mp hbad)
      have h6 : 6 * Λ₀ * Λ₃ / (Λ₀ + Λ₃) = -2 * (-3 * Λ₀ * Λ₃ / (Λ₀ + Λ₃)) := by ring
      have hmin_lt : min Λ₁ Λ₂ < -3 * Λ₀ * Λ₃ / (Λ₀ + Λ₃) := by linarith [hmin_eq, h6]
      have hprod_lt : (Λ₀ + Λ₃) * min Λ₁ Λ₂ + 3 * Λ₀ * Λ₃ < 0 := by
        have := (lt_div_iff₀ hL0L3_pos).mp hmin_lt
        linarith
      rcases le_or_gt Λ₁ Λ₂ with h12 | h21
      · rw [min_eq_left h12] at hprod_lt
        rcases le_or_gt 0 Λ₀ with h0 | h0 <;> nlinarith
      · rw [min_eq_right h21.le] at hprod_lt
        have hL2_gt : -Λ₃ < Λ₂ := by linarith
        rcases lt_or_ge Λ₂ Λ₃ with hlt | hge
        · have h10 := iv10 (abs_lt.mpr ⟨hL2_gt, hlt⟩)
          have hden_pos : 0 < Λ₂ + 3 * Λ₃ := by linarith
          have hden_ne : Λ₂ + 3 * Λ₃ ≠ 0 := hden_pos.ne'
          have heq : Λ₀ + Λ₂ * Λ₃ / (Λ₂ + 3 * Λ₃) =
              ((Λ₀ + Λ₃) * Λ₂ + 3 * Λ₀ * Λ₃) / (Λ₂ + 3 * Λ₃) := by
            have hnum_eq : (Λ₀ + Λ₃) * Λ₂ + 3 * Λ₀ * Λ₃ = Λ₀ * (Λ₂ + 3 * Λ₃) + Λ₂ * Λ₃ := by ring
            rw [hnum_eq, add_div, mul_div_cancel_right₀ _ hden_ne]
          rw [heq, div_nonneg_iff] at h10
          rcases h10 with ⟨hnum, _⟩ | ⟨_, hneg⟩ <;> linarith
        · rcases le_or_gt 0 Λ₀ with h0 | h0 <;> nlinarith
    exact ⟨iv2, iv1, iv3, lm4, iv6, lm6, lm7, lm7, lm8⟩

end A4
end ThreeHiggsDoublet
