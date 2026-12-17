/-
Copyright (c) 2026 The authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Physlib.Particles.StandardModel.HiggsBoson.Basic

/-!
# The Three-Higgs-Doublet Model (3HDM): Configuration Space and Universal Invariants

This module defines the scalar configuration space `ThreeHiggsDoublet` of a three-Higgs-doublet
model (three `SU(2)` doublets `Φ₁, Φ₂, Φ₃ ∈ ℂ²` of equal hypercharge, modelled via Physlib's
`StandardModel.HiggsVec`), the `SU(2) × U(1)` gauge action, ray scaling, the Hermitian bilinears
`A k l = Φ_k† Φ_l`, the universal gauge-invariant polynomials `N`, `Q`, `R`, and the three
model-independent orbit-space inequalities:

* `R ≤ Q` (Cauchy–Schwarz / Lagrange identity, Eq. (12) of arXiv:2605.07651),
* `4 * (Q - R) ≤ N ^ 2` (Cauchy–Binet + AM–GM on the `2 × 2` Gram matrix, Eq. (16)),
* `3 * Q ≤ N ^ 2` (sum of three squares, Eq. (15)).

These definitions and inequalities are shared across symmetric 3HDMs (including `Δ(54)` and `A₄`).

## References

* D. Jurčiukonis and L. Lavoura, *Conditions for boundedness from below of a Δ(54)-symmetric
  three-Higgs-doublet model*, Phys. Lett. B 880 (2026) 140760, arXiv:2605.07651.
* L. Lavoura and A. Milagre, *Complete set of bounded-from-below conditions for the A₄-symmetric
  three-Higgs-doublet model*, arXiv:2611.05475.
* J. Tooby-Smith, Physlib's `TwoHiggsDoublet` (`Physlib/Particles/BeyondTheStandardModel/TwoHDM`).
-/

@[expose] public section

open StandardModel
open InnerProductSpace

/-- The configuration space of the three-Higgs-doublet model: three `SU(2)` Higgs doublets
`Φ₁, Φ₂, Φ₃ ∈ ℂ²`, mirroring Physlib's `TwoHiggsDoublet`. -/
structure ThreeHiggsDoublet where
  /-- The first Higgs doublet `Φ₁`. -/
  Φ1 : HiggsVec
  /-- The second Higgs doublet `Φ₂`. -/
  Φ2 : HiggsVec
  /-- The third Higgs doublet `Φ₃`. -/
  Φ3 : HiggsVec

namespace ThreeHiggsDoublet

@[ext]
lemma ext {H₁ H₂ : ThreeHiggsDoublet}
    (h1 : H₁.Φ1 = H₂.Φ1) (h2 : H₁.Φ2 = H₂.Φ2) (h3 : H₁.Φ3 = H₂.Φ3) : H₁ = H₂ := by
  cases H₁; cases H₂; congr

/-- Accessor indexing the three doublets by `Fin 3` (`0 ↦ Φ₁`, `1 ↦ Φ₂`, `2 ↦ Φ₃`). -/
def doublet (H : ThreeHiggsDoublet) : Fin 3 → HiggsVec
  | 0 => H.Φ1
  | 1 => H.Φ2
  | 2 => H.Φ3

@[simp] lemma doublet_zero (H : ThreeHiggsDoublet) : H.doublet 0 = H.Φ1 := rfl
@[simp] lemma doublet_one (H : ThreeHiggsDoublet) : H.doublet 1 = H.Φ2 := rfl
@[simp] lemma doublet_two (H : ThreeHiggsDoublet) : H.doublet 2 = H.Φ3 := rfl

/-! ## Algebraic instances: zero, real ray scaling, and SM gauge action -/

instance : Zero ThreeHiggsDoublet where
  zero := ⟨0, 0, 0⟩

@[simp] lemma zero_Φ1 : (0 : ThreeHiggsDoublet).Φ1 = 0 := rfl
@[simp] lemma zero_Φ2 : (0 : ThreeHiggsDoublet).Φ2 = 0 := rfl
@[simp] lemma zero_Φ3 : (0 : ThreeHiggsDoublet).Φ3 = 0 := rfl

@[simp] lemma zero_doublet (k : Fin 3) : (0 : ThreeHiggsDoublet).doublet k = 0 := by
  fin_cases k <;> rfl

/-- Real scalar multiplication (ray rescaling `H ↦ r • H`). -/
noncomputable instance : SMul ℝ ThreeHiggsDoublet where
  smul r H := ⟨r • H.Φ1, r • H.Φ2, r • H.Φ3⟩

@[simp] lemma smul_Φ1 (r : ℝ) (H : ThreeHiggsDoublet) : (r • H).Φ1 = r • H.Φ1 := rfl
@[simp] lemma smul_Φ2 (r : ℝ) (H : ThreeHiggsDoublet) : (r • H).Φ2 = r • H.Φ2 := rfl
@[simp] lemma smul_Φ3 (r : ℝ) (H : ThreeHiggsDoublet) : (r • H).Φ3 = r • H.Φ3 := rfl

@[simp] lemma smul_doublet (r : ℝ) (H : ThreeHiggsDoublet) (k : Fin 3) :
    (r • H).doublet k = r • H.doublet k := by
  fin_cases k <;> rfl

/-- Action of the Standard Model gauge group `GaugeGroupI` diagonally on the three doublets,
matching `TwoHiggsDoublet`. -/
noncomputable instance : SMul StandardModel.GaugeGroupI ThreeHiggsDoublet where
  smul g H :=
    { Φ1 := HiggsVec.repGaugeGroupI g H.Φ1
      Φ2 := HiggsVec.repGaugeGroupI g H.Φ2
      Φ3 := HiggsVec.repGaugeGroupI g H.Φ3 }

@[simp] lemma gaugeGroupI_smul_Φ1 (g : StandardModel.GaugeGroupI) (H : ThreeHiggsDoublet) :
    (g • H).Φ1 = HiggsVec.repGaugeGroupI g H.Φ1 := rfl

@[simp] lemma gaugeGroupI_smul_Φ2 (g : StandardModel.GaugeGroupI) (H : ThreeHiggsDoublet) :
    (g • H).Φ2 = HiggsVec.repGaugeGroupI g H.Φ2 := rfl

@[simp] lemma gaugeGroupI_smul_Φ3 (g : StandardModel.GaugeGroupI) (H : ThreeHiggsDoublet) :
    (g • H).Φ3 = HiggsVec.repGaugeGroupI g H.Φ3 := rfl

@[simp] lemma gaugeGroupI_smul_doublet (g : StandardModel.GaugeGroupI) (H : ThreeHiggsDoublet)
    (k : Fin 3) : (g • H).doublet k = HiggsVec.repGaugeGroupI g (H.doublet k) := by
  fin_cases k <;> rfl

noncomputable instance : MulAction StandardModel.GaugeGroupI ThreeHiggsDoublet where
  one_smul H := by ext <;> simp
  mul_smul g₁ g₂ H := by ext <;> simp

/-! ## The third root of unity `ω = exp(2πi/3)` -/

/-- The primitive cube root of unity `ω = -1/2 + i √3 / 2 = exp(2πi/3)`. -/
noncomputable def omega : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

@[simp] lemma omega_re : omega.re = -(1 / 2 : ℝ) := rfl
@[simp] lemma omega_im : omega.im = Real.sqrt 3 / 2 := rfl

lemma omega_eq_exp : omega = Complex.exp (2 * Real.pi * Complex.I / 3) := by
  have h23 : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  rw [show (2 * Real.pi * Complex.I / 3 : ℂ) = ↑(2 * Real.pi / 3 : ℝ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, h23,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext <;> simp [omega]

lemma omega_sq_eq_conj : omega ^ 2 = starRingEnd ℂ omega := by
  apply Complex.ext
  · simp [sq, omega, Complex.mul_re]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · simp [sq, omega, Complex.mul_im]
    ring

lemma omega_cube : omega ^ 3 = 1 := by
  rw [pow_succ, omega_sq_eq_conj]
  apply Complex.ext
  · simp [omega, Complex.mul_re]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · simp [omega, Complex.mul_im]
    ring

lemma omega_mul_conj : omega * starRingEnd ℂ omega = 1 := by
  rw [← omega_sq_eq_conj, ← pow_succ', omega_cube]

lemma conj_mul_omega : starRingEnd ℂ omega * omega = 1 := by
  rw [mul_comm, omega_mul_conj]

lemma normSq_omega : Complex.normSq omega = 1 := by
  rw [Complex.normSq_apply, omega_re, omega_im]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

lemma one_add_omega_add_omega_sq : 1 + omega + omega ^ 2 = 0 := by
  rw [omega_sq_eq_conj]
  apply Complex.ext
  · simp [omega]; ring
  · simp [omega]

/-! ## Gauge-invariant bilinears `A_{kl} = Φ_k† Φ_l` -/

/-- The gauge-invariant Hermitian bilinear `A k l = Φ_k† Φ_l` (in Mathlib's `InnerProductSpace`
convention, `⟪u, v⟫_ℂ` is conjugate-linear in `u` and linear in `v`, matching `u† v`). -/
noncomputable def A (H : ThreeHiggsDoublet) (k l : Fin 3) : ℂ :=
  ⟪H.doublet k, H.doublet l⟫_ℂ

lemma A_apply_coords (H : ThreeHiggsDoublet) (k l : Fin 3) :
    H.A k l = starRingEnd ℂ (H.doublet k 0) * H.doublet l 0 +
      starRingEnd ℂ (H.doublet k 1) * H.doublet l 1 := by
  rw [A, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]
  ring

lemma A_conj_symm (H : ThreeHiggsDoublet) (k l : Fin 3) :
    starRingEnd ℂ (H.A k l) = H.A l k := by
  simp [A]

lemma A_diag_re (H : ThreeHiggsDoublet) (k : Fin 3) :
    (H.A k k).re = ‖H.doublet k‖ ^ 2 := by
  rw [A, norm_sq_eq_re_inner (𝕜 := ℂ)]
  rfl

lemma A_diag_im (H : ThreeHiggsDoublet) (k : Fin 3) :
    (H.A k k).im = 0 := by
  simpa [A] using inner_self_im (𝕜 := ℂ) (H.doublet k)

lemma A_diag_nonneg (H : ThreeHiggsDoublet) (k : Fin 3) :
    0 ≤ (H.A k k).re := by
  rw [A_diag_re]; positivity

@[simp]
lemma gaugeGroupI_smul_A (g : StandardModel.GaugeGroupI) (H : ThreeHiggsDoublet) (k l : Fin 3) :
    (g • H).A k l = H.A k l := by
  simp [A]

lemma smul_A (r : ℝ) (H : ThreeHiggsDoublet) (k l : Fin 3) :
    (r • H).A k l = (r : ℂ) ^ 2 * H.A k l := by
  simp only [A, smul_doublet]
  rw [show r • H.doublet k = (r : ℂ) • H.doublet k from rfl,
      show r • H.doublet l = (r : ℂ) • H.doublet l from rfl,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  ring

@[simp] lemma zero_A (k l : Fin 3) : (0 : ThreeHiggsDoublet).A k l = 0 := by
  simp [A]

/-! ## Universal gauge-invariant polynomials `N`, `Q`, `R` -/

/-- The total squared norm `N = ∑_{k=1}^3 Φ_k† Φ_k` (Eq. (2) of arXiv:2605.07651). -/
noncomputable def N (H : ThreeHiggsDoublet) : ℝ :=
  ‖H.Φ1‖ ^ 2 + ‖H.Φ2‖ ^ 2 + ‖H.Φ3‖ ^ 2

/-- The invariant `Q = A₁₁ A₂₂ + A₁₁ A₃₃ + A₂₂ A₃₃` (Eq. (4a) of arXiv:2605.07651). -/
noncomputable def Q (H : ThreeHiggsDoublet) : ℝ :=
  ‖H.Φ1‖ ^ 2 * ‖H.Φ2‖ ^ 2 + ‖H.Φ1‖ ^ 2 * ‖H.Φ3‖ ^ 2 + ‖H.Φ2‖ ^ 2 * ‖H.Φ3‖ ^ 2

/-- The invariant `R = |A₁₂|² + |A₁₃|² + |A₂₃|²` (Eq. (4b) of arXiv:2605.07651). -/
noncomputable def R (H : ThreeHiggsDoublet) : ℝ :=
  Complex.normSq (H.A 0 1) + Complex.normSq (H.A 0 2) + Complex.normSq (H.A 1 2)

lemma N_eq_A (H : ThreeHiggsDoublet) :
    H.N = (H.A 0 0).re + (H.A 1 1).re + (H.A 2 2).re := by
  simp [N, A_diag_re]

lemma Q_eq_A (H : ThreeHiggsDoublet) :
    H.Q = (H.A 0 0).re * (H.A 1 1).re + (H.A 0 0).re * (H.A 2 2).re +
      (H.A 1 1).re * (H.A 2 2).re := by
  simp [Q, A_diag_re]

lemma R_eq_mul_conj_re (H : ThreeHiggsDoublet) :
    H.R = (H.A 0 1 * H.A 1 0 + H.A 0 2 * H.A 2 0 + H.A 1 2 * H.A 2 1).re := by
  simp only [R, Complex.add_re]
  have hmul : ∀ k l : Fin 3, (H.A k l * H.A l k).re = Complex.normSq (H.A k l) := by
    intro k l
    rw [← A_conj_symm H k l, Complex.mul_conj, Complex.ofReal_re]
  rw [hmul 0 1, hmul 0 2, hmul 1 2]

lemma N_nonneg (H : ThreeHiggsDoublet) : 0 ≤ H.N := by
  unfold N; positivity

lemma Q_nonneg (H : ThreeHiggsDoublet) : 0 ≤ H.Q := by
  unfold Q; positivity

lemma R_nonneg (H : ThreeHiggsDoublet) : 0 ≤ H.R := by
  unfold R
  exact add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    (Complex.normSq_nonneg _)

lemma N_eq_zero_iff (H : ThreeHiggsDoublet) : H.N = 0 ↔ H = 0 := by
  constructor
  · intro hN
    unfold N at hN
    have h1 : ‖H.Φ1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖H.Φ1‖, sq_nonneg ‖H.Φ2‖, sq_nonneg ‖H.Φ3‖]
    have h2 : ‖H.Φ2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖H.Φ1‖, sq_nonneg ‖H.Φ2‖, sq_nonneg ‖H.Φ3‖]
    have h3 : ‖H.Φ3‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖H.Φ1‖, sq_nonneg ‖H.Φ2‖, sq_nonneg ‖H.Φ3‖]
    refine ThreeHiggsDoublet.ext ?_ ?_ ?_
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h3)
  · rintro rfl
    simp [N]

lemma N_pos_of_ne_zero {H : ThreeHiggsDoublet} (hH : H ≠ 0) : 0 < H.N :=
  lt_of_le_of_ne H.N_nonneg (fun h => hH (H.N_eq_zero_iff.mp h.symm))

@[simp] lemma zero_N : (0 : ThreeHiggsDoublet).N = 0 := by simp [N]
@[simp] lemma zero_Q : (0 : ThreeHiggsDoublet).Q = 0 := by simp [Q]
@[simp] lemma zero_R : (0 : ThreeHiggsDoublet).R = 0 := by simp [R]

@[simp] lemma gaugeGroupI_smul_N (g : StandardModel.GaugeGroupI) (H : ThreeHiggsDoublet) :
    (g • H).N = H.N := by simp [N]

@[simp] lemma gaugeGroupI_smul_Q (g : StandardModel.GaugeGroupI) (H : ThreeHiggsDoublet) :
    (g • H).Q = H.Q := by simp [Q]

@[simp] lemma gaugeGroupI_smul_R (g : StandardModel.GaugeGroupI) (H : ThreeHiggsDoublet) :
    (g • H).R = H.R := by simp [R]

lemma smul_N (r : ℝ) (H : ThreeHiggsDoublet) : (r • H).N = r ^ 2 * H.N := by
  simp only [N, smul_Φ1, smul_Φ2, smul_Φ3, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

lemma smul_Q (r : ℝ) (H : ThreeHiggsDoublet) : (r • H).Q = r ^ 4 * H.Q := by
  simp only [Q, smul_Φ1, smul_Φ2, smul_Φ3, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

lemma smul_R (r : ℝ) (H : ThreeHiggsDoublet) : (r • H).R = r ^ 4 * H.R := by
  simp only [R, smul_A, map_mul, map_pow, Complex.normSq_ofReal]
  ring

/-- A configuration is charge-conserving (neutral) if the three doublets are mutually parallel,
equivalently `R = Q` (Footnote 4 of arXiv:2605.07651; Section 2 of arXiv:2611.05475). -/
def IsNeutral (H : ThreeHiggsDoublet) : Prop := H.R = H.Q

/-! ## Universal 3HDM orbit-space inequalities -/

/-- Helper expressing `‖φ‖²` in terms of its two complex coordinates. -/
lemma norm_sq_higgsVec (φ : HiggsVec) :
    ‖φ‖ ^ 2 = (φ 0).re ^ 2 + (φ 0).im ^ 2 + (φ 1).re ^ 2 + (φ 1).im ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
  ring

/-- Lagrange's identity for two Higgs doublets (Eq. (12) of arXiv:2605.07651):
`A_{kk} A_{ll} - |A_{kl}|² = |a_k b_l - b_k a_l|²`. -/
lemma lagrange_identity (φ ψ : HiggsVec) :
    ‖φ‖ ^ 2 * ‖ψ‖ ^ 2 - Complex.normSq ⟪φ, ψ⟫_ℂ =
      Complex.normSq (φ 0 * ψ 1 - φ 1 * ψ 0) := by
  rw [norm_sq_higgsVec φ, norm_sq_higgsVec ψ, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Universal 3HDM inequality `R ≤ Q` (`x ≤ 0` in Δ(54), `x' ≤ x` in A₄):
follows by summing Lagrange's identity over the three pairs of doublets. -/
theorem R_le_Q (H : ThreeHiggsDoublet) : H.R ≤ H.Q := by
  have h01 := lagrange_identity H.Φ1 H.Φ2
  have h02 := lagrange_identity H.Φ1 H.Φ3
  have h12 := lagrange_identity H.Φ2 H.Φ3
  have hdiff : H.Q - H.R =
      Complex.normSq (H.Φ1 0 * H.Φ2 1 - H.Φ1 1 * H.Φ2 0) +
      Complex.normSq (H.Φ1 0 * H.Φ3 1 - H.Φ1 1 * H.Φ3 0) +
      Complex.normSq (H.Φ2 0 * H.Φ3 1 - H.Φ2 1 * H.Φ3 0) := by
    unfold Q R A
    simp only [doublet_zero, doublet_one, doublet_two]
    linarith
  have hnn : 0 ≤ H.Q - H.R := by
    rw [hdiff]
    exact add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      (Complex.normSq_nonneg _)
  linarith

/-- Universal 3HDM inequality `4 (Q - R) ≤ N²` (`x ≥ -1/4` in Δ(54), `x - x' ≤ 1/4` in A₄):
Cauchy–Binet identifies `Q - R = det G` and `N = tr G` for the `2 × 2` Gram matrix `G = M M†`
of the `2 × 3` field matrix `M`, giving `N² - 4 (Q - R) = (G₁₁ - G₂₂)² + 4 |G₁₂|² ≥ 0`.
arXiv:2605.07651v1 states this bound after Eq. (16) without derivation; the published version
cites Ivanov and Nishi (Phys. Rev. D 82 (2010) 015014) for it. Here it is an exact
sum-of-squares identity. -/
theorem four_Q_sub_R_le (H : ThreeHiggsDoublet) : 4 * (H.Q - H.R) ≤ H.N ^ 2 := by
  let a0 := H.Φ1 0; let b0 := H.Φ1 1
  let a1 := H.Φ2 0; let b1 := H.Φ2 1
  let a2 := H.Φ3 0; let b2 := H.Φ3 1
  let gDiag := (a0.re ^ 2 + a0.im ^ 2 + a1.re ^ 2 + a1.im ^ 2 + a2.re ^ 2 + a2.im ^ 2)
      - (b0.re ^ 2 + b0.im ^ 2 + b1.re ^ 2 + b1.im ^ 2 + b2.re ^ 2 + b2.im ^ 2)
  let gRe := a0.re * b0.re + a0.im * b0.im + a1.re * b1.re + a1.im * b1.im
      + a2.re * b2.re + a2.im * b2.im
  let gIm := a0.im * b0.re - a0.re * b0.im + a1.im * b1.re - a1.re * b1.im
      + a2.im * b2.re - a2.re * b2.im
  have key : H.N ^ 2 - 4 * (H.Q - H.R) = gDiag ^ 2 + 4 * gRe ^ 2 + 4 * gIm ^ 2 := by
    simp only [N, Q, R, A_apply_coords, doublet_zero, doublet_one, doublet_two,
      norm_sq_higgsVec, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, gDiag, gRe, gIm, a0, b0, a1, b1, a2, b2]
    ring
  have hnn : 0 ≤ H.N ^ 2 - 4 * (H.Q - H.R) := by
    rw [key]; positivity
  linarith

/-- Universal 3HDM inequality `3 Q ≤ N²` (`q ≤ 1/3` in Δ(54), `x ≤ 1/3` in A₄,
Eq. (15) of arXiv:2605.07651). -/
theorem three_Q_le (H : ThreeHiggsDoublet) : 3 * H.Q ≤ H.N ^ 2 := by
  have key : 2 * (H.N ^ 2 - 3 * H.Q) =
      (‖H.Φ1‖ ^ 2 - ‖H.Φ2‖ ^ 2) ^ 2 + (‖H.Φ1‖ ^ 2 - ‖H.Φ3‖ ^ 2) ^ 2 +
      (‖H.Φ2‖ ^ 2 - ‖H.Φ3‖ ^ 2) ^ 2 := by
    unfold N Q; ring
  have hnn : 0 ≤ 2 * (H.N ^ 2 - 3 * H.Q) := by
    rw [key]; positivity
  linarith

end ThreeHiggsDoublet
