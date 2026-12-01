module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.CuspSplit
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryGaussianLattice

set_option maxSynthPendingDepth 3

/-!
# The crude gradient bound `thetaAbs_grad_far`

Explicit real-variable derivative computations for the theta summands in the coordinates
`(X, Y) = (Re z, Im z)`, the termwise bound `‖∂_z (summand)‖ ≤ 480 v e^{-π v R_z(w)}`, and the
interchange of `∂_z` with the lattice sum.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.CuspSplit
open UpperHalfPlane Complex

namespace GradFar

/-- The majorant in coordinates. -/
def Rr (w : Fin 3 → ℝ) (X Y : ℝ) : ℝ :=
  (w 0 - X * w 2) ^ 2 + (w 1 + 2 * X * w 0 - X ^ 2 * w 2) ^ 2 / (2 * Y ^ 2) + Y ^ 2 * w 2 ^ 2 / 2

/-- The odd polynomial in coordinates. -/
def Nr (w : Fin 3 → ℝ) (X Y : ℝ) : ℝ := (w 1 + 2 * X * w 0 - X ^ 2 * w 2) / Y - Y * w 2

def dXR (w : Fin 3 → ℝ) (X Y : ℝ) : ℝ :=
  2 * (w 0 - X * w 2) * ((w 1 + 2 * X * w 0 - X ^ 2 * w 2) / Y ^ 2 - w 2)
def dYR (w : Fin 3 → ℝ) (X Y : ℝ) : ℝ :=
  -(w 1 + 2 * X * w 0 - X ^ 2 * w 2) ^ 2 / Y ^ 3 + Y * w 2 ^ 2
def dXN (w : Fin 3 → ℝ) (X Y : ℝ) : ℝ := 2 * (w 0 - X * w 2) / Y
def dYN (w : Fin 3 → ℝ) (X Y : ℝ) : ℝ := -(w 1 + 2 * X * w 0 - X ^ 2 * w 2) / Y ^ 2 - w 2

lemma hasDerivAt_P (w : Fin 3 → ℝ) (X : ℝ) :
    HasDerivAt (fun t : ℝ => w 1 + 2 * t * w 0 - t ^ 2 * w 2) (2 * (w 0 - X * w 2)) X := by
  have h := (((hasDerivAt_id X).const_mul 2).mul_const (w 0)).const_add (w 1) |>.sub
    ((hasDerivAt_pow 2 X).mul_const (w 2))
  exact h.congr_deriv (by simp; ring)

lemma hasDerivAt_a (w : Fin 3 → ℝ) (X : ℝ) :
    HasDerivAt (fun t : ℝ => w 0 - t * w 2) (-w 2) X := by
  have h := ((hasDerivAt_id X).mul_const (w 2)).const_sub (w 0)
  exact h.congr_deriv (by simp)

lemma hasDerivAt_Rr_X (w : Fin 3 → ℝ) (X Y : ℝ) :
    HasDerivAt (fun t => Rr w t Y) (dXR w X Y) X := by
  have h := ((hasDerivAt_a w X).pow 2).add ((((hasDerivAt_P w X).pow 2).div_const (2 * Y ^ 2)).add
    (hasDerivAt_const X (Y ^ 2 * w 2 ^ 2 / 2)))
  unfold dXR
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  · by_cases hY : Y = 0
    · subst hY; simp
    · field_simp
      norm_num
      ring
  · simp [Rr]; ring

lemma hasDerivAt_Rr_Y (w : Fin 3 → ℝ) (X Y : ℝ) (hY : Y ≠ 0) :
    HasDerivAt (fun t => Rr w X t) (dYR w X Y) Y := by
  have h2 : HasDerivAt (fun t : ℝ => 2 * t ^ 2) (2 * (2 * Y)) Y := by
    simpa using ((hasDerivAt_pow 2 Y).const_mul 2)
  have h := (hasDerivAt_const Y ((w 0 - X * w 2) ^ 2)).add
    (((hasDerivAt_const Y ((w 1 + 2 * X * w 0 - X ^ 2 * w 2) ^ 2)).div h2 (by positivity)).add
    (((hasDerivAt_pow 2 Y).mul_const (w 2 ^ 2)).div_const 2))
  unfold dYR
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  · field_simp
    ring
  · simp [Rr]; ring

lemma hasDerivAt_Nr_X (w : Fin 3 → ℝ) (X Y : ℝ) :
    HasDerivAt (fun t => Nr w t Y) (dXN w X Y) X := by
  have h := ((hasDerivAt_P w X).div_const Y).sub_const (Y * w 2)
  unfold dXN
  exact h.congr_deriv (by ring)

lemma hasDerivAt_Nr_Y (w : Fin 3 → ℝ) (X Y : ℝ) (hY : Y ≠ 0) :
    HasDerivAt (fun t => Nr w X t) (dYN w X Y) Y := by
  have h := ((hasDerivAt_const Y (w 1 + 2 * X * w 0 - X ^ 2 * w 2)).div (hasDerivAt_id Y) hY).sub
    ((hasDerivAt_id Y).mul_const (w 2))
  unfold dYN
  refine h.congr_deriv ?_
  simp

lemma Rr_nonneg (w : Fin 3 → ℝ) (X Y : ℝ) : 0 ≤ Rr w X Y := by
  unfold Rr; positivity

section bounds
variable (w : Fin 3 → ℝ) (X : ℝ) {Y : ℝ}

private lemma abc_eq (hY : Y ≠ 0) :
    Rr w X Y = (w 0 - X * w 2) ^ 2 + ((w 1 + 2 * X * w 0 - X ^ 2 * w 2) / Y) ^ 2 / 2 +
      (Y * w 2) ^ 2 / 2 := by
  unfold Rr; field_simp

lemma abs_dXR_le (hY : 0 < Y) : |dXR w X Y| ≤ 4 * Rr w X Y / Y := by
  rw [abc_eq w X hY.ne']
  set a := w 0 - X * w 2
  set b := (w 1 + 2 * X * w 0 - X ^ 2 * w 2) / Y
  set c := Y * w 2
  have e : dXR w X Y = 2 * a * (b - c) / Y := by
    unfold dXR; simp only [a, b, c]; field_simp
  rw [e, abs_div, abs_of_pos hY]
  gcongr
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a + (b - c)), sq_nonneg (a - (b - c)),
    sq_nonneg (b + c)]

lemma abs_dYR_le (hY : 0 < Y) : |dYR w X Y| ≤ 2 * Rr w X Y / Y := by
  rw [abc_eq w X hY.ne']
  set a := w 0 - X * w 2
  set b := (w 1 + 2 * X * w 0 - X ^ 2 * w 2) / Y
  set c := Y * w 2
  have e : dYR w X Y = (c ^ 2 - b ^ 2) / Y := by
    unfold dYR; simp only [a, b, c]; field_simp; ring
  rw [e, abs_div, abs_of_pos hY]
  gcongr
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg a]

lemma abs_dXN_le (hY : 0 < Y) : |dXN w X Y| ≤ 2 * Real.sqrt (Rr w X Y) / Y := by
  have h := abc_eq w X hY.ne'
  set a := w 0 - X * w 2
  have e : dXN w X Y = 2 * a / Y := rfl
  rw [e, abs_div, abs_of_pos hY]
  gcongr
  rw [abs_mul, abs_two]
  gcongr
  apply Real.abs_le_sqrt
  rw [h]; nlinarith [sq_nonneg ((w 1 + 2 * X * w 0 - X ^ 2 * w 2) / Y), sq_nonneg (Y * w 2)]

lemma abs_Nr_le_aux (hY : 0 < Y) : |Nr w X Y| ≤ 2 * Real.sqrt (Rr w X Y) ∧
    |dYN w X Y| ≤ 2 * Real.sqrt (Rr w X Y) / Y := by
  have h := abc_eq w X hY.ne'
  set a := w 0 - X * w 2
  set b := (w 1 + 2 * X * w 0 - X ^ 2 * w 2) / Y
  set c := Y * w 2
  have hbc : |b| + |c| ≤ 2 * Real.sqrt (Rr w X Y) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (Rr_nonneg w X Y), h]
    nlinarith [sq_nonneg (|b| - |c|), sq_abs b, sq_abs c, sq_nonneg a]
  constructor
  · have : Nr w X Y = b - c := rfl
    rw [this]
    exact (abs_sub _ _).trans hbc
  · have : dYN w X Y = -(b + c) / Y := by
      unfold dYN; simp only [b, c]; field_simp; ring
    rw [this, abs_div, abs_of_pos hY, abs_neg]
    gcongr
    exact (abs_add_le _ _).trans hbc

end bounds

/-- The scalar inequality behind the termwise gradient bound. -/
lemma key_ineq {R v Y dR dN n0 : ℝ} (hR : 0 ≤ R) (hv : 1 ≤ v) (hY : 0 < Y)
    (hdR : |dR| ≤ 4 * R / Y) (hdN : |dN| ≤ 2 * Real.sqrt R / Y) (hn0 : |n0| ≤ 1 + 2 * Real.sqrt R) :
    Real.exp (-(2 * Real.pi * v) * R) * (|dN| + |n0| * (2 * Real.pi * v * |dR|)) ≤
      104 * v / Y * Real.exp (-(Real.pi * v) * R) := by
  set s := Real.sqrt R with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = R := Real.sq_sqrt hR
  have h2s : 2 * s ≤ 1 + R := by nlinarith [sq_nonneg (s - 1)]
  have hπ := Real.pi_pos
  have hπ' := Real.pi_lt_d2
  have hexp := Real.quadratic_le_exp_of_nonneg hR
  have hv0 : 0 < v := by linarith
  have hT : |dN| + |n0| * (2 * Real.pi * v * |dR|) ≤ 104 * v / Y * Real.exp R := by
    have h1 : |n0| * (2 * Real.pi * v * |dR|) ≤ (1 + 2 * s) * (2 * Real.pi * v * (4 * R / Y)) := by
      gcongr
    have h2 : (1 + 2 * s) * (2 * Real.pi * v * (4 * R / Y)) =
        (v / Y) * (8 * Real.pi * R * (1 + 2 * s)) := by ring
    have h3 : |dN| ≤ (v / Y) * (2 * s) := by
      refine hdN.trans ?_
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have : 0 ≤ 2 * s * Y⁻¹ := by positivity
      nlinarith [inv_pos.2 hY]
    have h4 : 8 * Real.pi * R * (1 + 2 * s) ≤ 8 * Real.pi * R * (2 + R) := by
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h5 : 2 * s + 8 * Real.pi * R * (2 + R) ≤ 104 * Real.exp R := by
      nlinarith [mul_nonneg hR hR, mul_nonneg hR hπ.le, mul_nonneg (mul_nonneg hR hR) hπ.le]
    calc |dN| + |n0| * (2 * Real.pi * v * |dR|) ≤ (v / Y) * (2 * s) + (v / Y) *
          (8 * Real.pi * R * (1 + 2 * s)) := by linarith
      _ ≤ (v / Y) * (2 * s + 8 * Real.pi * R * (2 + R)) := by
          rw [← mul_add]; gcongr
      _ ≤ (v / Y) * (104 * Real.exp R) := by gcongr
      _ = _ := by ring
  calc Real.exp (-(2 * Real.pi * v) * R) * (|dN| + |n0| * (2 * Real.pi * v * |dR|))
      ≤ Real.exp (-(2 * Real.pi * v) * R) * (104 * v / Y * Real.exp R) :=
        mul_le_mul_of_nonneg_left hT (Real.exp_pos _).le
    _ = 104 * v / Y * Real.exp (-(2 * Real.pi * v) * R + R) := by rw [Real.exp_add]; ring
    _ ≤ 104 * v / Y * Real.exp (-(Real.pi * v) * R) := by
        gcongr
        nlinarith [mul_nonneg hR (by nlinarith [Real.pi_gt_three] : 0 ≤ Real.pi * v - 1)]

/-- A one-variable derivative of `n(t) · exp(c + (-(2π) R(t)) v)` and its norm bound. -/
lemma hasDerivAt_summand {n R : ℝ → ℝ} {n' R' t0 : ℝ} (hn : HasDerivAt n n' t0)
    (hR : HasDerivAt R R' t0) (c : ℂ) (v : ℝ) :
    HasDerivAt (fun t => (n t : ℂ) * Complex.exp (c + ((-(2 * Real.pi) * R t : ℝ) : ℂ) * (v : ℂ)))
      ((n' : ℂ) * Complex.exp (c + ((-(2 * Real.pi) * R t0 : ℝ) : ℂ) * (v : ℂ)) +
        (n t0 : ℂ) * (Complex.exp (c + ((-(2 * Real.pi) * R t0 : ℝ) : ℂ) * (v : ℂ)) *
          (((-(2 * Real.pi) * R' : ℝ) : ℂ) * (v : ℂ)))) t0 := by
  have h1 := hn.ofReal_comp
  have h2 := (((hR.const_mul (-(2 * Real.pi))).ofReal_comp).mul_const (v : ℂ)).const_add c
  exact (h1.mul h2.cexp).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => rfl)

lemma norm_summand_deriv_le {n n' R R' : ℝ} {c : ℂ} (hc : c.re = 0) (v : ℝ) :
    ‖(n' : ℂ) * Complex.exp (c + ((-(2 * Real.pi) * R : ℝ) : ℂ) * (v : ℂ)) +
        (n : ℂ) * (Complex.exp (c + ((-(2 * Real.pi) * R : ℝ) : ℂ) * (v : ℂ)) *
          (((-(2 * Real.pi) * R' : ℝ) : ℂ) * (v : ℂ)))‖ ≤
      Real.exp (-(2 * Real.pi * v) * R) * (|n'| + |n| * (2 * Real.pi * |v| * |R'|)) := by
  have hE : ‖Complex.exp (c + ((-(2 * Real.pi) * R : ℝ) : ℂ) * (v : ℂ))‖ =
      Real.exp (-(2 * Real.pi * v) * R) := by
    rw [Complex.norm_exp]; congr 1; simp [hc]; ring
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, hE, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have : |(-(2 * Real.pi) * R')| = 2 * Real.pi * |R'| := by
    rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
  rw [this]
  have := Real.exp_pos (-(2 * Real.pi * v) * R)
  nlinarith [abs_nonneg n, abs_nonneg R', abs_nonneg v, abs_nonneg n']

lemma opNorm_le_of_partials {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℂ → F}
    {L : ℂ →L[ℝ] F} {x : ℂ} (hL : HasFDerivAt G L x) {A B : F}
    (hA : HasDerivAt (fun t : ℝ => G (x + t)) A 0)
    (hB : HasDerivAt (fun t : ℝ => G (x + t * Complex.I)) B 0) : ‖L‖ ≤ ‖A‖ + ‖B‖ := by
  have hL' : HasFDerivAt G L (x + ((0 : ℝ) : ℂ)) := by simpa using hL
  have hc1 : HasDerivAt (fun t : ℝ => x + (t : ℂ)) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add x
  have hc2 : HasDerivAt (fun t : ℝ => x + (t : ℂ) * Complex.I) Complex.I 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).const_add x
  have e1 : L 1 = A := (hL'.comp_hasDerivAt (0 : ℝ) hc1).unique hA
  have hL'' : HasFDerivAt G L (x + ((0 : ℝ) : ℂ) * Complex.I) := by simpa using hL
  have e2 : L Complex.I = B := (hL''.comp_hasDerivAt (0 : ℝ) hc2).unique hB
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  have hh : h = (h.re : ℝ) • (1 : ℂ) + (h.im : ℝ) • Complex.I := by
    apply Complex.ext <;> simp
  rw [hh, map_add, map_smul, map_smul, e1, e2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 : |(h.re : ℝ)| ≤ ‖(h.re : ℝ) • (1 : ℂ) + (h.im : ℝ) • Complex.I‖ := by
    rw [← hh]; exact Complex.abs_re_le_norm h
  have h2 : |(h.im : ℝ)| ≤ ‖(h.re : ℝ) • (1 : ℂ) + (h.im : ℝ) • Complex.I‖ := by
    rw [← hh]; exact Complex.abs_im_le_norm h
  rw [← hh] at h1 h2 ⊢
  nlinarith [norm_nonneg A, norm_nonneg B]

/-- The summand in coordinates. -/
def nn (ε : Bool) (w : Fin 3 → ℝ) (X Y : ℝ) : ℝ := if ε then Nr w X Y else 1
def dnX (ε : Bool) (w : Fin 3 → ℝ) (X Y : ℝ) : ℝ := if ε then dXN w X Y else 0
def dnY (ε : Bool) (w : Fin 3 → ℝ) (X Y : ℝ) : ℝ := if ε then dYN w X Y else 0

def Sf (ε : Bool) (u v : ℝ) (w : Fin 3 → ℝ) (X Y : ℝ) : ℂ :=
  (nn ε w X Y : ℂ) * Complex.exp (TernaryThetaPartialDerivatives.uFactor w * (u : ℂ) +
    ((-(2 * Real.pi) * Rr w X Y : ℝ) : ℂ) * (v : ℂ))

lemma uFactor_re (w : Fin 3 → ℝ) (u : ℝ) :
    (TernaryThetaPartialDerivatives.uFactor w * (u : ℂ)).re = 0 := by
  simp [TernaryThetaPartialDerivatives.uFactor]

lemma hasDerivAt_nn_X (ε : Bool) (w : Fin 3 → ℝ) (X Y : ℝ) :
    HasDerivAt (fun t => nn ε w t Y) (dnX ε w X Y) X := by
  cases ε
  · simpa [nn, dnX] using hasDerivAt_const X (1 : ℝ)
  · simpa [nn, dnX] using hasDerivAt_Nr_X w X Y

lemma hasDerivAt_nn_Y (ε : Bool) (w : Fin 3 → ℝ) (X Y : ℝ) (hY : Y ≠ 0) :
    HasDerivAt (fun t => nn ε w X t) (dnY ε w X Y) Y := by
  cases ε
  · simpa [nn, dnY] using hasDerivAt_const Y (1 : ℝ)
  · simpa [nn, dnY] using hasDerivAt_Nr_Y w X Y hY

lemma abs_nn_le (ε : Bool) (w : Fin 3 → ℝ) (X : ℝ) {Y : ℝ} (hY : 0 < Y) :
    |nn ε w X Y| ≤ 1 + 2 * Real.sqrt (Rr w X Y) := by
  have := Real.sqrt_nonneg (Rr w X Y)
  cases ε
  · simp [nn]
  · simp only [nn, if_true]
    linarith [(abs_Nr_le_aux w X hY).1]

lemma abs_dnX_le (ε : Bool) (w : Fin 3 → ℝ) (X : ℝ) {Y : ℝ} (hY : 0 < Y) :
    |dnX ε w X Y| ≤ 2 * Real.sqrt (Rr w X Y) / Y := by
  cases ε
  · simp [dnX]
    first | done | positivity
  · simpa [dnX] using abs_dXN_le w X hY

lemma abs_dnY_le (ε : Bool) (w : Fin 3 → ℝ) (X : ℝ) {Y : ℝ} (hY : 0 < Y) :
    |dnY ε w X Y| ≤ 2 * Real.sqrt (Rr w X Y) / Y := by
  cases ε
  · simp [dnY]
    first | done | positivity
  · simpa [dnY] using (abs_Nr_le_aux w X hY).2

/-- Partial derivatives of `Sf` (values). -/
def dSfX (ε : Bool) (u v : ℝ) (w : Fin 3 → ℝ) (X Y : ℝ) : ℂ :=
  (dnX ε w X Y : ℂ) * Complex.exp (TernaryThetaPartialDerivatives.uFactor w * (u : ℂ) +
      ((-(2 * Real.pi) * Rr w X Y : ℝ) : ℂ) * (v : ℂ)) +
    (nn ε w X Y : ℂ) * (Complex.exp (TernaryThetaPartialDerivatives.uFactor w * (u : ℂ) +
      ((-(2 * Real.pi) * Rr w X Y : ℝ) : ℂ) * (v : ℂ)) *
      (((-(2 * Real.pi) * dXR w X Y : ℝ) : ℂ) * (v : ℂ)))

def dSfY (ε : Bool) (u v : ℝ) (w : Fin 3 → ℝ) (X Y : ℝ) : ℂ :=
  (dnY ε w X Y : ℂ) * Complex.exp (TernaryThetaPartialDerivatives.uFactor w * (u : ℂ) +
      ((-(2 * Real.pi) * Rr w X Y : ℝ) : ℂ) * (v : ℂ)) +
    (nn ε w X Y : ℂ) * (Complex.exp (TernaryThetaPartialDerivatives.uFactor w * (u : ℂ) +
      ((-(2 * Real.pi) * Rr w X Y : ℝ) : ℂ) * (v : ℂ)) *
      (((-(2 * Real.pi) * dYR w X Y : ℝ) : ℂ) * (v : ℂ)))

lemma hasDerivAt_Sf_X (ε : Bool) (u v : ℝ) (w : Fin 3 → ℝ) (X Y : ℝ) :
    HasDerivAt (fun t => Sf ε u v w t Y) (dSfX ε u v w X Y) X :=
  hasDerivAt_summand (hasDerivAt_nn_X ε w X Y) (hasDerivAt_Rr_X w X Y)
    (TernaryThetaPartialDerivatives.uFactor w * (u : ℂ)) v

lemma hasDerivAt_Sf_Y (ε : Bool) (u v : ℝ) (w : Fin 3 → ℝ) (X Y : ℝ) (hY : Y ≠ 0) :
    HasDerivAt (fun t => Sf ε u v w X t) (dSfY ε u v w X Y) Y :=
  hasDerivAt_summand (hasDerivAt_nn_Y ε w X Y hY) (hasDerivAt_Rr_Y w X Y hY)
    (TernaryThetaPartialDerivatives.uFactor w * (u : ℂ)) v

lemma norm_dSfX_le (ε : Bool) (u : ℝ) {v : ℝ} (hv : 1 ≤ v) (w : Fin 3 → ℝ) (X : ℝ) {Y : ℝ}
    (hY : 0 < Y) : ‖dSfX ε u v w X Y‖ ≤ 104 * v / Y * Real.exp (-(Real.pi * v) * Rr w X Y) := by
  refine (norm_summand_deriv_le (uFactor_re w u) v).trans ?_
  rw [abs_of_pos (by linarith : (0 : ℝ) < v)]
  exact key_ineq (Rr_nonneg w X Y) hv hY (by simpa using abs_dXR_le w X hY) (abs_dnX_le ε w X hY)
    (abs_nn_le ε w X hY)

lemma norm_dSfY_le (ε : Bool) (u : ℝ) {v : ℝ} (hv : 1 ≤ v) (w : Fin 3 → ℝ) (X : ℝ) {Y : ℝ}
    (hY : 0 < Y) : ‖dSfY ε u v w X Y‖ ≤ 104 * v / Y * Real.exp (-(Real.pi * v) * Rr w X Y) := by
  refine (norm_summand_deriv_le (uFactor_re w u) v).trans ?_
  rw [abs_of_pos (by linarith : (0 : ℝ) < v)]
  refine key_ineq (Rr_nonneg w X Y) hv hY ?_ (abs_dnY_le ε w X hY) (abs_nn_le ε w X hY)
  exact (abs_dYR_le w X hY).trans (div_le_div_of_nonneg_right (by nlinarith [Rr_nonneg w X Y]) hY.le)

/-- The summand as a function of `x ∈ ℂ`. -/
def Gf (ε : Bool) (u v : ℝ) (w : Fin 3 → ℝ) (x : ℂ) : ℂ := Sf ε u v w x.re x.im

lemma differentiableAt_Gf (ε : Bool) (u v : ℝ) (w : Fin 3 → ℝ) {x : ℂ} (hx : 0 < x.im) :
    DifferentiableAt ℝ (Gf ε u v w) x := by
  have hne : x.im ≠ 0 := hx.ne'
  have hR : DifferentiableAt ℝ (fun x : ℂ => Rr w x.re x.im) x := by
    have h : DifferentiableAt ℝ (fun p : ℝ × ℝ => Rr w p.1 p.2) (x.re, x.im) := by
      unfold Rr; fun_prop (disch := simp [hne])
    exact h.comp x (Complex.equivRealProdCLM.differentiableAt (x := x))
  have hN : DifferentiableAt ℝ (fun x : ℂ => nn ε w x.re x.im) x := by
    cases ε
    · simp only [nn, Bool.false_eq_true, if_false]; exact differentiableAt_const _
    · have h : DifferentiableAt ℝ (fun p : ℝ × ℝ => Nr w p.1 p.2) (x.re, x.im) := by
        unfold Nr; fun_prop (disch := simp [hne])
      simp only [nn, if_true]
      exact h.comp x (Complex.equivRealProdCLM.differentiableAt (x := x))
  have hN' : DifferentiableAt ℝ (fun x : ℂ => (nn ε w x.re x.im : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x hN
  have hR' : DifferentiableAt ℝ (fun x : ℂ => ((-(2 * Real.pi) * Rr w x.re x.im : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x (hR.const_mul _)
  exact hN'.mul (((differentiableAt_const _).add (hR'.mul_const _)).cexp)

lemma norm_fderiv_Gf_le (ε : Bool) (u : ℝ) {v : ℝ} (hv : 1 ≤ v) (w : Fin 3 → ℝ) {x : ℂ}
    (hx : 1 / 2 ≤ x.im) :
    ‖fderiv ℝ (Gf ε u v w) x‖ ≤ 416 * v * Real.exp (-(Real.pi * v) * Rr w x.re x.im) := by
  have hY : 0 < x.im := by linarith
  have hL := (differentiableAt_Gf ε u v w hY).hasFDerivAt
  have hA : HasDerivAt (fun t : ℝ => Gf ε u v w (x + t)) (dSfX ε u v w x.re x.im) 0 := by
    have h := HasDerivAt.comp_const_add (f := fun t => Sf ε u v w t x.im) x.re (0 : ℝ)
      (by simpa using hasDerivAt_Sf_X ε u v w x.re x.im)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp [Gf]
  have hB : HasDerivAt (fun t : ℝ => Gf ε u v w (x + t * Complex.I)) (dSfY ε u v w x.re x.im) 0 := by
    have h := HasDerivAt.comp_const_add (f := fun t => Sf ε u v w x.re t) x.im (0 : ℝ)
      (by simpa using hasDerivAt_Sf_Y ε u v w x.re x.im hY.ne')
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp [Gf, add_comm]
  refine (opNorm_le_of_partials hL hA hB).trans ?_
  have h1 := norm_dSfX_le ε u hv w x.re hY
  have h2 := norm_dSfY_le ε u hv w x.re hY
  have hE := (Real.exp_pos (-(Real.pi * v) * Rr w x.re x.im)).le
  have hc : 104 * v / x.im ≤ 208 * v := by
    rw [div_le_iff₀ hY]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hc hE]

/-- The linear part of the affine lattice parametrisation. -/
def linPart (D : CuspParam) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun u i := u 0 * D.f1 i + u 1 * D.f2 i + (u 2 * D.m) * (![0, 1, 0] : Fin 3 → ℝ) i
  map_add' a b := by ext i; simp only [Pi.add_apply]; ring
  map_smul' c a := by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma linPart_injective (D : CuspParam) : Function.Injective (linPart D) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  have h0 := congrFun hu 0
  have h1 := congrFun hu 1
  have h2 := congrFun hu 2
  simp [linPart] at h0 h1 h2
  have hdet := D.det_ne
  have e0 : u 0 * (D.f1 0 * D.f2 2 - D.f1 2 * D.f2 0) = 0 := by linear_combination D.f2 2 * h0 - D.f2 0 * h2
  have e1 : u 1 * (D.f1 0 * D.f2 2 - D.f1 2 * D.f2 0) = 0 := by linear_combination D.f1 0 * h2 - D.f1 2 * h0
  have u0 : u 0 = 0 := (mul_eq_zero.1 e0).resolve_right hdet
  have u1 : u 1 = 0 := (mul_eq_zero.1 e1).resolve_right hdet
  have u2 : u 2 = 0 := by
    have : u 2 * D.m = 0 := by rw [u0, u1] at h1; linarith
    exact (mul_eq_zero.1 this).resolve_right D.m_pos.ne'
  ext i; fin_cases i <;> simp [u0, u1, u2]

lemma pt_eq_linPart (D : CuspParam) (n : Fin 3 → ℤ) :
    D.pt n = D.p0 + linPart D (fun i => (n i : ℝ)) := by
  ext i; fin_cases i <;> simp [CuspParam.pt, linPart] <;> ring

/-- Gaussians of the lattice points are summable. -/
lemma summable_pt_gauss (D : CuspParam) {a : ℝ} (ha : 0 < a) :
    Summable (fun n : Fin 3 → ℤ => Real.exp (-a * ‖D.pt n‖ ^ 2)) := by
  obtain ⟨K, hK0, hK⟩ := (LinearMap.injective_iff_antilipschitz (linPart D)).1 (linPart_injective D)
  set K' : ℝ := (K : ℝ) + 1 with hK'
  have hK'0 : 0 < K' := by positivity
  have hb : ∀ n : Fin 3 → ℤ, ‖TernaryGaussianLattice.real n‖ ≤ K' * (‖D.pt n‖ + ‖D.p0‖) := by
    intro n
    have h1 := ZeroHomClass.bound_of_antilipschitz (linPart D) hK (TernaryGaussianLattice.real n)
    have h2 : ‖linPart D (TernaryGaussianLattice.real n)‖ ≤ ‖D.pt n‖ + ‖D.p0‖ := by
      have : linPart D (TernaryGaussianLattice.real n) = D.pt n - D.p0 := by
        rw [pt_eq_linPart]; simp only [add_sub_cancel_left]; rfl
      rw [this]; exact norm_sub_le _ _
    calc _ ≤ (K : ℝ) * ‖linPart D (TernaryGaussianLattice.real n)‖ := h1
      _ ≤ K' * (‖D.pt n‖ + ‖D.p0‖) := by
        rw [hK']
        nlinarith [norm_nonneg (linPart D (TernaryGaussianLattice.real n)), NNReal.coe_nonneg K]
  refine ((TernaryGaussianLattice.gaussian (show 0 < a / (2 * K' ^ 2) by positivity)).mul_left
    (Real.exp (a * ‖D.p0‖ ^ 2))).of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun n => ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have h := hb n
  have hq := norm_nonneg (D.pt n)
  have hr := norm_nonneg (TernaryGaussianLattice.real n)
  have hp := norm_nonneg D.p0
  have h3 : ‖TernaryGaussianLattice.real n‖ ^ 2 ≤ 2 * K' ^ 2 * (‖D.pt n‖ ^ 2 + ‖D.p0‖ ^ 2) := by
    calc _ ≤ (K' * (‖D.pt n‖ + ‖D.p0‖)) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (‖D.pt n‖ - ‖D.p0‖), sq_nonneg K']
  have h4 : a / (2 * K' ^ 2) * ‖TernaryGaussianLattice.real n‖ ^ 2 ≤ a * (‖D.pt n‖ ^ 2 + ‖D.p0‖ ^ 2) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith

lemma testFn_eq_Gf (ε : Bool) (z τ : ℍ) (w : Fin 3 → ℝ) :
    testFn ε z τ w = Gf ε τ.re τ.im w (z : ℂ) := by
  rw [testFn_apply]
  have hM : TernaryThetaMajorant.majorant z w = Rr w z.re z.im := TernaryThetaCoordinates.majorant_coordinates z w
  have hN : TernaryThetaOddSchwartz.negative z w = Nr w z.re z.im := TernaryThetaOddSchwartz.negative_formula z w
  unfold Gf Sf nn TernaryThetaPartialDerivatives.scalarTerm TernaryThetaPartialDerivatives.vFactor
  rw [hM, hN]
  cases ε <;> rfl

lemma testFn_ofComplex (ε : Bool) (τ : ℍ) (w : Fin 3 → ℝ) {x : ℂ} (hx : 0 < x.im) :
    testFn ε (UpperHalfPlane.ofComplex x) τ w = Gf ε τ.re τ.im w x := by
  rw [testFn_eq_Gf, UpperHalfPlane.ofComplex_apply_of_im_pos hx]

/-- **Crude gradient bound** (termwise differentiation of the lattice sum). -/
theorem fderiv_thetaAbs_far (D : CuspParam) (ε : Bool) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z τ : ℍ, 1 ≤ z.im → z.im < τ.im →
      ‖fderiv ℝ (fun x : ℂ => D.thetaAbs ε (UpperHalfPlane.ofComplex x) τ) (z : ℂ)‖ ≤
        K * (τ.im ^ 3 * z.im) := by
  obtain ⟨K, hK0, hK⟩ := far_gauss_sum D
  refine ⟨416 * K, by positivity, ?_⟩
  intro z τ hy hlt
  have hv1 : 1 ≤ τ.im := hy.trans hlt.le
  obtain ⟨hSg, htsum⟩ := hK z τ hy hlt
  set v := τ.im with hv
  -- a compact neighbourhood of `z` in `ℍ`
  let Kc : Set ℍ := {ζ | (ζ : ℂ) ∈ Metric.closedBall (z : ℂ) (1 / 2)}
  have himb : ∀ x : ℂ, x ∈ Metric.closedBall (z : ℂ) (1 / 2) → 1 / 2 ≤ x.im := by
    intro x hx
    have h1 : |x.im - (z : ℂ).im| ≤ ‖x - (z : ℂ)‖ := by
      simpa using Complex.abs_im_le_norm (x - (z : ℂ))
    have h2 : ‖x - (z : ℂ)‖ ≤ 1 / 2 := by simpa [dist_eq_norm] using hx
    have h3 : (z : ℂ).im = z.im := rfl
    have := (abs_le.1 (h1.trans h2)).1
    linarith
  have hKc : IsCompact Kc := by
    rw [UpperHalfPlane.isEmbedding_coe.isCompact_iff]
    have : (fun ζ : ℍ => (ζ : ℂ)) '' Kc = Metric.closedBall (z : ℂ) (1 / 2) := by
      ext y; constructor
      · rintro ⟨ζ, hζ, rfl⟩; exact hζ
      · intro hy'
        have : 0 < y.im := by linarith [himb y hy']
        exact ⟨⟨y, this⟩, hy', rfl⟩
    rw [this]; exact isCompact_closedBall _ _
  obtain ⟨c, hc, hcl⟩ := TernaryThetaCoercivity.compact_lower hKc
  set u : (Fin 3 → ℤ) → ℝ := fun n => 416 * v * Real.exp (-(Real.pi * v * c) * ‖D.pt n‖ ^ 2) with hu_def
  have hu : Summable u :=
    (summable_pt_gauss D (a := Real.pi * v * c) (by positivity)).mul_left (416 * v)
  have hfG : ∀ (w : Fin 3 → ℝ) (x : ℂ), 0 < x.im →
      (fun y : ℂ => testFn ε (UpperHalfPlane.ofComplex y) τ w) =ᶠ[nhds x] Gf ε τ.re τ.im w := by
    intro w x hx
    filter_upwards [(Complex.continuous_im.isOpen_preimage _ isOpen_Ioi).mem_nhds hx] with y hy
    exact testFn_ofComplex ε τ w hy
  have hf : ∀ n : Fin 3 → ℤ, ∀ x ∈ Metric.ball (z : ℂ) (1 / 2),
      HasFDerivAt (fun y : ℂ => testFn ε (UpperHalfPlane.ofComplex y) τ (D.pt n))
        (fderiv ℝ (Gf ε τ.re τ.im (D.pt n)) x) x := by
    intro n x hx
    have hx' : 1 / 2 ≤ x.im := himb x (Metric.ball_subset_closedBall hx)
    exact ((differentiableAt_Gf ε τ.re τ.im (D.pt n) (by linarith)).hasFDerivAt).congr_of_eventuallyEq
      (hfG _ x (by linarith))
  have hf' : ∀ n : Fin 3 → ℤ, ∀ x ∈ Metric.ball (z : ℂ) (1 / 2),
      ‖fderiv ℝ (Gf ε τ.re τ.im (D.pt n)) x‖ ≤ u n := by
    intro n x hx
    have hxc := Metric.ball_subset_closedBall hx
    have hx' : 1 / 2 ≤ x.im := himb x hxc
    have hxim : 0 < x.im := by linarith
    refine (norm_fderiv_Gf_le ε τ.re hv1 (D.pt n) hx').trans ?_
    have hcl' := hcl (UpperHalfPlane.ofComplex x) (by
      show ((UpperHalfPlane.ofComplex x : ℍ) : ℂ) ∈ Metric.closedBall (z : ℂ) (1 / 2)
      rwa [UpperHalfPlane.ofComplex_apply_of_im_pos hxim]) (D.pt n)
    have hR : TernaryThetaMajorant.majorant (UpperHalfPlane.ofComplex x) (D.pt n) = Rr (D.pt n) x.re x.im := by
      rw [TernaryThetaCoordinates.majorant_coordinates]
      simp [UpperHalfPlane.ofComplex_apply_of_im_pos hxim, Rr, UpperHalfPlane.re, UpperHalfPlane.im]
    rw [hR] at hcl'
    simp only [hu_def]
    have : Real.exp (-(Real.pi * v) * Rr (D.pt n) x.re x.im) ≤
        Real.exp (-(Real.pi * v * c) * ‖D.pt n‖ ^ 2) := by
      apply Real.exp_le_exp.2
      nlinarith [mul_le_mul_of_nonneg_left hcl' (by positivity : 0 ≤ Real.pi * v)]
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 416 * v)]
  have hf0 : Summable (fun n : Fin 3 → ℤ => testFn ε (UpperHalfPlane.ofComplex (z : ℂ)) τ (D.pt n)) := by
    simp only [UpperHalfPlane.ofComplex_apply]
    exact Summable.of_norm_bounded hSg (fun n => norm_testFn_le ε z τ (D.pt n) hv1)
  have hder := hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (z : ℂ) (1 / 2)).isPreconnected hf hf' (Metric.mem_ball_self (by norm_num)) hf0
    (Metric.mem_ball_self (by norm_num))
  have hder2 := hder.const_mul ((nrm ε τ : ℝ) : ℂ)
  have hfun : (fun x : ℂ => D.thetaAbs ε (UpperHalfPlane.ofComplex x) τ) =
      fun x => ((nrm ε τ : ℝ) : ℂ) * ∑' n : Fin 3 → ℤ, testFn ε (UpperHalfPlane.ofComplex x) τ (D.pt n) := rfl
  rw [hfun, hder2.fderiv, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (nrm_nonneg ε τ)]
  have hL : ‖∑' n : Fin 3 → ℤ, fderiv ℝ (Gf ε τ.re τ.im (D.pt n)) (z : ℂ)‖ ≤
      416 * v * ∑' n : Fin 3 → ℤ, Real.exp (-Real.pi * τ.im * TernaryThetaMajorant.majorant z (D.pt n)) := by
    refine tsum_of_norm_bounded (hSg.hasSum.mul_left (416 * v)) fun n => ?_
    have h := norm_fderiv_Gf_le ε τ.re hv1 (D.pt n) (x := (z : ℂ)) (by have := hy; simpa using (by linarith : (1:ℝ)/2 ≤ z.im))
    have hR : TernaryThetaMajorant.majorant z (D.pt n) = Rr (D.pt n) (z : ℂ).re (z : ℂ).im :=
      TernaryThetaCoordinates.majorant_coordinates z _
    rw [hR]
    convert h using 3
    ring
  have hnrm := nrm_le ε τ hv1
  have hnrm0 := nrm_nonneg ε τ
  calc nrm ε τ * ‖∑' n : Fin 3 → ℤ, fderiv ℝ (Gf ε τ.re τ.im (D.pt n)) (z : ℂ)‖
      ≤ v ^ 2 * (416 * v * (K * z.im)) :=
        mul_le_mul hnrm (hL.trans (mul_le_mul_of_nonneg_left htsum (by positivity))) (norm_nonneg _)
          (by positivity)
    _ = _ := by ring

end GradFar

end DirichletWeylBound.POS.CuspSplit
