module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.CuspHessPoly
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.CuspHessTsum
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.CuspHessCompare
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.CuspHessLattice
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.CuspSplitAssemble

set_option maxSynthPendingDepth 3

/-!
# The crude Hessian bound for the theta kernel in `z`
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.CuspSplit
open UpperHalfPlane Complex

/-- The constant term of the prefactor: `1` (even), `0` (odd). -/
def pc0 (ε : Bool) : ℝ := if ε then 0 else 1
/-- The `B₁` coefficient of the prefactor. -/
def pc1 (ε : Bool) : ℝ := if ε then 1 else 0
/-- The `B₂` coefficient of the prefactor. -/
def pc2 (ε : Bool) : ℝ := if ε then -1 else 0

lemma one_le_sqrt_two_pi (τ : ℍ) (hv : Real.sqrt 3 / 2 ≤ τ.im) : 1 ≤ Real.sqrt (2 * Real.pi * τ.im) := by
  apply Real.one_le_sqrt.mpr
  have h3 : (1 : ℝ) ≤ Real.sqrt 3 := sqrt3_ge_one
  nlinarith [Real.pi_gt_three]

lemma profX_eq (τ : ℍ) (hv : Real.sqrt 3 / 2 ≤ τ.im) (p : Fin 3 → ℝ) (ζ : ℂ) (hζ : 0 < ζ.im) :
    profX (p, ⟨Real.sqrt (2 * Real.pi * τ.im), one_le_sqrt_two_pi τ hv⟩) ζ =
      2 * Real.pi * τ.im * TernaryThetaMajorant.majorant ⟨ζ, hζ⟩ p := by
  have hy : ζ.im ≠ 0 := hζ.ne'
  have hσ2 : Real.sqrt (2 * Real.pi * τ.im) ^ 2 = 2 * Real.pi * τ.im :=
    Real.sq_sqrt (by have := τ.im_pos; positivity)
  have hσ0 : Real.sqrt (2 * Real.pi * τ.im) ≠ 0 := by
    have := one_le_sqrt_two_pi τ hv; positivity
  rw [TernaryThetaCoordinates.majorant_coordinates]
  rw [show (⟨ζ, hζ⟩ : ℍ).im = ζ.im from rfl, show (⟨ζ, hζ⟩ : ℍ).re = ζ.re from rfl]
  conv_rhs => rw [← hσ2]
  simp only [profX, gX, gA, gB1, gB2, gS]
  field_simp
  ring

/-- The test function is the real profile times a unimodular phase. -/
lemma testFn_eq_prof (ε : Bool) (τ : ℍ) (hv : Real.sqrt 3 / 2 ≤ τ.im) (p : Fin 3 → ℝ) (ζ : ℂ)
    (hζ : 0 < ζ.im) :
    testFn ε (UpperHalfPlane.ofComplex ζ) τ p =
      (profF (pc0 ε) (pc1 ε) (pc2 ε) (p, ⟨Real.sqrt (2 * Real.pi * τ.im), one_le_sqrt_two_pi τ hv⟩) ζ) •
        Complex.exp (((2 * Real.pi * TernaryTraceZero.quadratic p * τ.re : ℝ) : ℂ) * Complex.I) := by
  have hz : UpperHalfPlane.ofComplex ζ = ⟨ζ, hζ⟩ := UpperHalfPlane.ofComplex_apply_of_im_pos hζ
  rw [hz, testFn_apply]
  set z : ℍ := ⟨ζ, hζ⟩ with hzdef
  have hre : z.re = ζ.re := rfl
  have him : z.im = ζ.im := rfl
  have hy : ζ.im ≠ 0 := hζ.ne'
  set σ := Real.sqrt (2 * Real.pi * τ.im) with hσ
  have hσ2 : σ ^ 2 = 2 * Real.pi * τ.im := Real.sq_sqrt (by have := τ.im_pos; positivity)
  have hσ1 : 1 ≤ σ := one_le_sqrt_two_pi τ hv
  have hσ0 : σ ≠ 0 := by positivity
  -- the Gaussian part
  have hX : profX (p, ⟨σ, hσ1⟩) ζ = 2 * Real.pi * τ.im * TernaryThetaMajorant.majorant z p :=
    profX_eq τ hv p ζ hζ
  have hst : TernaryThetaPartialDerivatives.scalarTerm z τ.re τ.im p =
      ((Real.exp (-profX (p, ⟨σ, hσ1⟩) ζ) : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * TernaryTraceZero.quadratic p * τ.re : ℝ) : ℂ) * Complex.I) := by
    unfold TernaryThetaPartialDerivatives.scalarTerm TernaryThetaPartialDerivatives.uFactor
      TernaryThetaPartialDerivatives.vFactor
    rw [hX, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hst, Complex.real_smul]
  have hQ : (if ε then ((TernaryThetaOddSchwartz.negative z p : ℝ) : ℂ) else 1) =
      ((gQ (fun i : Idx => i.1 0) (fun i : Idx => i.1 1) (fun i : Idx => i.1 2)
        (fun i : Idx => i.2.1) (pc0 ε) (pc1 ε) (pc2 ε) (fun i : Idx => (i.2.1)⁻¹)
        (p, ⟨σ, hσ1⟩) ζ : ℝ) : ℂ) := by
    cases ε
    · simp [gQ, pc0, pc1, pc2]
    · simp only [if_true, gQ, pc0, pc1, pc2, TernaryThetaOddSchwartz.negative_formula, hre, him,
        gB1, gB2, gS]
      push_cast
      have hσc : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ0
      have hyc : (ζ.im : ℂ) ≠ 0 := by exact_mod_cast hy
      field_simp
      ring
  rw [hQ]
  simp only [profF]
  push_cast
  ring

/-- **Crude Hessian bound** for the theta kernel in `z`. -/
theorem thetaAbs_hess_crude_main (D : CuspParam) (ε : Bool) :
    ∃ (C Y : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ w : ℍ, Y ≤ w.im → ∀ τ ∈ ModularGroup.fdo, τ.im ≤ w.im →
      ContDiffAt ℝ 2 (fun x : ℂ => D.thetaAbs ε (UpperHalfPlane.ofComplex x) τ) (w : ℂ) ∧
      ‖fderiv ℝ (fderiv ℝ (fun x : ℂ => D.thetaAbs ε (UpperHalfPlane.ofComplex x) τ)) (w : ℂ)‖ ≤
        C * w.im ^ N := by
  obtain ⟨K, hK, hprof⟩ := profile_bounds (pc0 ε) (pc1 ε) (pc2 ε)
  set c : ℝ := Real.pi * Real.sqrt 3 / 200 with hc
  have hcpos : 0 < c := by positivity
  obtain ⟨Ks, Ys, hKs, hsum⟩ := D.sum_exp_majorant hcpos
  refine ⟨32 * K * Ks, max Ys 1, 1, by positivity, fun w hw τ hτ hle => ?_⟩
  have hYs : Ys ≤ w.im := (le_max_left _ _).trans hw
  have hy1 : 1 ≤ w.im := (le_max_right _ _).trans hw
  have hy0 : 0 < w.im := by linarith
  have hv : Real.sqrt 3 / 2 ≤ τ.im := by
    have := ModularGroup.three_lt_four_mul_im_sq_of_mem_fdo hτ
    have h2 : Real.sqrt 3 ≤ 2 * τ.im :=
      Real.sqrt_le_iff.mpr ⟨by nlinarith [τ.im_pos], by nlinarith⟩
    linarith
  have hσ1 := one_le_sqrt_two_pi τ hv
  set y := w.im with hy
  set σ := Real.sqrt (2 * Real.pi * τ.im) with hσ
  let ω : (Fin 3 → ℤ) → ℂ := fun n =>
    Complex.exp (((2 * Real.pi * TernaryTraceZero.quadratic (D.pt n) * τ.re : ℝ) : ℂ) * Complex.I)
  have hω : ∀ n, ‖ω n‖ = 1 := fun n => Complex.norm_exp_ofReal_mul_I _
  let G : (Fin 3 → ℤ) → ℂ → ℂ := fun n ζ =>
    profF (pc0 ε) (pc1 ε) (pc2 ε) (D.pt n, ⟨σ, hσ1⟩) ζ • ω n
  let s : Set ℂ := Metric.ball (w : ℂ) (y / 2)
  have hso : IsOpen s := Metric.isOpen_ball
  have hconn : IsPreconnected s := (convex_ball _ _).isPreconnected
  have hs_mem : ∀ ζ ∈ s, y / 2 < ζ.im ∧ ζ.im < 3 * y / 2 ∧ |ζ.re - w.re| < y / 2 := by
    intro ζ hζ
    have h := Complex.dist_eq ζ w ▸ (Metric.mem_ball.mp hζ)
    have h1 : |ζ.im - w.im| ≤ ‖ζ - w‖ := by
      simpa using Complex.abs_im_le_norm (ζ - w)
    have h2 : |ζ.re - w.re| ≤ ‖ζ - w‖ := by
      simpa using Complex.abs_re_le_norm (ζ - w)
    have h3 := abs_lt.mp (h1.trans_lt h)
    refine ⟨by linarith [h3.1], by linarith [h3.2], h2.trans_lt h⟩
  -- the bounds on the ball
  set M : (Fin 3 → ℤ) → ℝ := fun n => TernaryThetaMajorant.majorant w (D.pt n) with hM
  have key : ∀ n, ∀ ζ ∈ s, ContDiffAt ℝ 2 (G n) ζ ∧ ‖G n ζ‖ ≤ K * Real.exp (-c * M n) ∧
      ‖fderiv ℝ (G n) ζ‖ ≤ K * (2 / y) * Real.exp (-c * M n) ∧
      ‖fderiv ℝ (fderiv ℝ (G n)) ζ‖ ≤ K * (2 / y) ^ 2 * Real.exp (-c * M n) := by
    intro n ζ hζ
    obtain ⟨hy2, hy3, hx⟩ := hs_mem ζ hζ
    have hζ0 : 0 < ζ.im := by linarith
    obtain ⟨h1, h2, h3, h4⟩ := hprof (D.pt n, ⟨σ, hσ1⟩) (ω n) ζ hζ0
    have hX := profX_eq τ hv (D.pt n) ζ hζ0
    have hcmp := majorant_le_comparison w ⟨ζ, hζ0⟩ (by
        show |w.re - ζ.re| ≤ ζ.im
        rw [abs_sub_comm]; linarith) (by show y ≤ 2 * ζ.im; linarith) (by show ζ.im ≤ 2 * y; linarith)
        (D.pt n)
    have hMn : 0 ≤ TernaryThetaMajorant.majorant ⟨ζ, hζ0⟩ (D.pt n) := TernaryThetaMajorant.nonneg _ _
    have hexp : Real.exp (-(profX (D.pt n, ⟨σ, hσ1⟩) ζ / 2)) ≤ Real.exp (-c * M n) := by
      apply Real.exp_le_exp.mpr
      rw [hX]
      have hMw : M n ≤ 100 * TernaryThetaMajorant.majorant ⟨ζ, hζ0⟩ (D.pt n) := hcmp
      have hM0 : 0 ≤ M n := TernaryThetaMajorant.nonneg _ _
      have : c * M n ≤ Real.pi * τ.im * TernaryThetaMajorant.majorant ⟨ζ, hζ0⟩ (D.pt n) := by
        have h3 : (0 : ℝ) < Real.pi := Real.pi_pos
        have : Real.sqrt 3 / 2 * (M n / 100) ≤ τ.im * TernaryThetaMajorant.majorant ⟨ζ, hζ0⟩ (D.pt n) := by
          have : M n / 100 ≤ TernaryThetaMajorant.majorant ⟨ζ, hζ0⟩ (D.pt n) := by linarith
          calc Real.sqrt 3 / 2 * (M n / 100) ≤ τ.im * (M n / 100) := by gcongr
            _ ≤ _ := by gcongr
        calc c * M n = Real.pi * (Real.sqrt 3 / 2 * (M n / 100)) := by rw [hc]; ring
          _ ≤ Real.pi * (τ.im * TernaryThetaMajorant.majorant ⟨ζ, hζ0⟩ (D.pt n)) := by gcongr
          _ = _ := by ring
      nlinarith
    have hinv : ζ.im⁻¹ ≤ 2 / y := by
      rw [inv_eq_one_div, div_le_div_iff₀ hζ0 hy0]; linarith
    have hinv0 : 0 ≤ ζ.im⁻¹ := inv_nonneg.mpr hζ0.le
    have E0 := (Real.exp_pos (-c * M n)).le
    rw [hω n, mul_one] at h2 h3 h4
    refine ⟨h1, ?_, ?_, ?_⟩
    · refine h2.trans ?_
      exact mul_le_mul_of_nonneg_left hexp hK
    · have : K * ζ.im⁻¹ * Real.exp (-(profX (D.pt n, ⟨σ, hσ1⟩) ζ / 2)) ≤
          K * (2 / y) * Real.exp (-c * M n) := by gcongr
      exact h3.trans this
    · have : K * ζ.im⁻¹ ^ 2 * Real.exp (-(profX (D.pt n, ⟨σ, hσ1⟩) ζ / 2)) ≤
          K * (2 / y) ^ 2 * Real.exp (-c * M n) := by gcongr
      exact h4.trans this
  obtain ⟨hsumm, hsumb⟩ := hsum w hYs
  have hE0 : ∀ n, 0 ≤ Real.exp (-c * M n) := fun n => (Real.exp_pos _).le
  obtain ⟨hS, hSb⟩ := contDiffAt_two_tsum G hso hconn
    (fun n ζ hζ => (key n ζ hζ).1.contDiffWithinAt)
    (u0 := fun n => K * Real.exp (-c * M n)) (u1 := fun n => K * (2 / y) * Real.exp (-c * M n))
    (u2 := fun n => K * (2 / y) ^ 2 * Real.exp (-c * M n))
    (hsumm.mul_left _) (hsumm.mul_left _) (hsumm.mul_left _)
    (fun n ζ hζ => (key n ζ hζ).2.1) (fun n ζ hζ => (key n ζ hζ).2.2.1)
    (fun n ζ hζ => (key n ζ hζ).2.2.2) (w := (w : ℂ)) (Metric.mem_ball_self (by positivity))
  set S : ℂ → ℂ := fun ζ => ∑' n, G n ζ with hSdef
  have heq : (fun x : ℂ => D.thetaAbs ε (UpperHalfPlane.ofComplex x) τ) =ᶠ[nhds (w : ℂ)]
      fun x => (nrm ε τ : ℂ) * S x := by
    filter_upwards [isOpen_upper.mem_nhds (show (w : ℂ) ∈ upper from hy0)] with x hx
    unfold CuspParam.thetaAbs
    congr 1
    refine tsum_congr fun n => ?_
    exact testFn_eq_prof ε τ hv (D.pt n) x hx
  refine ⟨(contDiffAt_const.mul hS).congr_of_eventuallyEq heq, ?_⟩
  have hev : ∀ᶠ x in nhds (w : ℂ), DifferentiableAt ℝ S x :=
    (hS.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have h1 : fderiv ℝ (fun x : ℂ => D.thetaAbs ε (UpperHalfPlane.ofComplex x) τ) =ᶠ[nhds (w : ℂ)]
      fun x => (nrm ε τ : ℂ) • fderiv ℝ S x := by
    filter_upwards [Filter.EventuallyEq.fderiv (𝕜 := ℝ) heq, hev] with x h1 h2
    rw [h1]
    exact fderiv_const_mul h2 _
  have hS1 : DifferentiableAt ℝ (fderiv ℝ S) (w : ℂ) :=
    (hS.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [h1.fderiv_eq, fderiv_fun_const_smul hS1, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (nrm_nonneg_aux ε τ)]
  have hnrm : nrm ε τ ≤ 8 * y ^ 2 := by
    refine (nrm_le_eight ε τ hv).trans ?_
    have := τ.im_pos
    nlinarith
  have hsb : ‖fderiv ℝ (fderiv ℝ S) (w : ℂ)‖ ≤ K * (2 / y) ^ 2 * (Ks * y) := by
    refine hSb.trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hsumb (by positivity)
  calc nrm ε τ * ‖fderiv ℝ (fderiv ℝ S) (w : ℂ)‖ ≤ (8 * y ^ 2) * (K * (2 / y) ^ 2 * (Ks * y)) :=
        mul_le_mul hnrm hsb (norm_nonneg _) (by positivity)
    _ = 32 * K * Ks * y ^ 1 := by field_simp; ring

end DirichletWeylBound.POS.CuspSplit
