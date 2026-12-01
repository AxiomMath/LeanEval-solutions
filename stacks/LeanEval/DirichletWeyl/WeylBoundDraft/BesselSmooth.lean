module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselJ
public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselK
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BesselSmooth

open Complex MeasureTheory Set Filter
open scoped Topology ContDiff

/-- Smoothness follows by iterating the genuine Poisson-integral derivative recurrence. -/
lemma contDiffOn_J_finite (n : ℕ) {ν : ℂ} (hν : -(1 / 2 : ℝ) < ν.re) :
    ContDiffOn ℝ n (BesselJ.J ν) (Ioi 0) := by
  induction n generalizing ν with
  | zero => simpa only [Nat.cast_zero, contDiffOn_zero] using BesselJ.continuousOn_J hν
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by simp,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨?_, by simp, ?_⟩
    · intro x hx
      exact (BesselJ.hasDerivAt_J_standard hν hx).differentiableAt.differentiableWithinAt
    · have hi : ContDiffOn ℝ n (fun x : ℝ => x⁻¹) (Ioi 0) :=
        contDiffOn_id.inv (fun x hx => ne_of_gt hx)
      have hc : ContDiffOn ℝ n (fun x : ℝ => ν / (x : ℂ)) (Ioi 0) := by
        simpa only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.ofReal_inv, div_eq_mul_inv] using
          (show ContDiffOn ℝ n (fun _ : ℝ => ν) (Ioi 0) from contDiffOn_const).mul
            (Complex.ofRealCLM.contDiff.comp_contDiffOn hi)
      apply ((hc.mul (ih hν)).sub (ih (ν := ν + 1) (by norm_num; linarith))).congr
      intro x hx
      exact (BesselJ.hasDerivAt_J_standard hν hx).deriv

/-- The actual Bessel J is C-infinity on the positive argument axis. -/
theorem contDiffOn_J {ν : ℂ} (hν : -(1 / 2 : ℝ) < ν.re) :
    ContDiffOn ℝ ∞ (BesselJ.J ν) (Ioi 0) :=
  contDiffOn_infty.mpr fun n => contDiffOn_J_finite n hν

/-- The symmetric derivative recurrence bootstraps the Gaussian-dominated actual K integral. -/
lemma contDiffOn_K_finite (n : ℕ) (ν : ℂ) :
    ContDiffOn ℝ n (BesselK.K ν) (Ioi 0) := by
  induction n generalizing ν with
  | zero =>
    simpa only [Nat.cast_zero, contDiffOn_zero] using (BesselK.differentiableOn_K_x ν).continuousOn
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by simp,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨BesselK.differentiableOn_K_x ν, by simp, ?_⟩
    apply (((ih (ν + 1)).add (ih (ν - 1))).neg.div_const (2 : ℂ)).congr
    intro x hx
    exact (BesselK.hasDerivAt_K_x ν hx).deriv

/-- The actual modified Bessel K is C-infinity on the positive argument axis at every order. -/
theorem contDiffOn_K (ν : ℂ) : ContDiffOn ℝ ∞ (BesselK.K ν) (Ioi 0) :=
  contDiffOn_infty.mpr fun n => contDiffOn_K_finite n ν

theorem contDiffAt_J {ν : ℂ} (hν : -(1 / 2 : ℝ) < ν.re) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ ∞ (BesselJ.J ν) x :=
  (contDiffOn_J hν).contDiffAt (Ioi_mem_nhds hx)

theorem contDiffAt_K (ν : ℂ) {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ ∞ (BesselK.K ν) x :=
  (contDiffOn_K ν).contDiffAt (Ioi_mem_nhds hx)

end DirichletWeylBound.BesselSmooth
