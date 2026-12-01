module
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspTransporterScalar

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.CuspTransporterMatrix
open Complex UpperHalfPlane Matrix
open scoped MatrixGroups

/-- Actual det-one Mobius transport between two points of a thin box bounds all matrix entries. -/
theorem entries_le {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (g : GL (Fin 2) ℝ) (hg : g.det = 1) (z w : UpperHalfPlane)
    (hz : z.re ∈ Set.Icc (0:ℝ) 1 ∧ z.im ∈ Set.Icc a (2*a))
    (hw : w.re ∈ Set.Icc (0:ℝ) 1 ∧ w.im ∈ Set.Icc a (2*a))
    (hgw : g • z = w) : ∀ i j : Fin 2, |g i j| ≤ 12/a := by
  have hdet : g.det.val = 1 := congrArg Units.val hg
  have hratio := z.im_smul_eq_div_normSq g
  rw [hgw,hdet,abs_one,one_mul] at hratio
  have hDpos := normSq_denom_pos g z.im_ne_zero
  have hmul : w.im*Complex.normSq (denom g z)=z.im := (eq_div_iff (ne_of_gt hDpos)).mp hratio
  have hDsq : Complex.normSq (denom g z) ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right hw.2.1 hDpos.le
    rw [hmul] at h
    nlinarith [hz.2.2]
  have hD : ‖denom g z‖ ≤ 2 := by
    have hn := Complex.sq_norm (denom g z)
    nlinarith [norm_nonneg (denom g z)]
  have hwN : ‖(w:ℂ)‖ ≤ 3 := by
    have hh := Complex.norm_le_abs_re_add_abs_im (w:ℂ)
    simp only [coe_re,coe_im] at hh
    rw [abs_of_nonneg hw.1.1,abs_of_pos w.im_pos] at hh
    change ‖(w:ℂ)‖ ≤ 3
    linarith [hw.1.2,hw.2.2]
  have hN : ‖num g z‖ ≤ 6 := by
    have he := coe_smul_of_det_pos (g := g) (by rw [hdet];norm_num) z
    rw [hgw] at he
    have he' : num g z=(w:ℂ)*denom g z := ((eq_div_iff (denom_ne_zero g z)).mp he).symm
    rw [he',norm_mul]
    nlinarith [norm_nonneg (w:ℂ),norm_nonneg (denom g z)]
  have hx : |(z:ℂ).re| ≤ 1 := by
    rw [coe_re]
    exact abs_le.mpr ⟨by linarith [hz.1.1],hz.1.2⟩
  have hr0 := CuspTransporterScalar.row_coefficients_le ha ha1 hz.2.1 hx (by norm_num : (0:ℝ) ≤ 6) hN
  have hr1 := CuspTransporterScalar.row_coefficients_le ha ha1 hz.2.1 hx (by norm_num : (0:ℝ) ≤ 2) hD
  intro i j
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · exact hr0.1.trans (by gcongr;norm_num)
  · simpa only [show (2:ℝ)*6=12 by norm_num] using hr0.2
  · exact hr1.1.trans (by gcongr;norm_num)
  · exact hr1.2.trans (by gcongr;norm_num)

end DirichletWeylBound.CuspTransporterMatrix
