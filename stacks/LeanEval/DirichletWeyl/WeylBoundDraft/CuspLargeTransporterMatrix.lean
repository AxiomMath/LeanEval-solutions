module
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspTransporterConjugation

set_option maxSynthPendingDepth 3

noncomputable section
@[expose] public section
namespace DirichletWeylBound.CuspLargeTransporterMatrix
open Complex UpperHalfPlane Matrix CuspTransporterConjugation
open scoped MatrixGroups

/-- At large height the same genuine Mobius calculation gives linear rather than reciprocal growth. -/
theorem entries_le {a : ℝ} (ha : 1 ≤ a)
    (g : GL (Fin 2) ℝ) (hg : g.det = 1) (z w : UpperHalfPlane)
    (hz : z.re ∈ Set.Icc (0:ℝ) 1 ∧ z.im ∈ Set.Icc a (2*a))
    (hw : w.re ∈ Set.Icc (0:ℝ) 1 ∧ w.im ∈ Set.Icc a (2*a))
    (hgw : g • z = w) : ∀ i j : Fin 2, |g i j| ≤ 12*a := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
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
  have hwN : ‖(w:ℂ)‖ ≤ 3*a := by
    have hh := Complex.norm_le_abs_re_add_abs_im (w:ℂ)
    simp only [coe_re,coe_im] at hh
    rw [abs_of_nonneg hw.1.1,abs_of_pos w.im_pos] at hh
    linarith [hw.1.2,hw.2.2]
  have hN : ‖num g z‖ ≤ 6*a := by
    have he := coe_smul_of_det_pos (g := g) (by rw [hdet];norm_num) z
    rw [hgw] at he
    have he' : num g z=(w:ℂ)*denom g z := ((eq_div_iff (denom_ne_zero g z)).mp he).symm
    rw [he',norm_mul]
    nlinarith [norm_nonneg (w:ℂ),norm_nonneg (denom g z)]
  have hx : |(z:ℂ).re| ≤ 1 := by
    rw [coe_re]
    exact abs_le.mpr ⟨by linarith [hz.1.1],hz.1.2⟩
  have hr0 := CuspTransporterScalar.row_coefficients_le zero_lt_one le_rfl (ha.trans hz.2.1) hx (by positivity : (0:ℝ) ≤ 6*a) hN
  have hr1 := CuspTransporterScalar.row_coefficients_le zero_lt_one le_rfl (ha.trans hz.2.1) hx (by norm_num : (0:ℝ) ≤ 2) hD
  simp only [div_one] at hr0 hr1
  intro i j
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · nlinarith [hr0.1]
  · nlinarith [hr0.2]
  · nlinarith [hr1.1]
  · nlinarith [hr1.2]

/-- The large-height bound in any fixed genuine cusp chart. -/
theorem conjugated_entries_le {a : ℝ} (ha : 1 ≤ a)
    (S g : GL (Fin 2) ℝ) (hg : g.det = 1) (z w : UpperHalfPlane)
    (hz : z.re ∈ Set.Icc (0:ℝ) 1 ∧ z.im ∈ Set.Icc a (2*a))
    (hw : w.re ∈ Set.Icc (0:ℝ) 1 ∧ w.im ∈ Set.Icc a (2*a))
    (hgw : g • (S • z) = S • w) : ∀ i j : Fin 2, |g i j| ≤ conjugationConstant S*a := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  let h : GL (Fin 2) ℝ := S⁻¹*g*S
  have hh : h.det = 1 := by dsimp [h];simp [map_mul,map_inv,hg]
  have he : h • z = w := by
    have h' := congrArg (fun t : UpperHalfPlane => S⁻¹ • t) hgw
    simpa [h,mul_smul] using h'
  have hb := entries_le ha h hh z w hz hw he
  let A := entrySum (S:Matrix (Fin 2) (Fin 2) ℝ)+1
  let B := entrySum ((S⁻¹ : GL (Fin 2) ℝ):Matrix (Fin 2) (Fin 2) ℝ)+1
  have hA : 0 ≤ A := by dsimp [A];linarith [entrySum_nonneg (S:Matrix (Fin 2) (Fin 2) ℝ)]
  have hB : 0 ≤ B := by dsimp [B];linarith [entrySum_nonneg ((S⁻¹ : GL (Fin 2) ℝ):Matrix (Fin 2) (Fin 2) ℝ)]
  have hs (i j : Fin 2) : |S i j| ≤ A := (abs_entry_le _ i j).trans (by dsimp [A];linarith)
  have hv (i j : Fin 2) : |S⁻¹ i j| ≤ B := (abs_entry_le _ i j).trans (by dsimp [B];linarith)
  have hleft := mul_entry_le (S:Matrix (Fin 2) (Fin 2) ℝ) (h:Matrix (Fin 2) (Fin 2) ℝ) hA hs hb
  have hfull := mul_entry_le ((S:Matrix (Fin 2) (Fin 2) ℝ)*(h:Matrix (Fin 2) (Fin 2) ℝ))
    ((S⁻¹ : GL (Fin 2) ℝ):Matrix (Fin 2) (Fin 2) ℝ) (by positivity : 0 ≤ 2*A*(12*a)) hleft hv
  have hid : S*h*S⁻¹=g := by dsimp [h];group
  intro i j
  have h' := hfull i j
  change |(S*h*S⁻¹) i j| ≤ _ at h'
  rw [hid] at h'
  convert h' using 1
  dsimp [A,B,conjugationConstant]
  ring

end DirichletWeylBound.CuspLargeTransporterMatrix
