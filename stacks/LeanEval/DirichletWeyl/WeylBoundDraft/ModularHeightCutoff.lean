module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareUpperSupport
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ModularHeightCutoff
open UpperHalfPlane Matrix CongruenceSubgroup PoincareSeries KloostermanCosets
open scoped MatrixGroups ContDiff

def tailSeed (Y y : ℝ) : ℂ := (Real.smoothTransition (y/Y-1) : ℂ)

def cutoff (Y : ℝ) (z : ℍ) : ℂ :=
  1 - PoincareSeries.series (1 : DirichletCharacter ℂ 1) 0 (tailSeed Y) z

lemma tailSeed_smooth (Y : ℝ) : ContDiff ℝ ∞ (tailSeed Y) := by
  exact Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
    ((contDiff_id.div_const Y).sub contDiff_const))

lemma tailSeed_zero {Y y : ℝ} (hY : 0 < Y) (hy : y ≤ Y) : tailSeed Y y = 0 := by
  unfold tailSeed
  rw [Real.smoothTransition.zero_of_nonpos (by
    have h := (div_le_one hY).mpr hy
    linarith),Complex.ofReal_zero]

lemma tailSeed_one {Y y : ℝ} (hY : 0 < Y) (hy : 2*Y ≤ y) : tailSeed Y y = 1 := by
  unfold tailSeed
  rw [Real.smoothTransition.one_of_one_le (by
    have h := (le_div_iff₀ hY).mpr hy
    linarith),Complex.ofReal_one]

lemma trivial_nebentypus (g : Gamma0 1) : nebentypus (1 : DirichletCharacter ℂ 1) g = 1 := by
  rw [nebentypus_apply]
  have he : (g.val 1 1 : ZMod 1) = 1 := Subsingleton.elim _ _
  rw [he,map_one,one_pow]

lemma invariant (Y : ℝ) (g : SL(2,ℤ)) (z : ℍ) : cutoff Y (g • z) = cutoff Y z := by
  let a : Gamma0 1 := ⟨g,Gamma0_mem.mpr (Subsingleton.elim _ _)⟩
  have h := series_smul (1 : DirichletCharacter ℂ 1) 0 (tailSeed Y) a z
  rw [trivial_nebentypus,one_mul] at h
  exact congrArg (fun w : ℂ => 1-w) h

lemma smooth {Y : ℝ} (hY : 0 < Y) :
    ContDiffOn ℝ ∞ (fun w : ℂ => cutoff Y (UpperHalfPlane.ofComplex w)) {w | 0 < w.im} :=
  contDiffOn_const.sub (contDiffOn_series (1 : DirichletCharacter ℂ 1) 0 (tailSeed Y)
    hY (fun _ hy => tailSeed_zero hY hy.le) (tailSeed_smooth Y))

lemma series_eq_tail {Y : ℝ} (hY : 0 < Y) (z : ℍ) (hz : 1/z.im < Y) :
    PoincareSeries.series (1 : DirichletCharacter ℂ 1) 0 (tailSeed Y) z = tailSeed Y z.im := by
  classical
  unfold PoincareSeries.series
  have he (u : LeftCoset 1) (hu : u ≠ coset (1 : Gamma0 1)) :
      PoincareSeries.term (1 : DirichletCharacter ℂ 1) 0 (tailSeed Y) u z = 0 := by
    let g := canonicalRepresentative u
    have hcan := (canonicalRepresentative_spec u).2
    rcases hcan with hc | ⟨hc,hd⟩
    · have hb := PoincareUpperSupport.im_le_inv g.val z (by dsimp [g];omega)
      have hs := tailSeed_zero hY (hb.trans hz.le)
      rw [←(canonicalRepresentative_spec u).1,term_coset,PoincareSeries.matrixTerm,seed,hs,mul_zero,mul_zero]
    · have hcos : coset g = coset (1 : Gamma0 1) := by
        apply (coset_eq_iff _ _).mpr
        left
        ext j
        fin_cases j <;> simp [g,hc,hd]
      exact (hu ((canonicalRepresentative_spec u).1.symm.trans hcos)).elim
  rw [tsum_eq_single (coset (1 : Gamma0 1)) he]
  simp only [term_coset,PoincareSeries.matrixTerm,trivial_nebentypus,inv_one,one_mul,seed,
    Int.cast_zero,zero_mul,Complex.exp_zero,one_mul,Subgroup.coe_one,one_smul]

lemma cutoff_eq_height {Y : ℝ} (hY : 0 < Y) (z : ℍ) (hz : 1/z.im < Y) :
    cutoff Y z = 1-tailSeed Y z.im := by
  rw [cutoff,series_eq_tail hY z hz]

lemma cutoff_fd {Y : ℝ} (hY : 3 ≤ Y) (z : ℍ) (hz : z ∈ ModularGroup.fd) :
    cutoff Y z = 1-tailSeed Y z.im := by
  have hh : 1/2 ≤ z.im := by
    have h := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz
    nlinarith [z.im_pos]
  have ht : 1/z.im ≤ 2 := (div_le_iff₀ z.im_pos).mpr (by linarith)
  exact cutoff_eq_height (by linarith) z (by linarith)

lemma cutoff_zero_fd {Y : ℝ} (hY : 3 ≤ Y) (z : ℍ) (hz : z ∈ ModularGroup.fd)
    (hy : 2*Y ≤ z.im) : cutoff Y z = 0 := by
  rw [cutoff_fd hY z hz,tailSeed_one (by linarith) hy,sub_self]

lemma cutoff_one_fd {Y : ℝ} (hY : 3 ≤ Y) (z : ℍ) (hz : z ∈ ModularGroup.fd)
    (hy : z.im ≤ Y) : cutoff Y z = 1 := by
  rw [cutoff_fd hY z hz,tailSeed_zero (by linarith) hy,sub_zero]

lemma cutoff_range {Y : ℝ} (hY : 3 ≤ Y) (z : ℍ) :
    0 ≤ (cutoff Y z).re ∧ (cutoff Y z).re ≤ 1 ∧ (cutoff Y z).im = 0 := by
  obtain ⟨g,hg⟩ := ModularGroup.exists_smul_mem_fd z
  rw [←invariant Y g z,cutoff_fd hY _ hg]
  simp only [tailSeed,Complex.sub_re,Complex.one_re,Complex.ofReal_re,
    Complex.sub_im,Complex.one_im,Complex.ofReal_im,sub_self]
  exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _),True.intro⟩

lemma cutoff_eventually_one (z : ℍ) : ∀ᶠ Y : ℝ in Filter.atTop, cutoff Y z = 1 := by
  obtain ⟨g,hg⟩ := ModularGroup.exists_smul_mem_fd z
  filter_upwards [Filter.eventually_ge_atTop (max 3 (g • z).im)] with Y hY
  rw [←invariant Y g z]
  exact cutoff_one_fd ((le_max_left _ _).trans hY) _ hg ((le_max_right _ _).trans hY)

end DirichletWeylBound.ModularHeightCutoff
