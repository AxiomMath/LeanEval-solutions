module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellMellinPhase
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveIntervalCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.CubicPhaseMellin

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SinhShellScalarCutoff
open ProductMellin CubicPhaseMellin

/-- The scalar residual argument on the normalized shell, smoothly extended to radius zero. -/
def normalized (p : Space 4×(ℝ×ℝ)) : ℝ :=
  ratio (expPoint p.1)*(Real.cosh (p.2.1*p.2.2)/SinhShellMellinPhase.scale p.2)^2

lemma positive (p : Space 4×(ℝ×ℝ)) : 0<normalized p :=
  mul_pos (ratio_pos (expPoint_pos p.1))
    (sq_pos_of_pos (div_pos (Real.cosh_pos _) (SinhShellMellinPhase.scale_pos _)))

lemma smooth : ContDiff ℝ ∞ normalized := by
  have hr : ContDiff ℝ ∞ (fun z : Space 4=>ratio (expPoint z)) := by
    simp_rw [ratio_expPoint]
    exact (((contDiff_coordinate 0).add (contDiff_coordinate 1)).add (contDiff_coordinate 2)).sub
      (contDiff_coordinate 3) |>.neg.exp
  exact (hr.comp contDiff_fst).mul
    (((Real.contDiff_cosh.comp ((contDiff_fst.comp contDiff_snd).mul (contDiff_snd.comp contDiff_snd))).div
      (SinhShellMellinPhase.smooth_scale.comp contDiff_snd)
      (fun p=>(SinhShellMellinPhase.scale_pos p.2).ne')).pow 2)

lemma original (z : Space 4){r w : ℝ}(hr : 0<r)(hw : 1/2≤w) :
    normalized (z,(r,w))=r^2*ratio (expPoint z)*SinhResidualPhase.shape (r*w) := by
  have hw0 : 0<w := by linarith only [hw]
  rw [normalized,SinhResidualPhase.shape_eq_coth_sq (mul_pos hr hw0).ne',
    SinhShellMellinPhase.scale_eq (by linarith only [hw] : 1/4≤w),SinhCompactification.scaled_eq hr.ne']
  field_simp

/-- One fixed positive interval contains every actual scalar residual argument on a compact
logarithmic H support, uniformly down to arbitrarily small positive shell radii. -/
theorem exists_bounds {K : Set (Space 4)}(hK : IsCompact K) : ∃C : ℝ,1≤C ∧
    ∀z∈K,∀r : ℝ,0<r → r≤1/2 → ∀w∈Icc (1/2:ℝ) 2,
      r^2*ratio (expPoint z)*SinhResidualPhase.shape (r*w)∈Icc (1/C) C := by
  have hp := smooth.prodMk (smooth.inv (fun p=>(positive p).ne'))
  obtain ⟨C,hC,hb⟩ := CompactJetBounds.exists_jet_bound hp
    (hK.prod (isCompact_Icc.prod isCompact_Icc) :
      IsCompact (K×ˢ(Icc (0:ℝ) (1/2)×ˢ Icc (1/2:ℝ) 2))) 0
  refine ⟨C,hC,?_⟩
  intro z hz r hr hr1 w hw
  have h := hb 0 le_rfl (z,(r,w)) ⟨hz,⟨⟨hr.le,hr1⟩,hw⟩⟩
  simp only [norm_iteratedFDeriv_zero,Pi.inv_apply,Prod.norm_def,Real.norm_eq_abs,
    abs_of_pos (positive (z,(r,w))),abs_of_pos (inv_pos.mpr (positive (z,(r,w))))] at h
  rw [←original z hr hw.1]
  refine ⟨?_,(le_max_left _ _).trans h⟩
  have hi := (le_max_right _ _).trans h
  have hh : 1≤C*normalized (z,(r,w)) :=
    (div_le_iff₀ (positive (z,(r,w)))).mp (by simpa only [one_div] using hi)
  exact (div_le_iff₀ (by linarith only [hC] : 0<C)).mpr (by nlinarith only [hh])

/-- A single genuine compact scalar cutoff is exactly inactive on the original MINUS shell. -/
theorem exists_cutoff {K : Set (Space 4)}(hK : IsCompact K) : ∃C : ℝ,1≤C ∧
    ∀z∈K,∀r : ℝ,0<r → r≤1/2 → ∀w∈Icc (1/2:ℝ) 2,
      PositiveIntervalCutoff.cutoff (1/C) C (r^2*ratio (expPoint z)*SinhResidualPhase.shape (r*w))=1 := by
  obtain ⟨C,hC,hb⟩ := exists_bounds hK
  exact ⟨C,hC,fun z hz r hr hr1 w hw=>PositiveIntervalCutoff.eq_one
    (by positivity) (by linarith only [hC]) (hb z hz r hr hr1 w hw)⟩

end DirichletWeylBound.SinhShellScalarCutoff
