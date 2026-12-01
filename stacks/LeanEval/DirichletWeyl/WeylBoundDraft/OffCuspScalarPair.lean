module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OffCuspMellinMultiplier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OffCuspScalarPair
open Complex MeasureTheory Set
open scoped ComplexConjugate

/-- Literal compact double integral before Fourier or Mellin transformation. -/
def integrand (g h : ℝ → ℂ) (c : ℝ) (p : ℝ × ℝ) : ℂ :=
  (Real.exp (-Real.log (1+p.2^2)/2):ℂ) *
    (h p.1*conj (g (OffCuspScalarKernel.reflected c p.1 p.2)))

lemma compact_integrand (g h : ℝ → ℂ) {a b e f : ℝ}
    (hg : Function.support g ⊆ Icc a b) (hh : Function.support h ⊆ Icc e f) (c : ℝ) :
    HasCompactSupport (integrand g h c) := by
  let A := -e-2*Real.log |c|-a
  let R := Real.exp A+1
  apply HasCompactSupport.intro (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc e f ×ˢ Icc (-R) R))
  intro p hp
  by_cases hr : p.1 ∈ Icc e f
  · have hu : p.2 ∉ Icc (-R) R := fun hu=>hp ⟨hr,hu⟩
    have hu' : R < |p.2| := by
      simp only [mem_Icc,not_and_or,not_le] at hu
      rcases hu with hu | hu
      · exact lt_abs.mpr (Or.inr (by linarith))
      · exact lt_abs.mpr (Or.inl hu)
    have he : Real.exp A < 1+p.2^2 := by
      have hpos := Real.exp_pos A
      have hsquare := sq_abs p.2
      dsimp [R] at hu'
      nlinarith [sq_nonneg (|p.2|-1)]
    have hl : A < Real.log (1+p.2^2) := by
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos A) he
    have hga : OffCuspScalarKernel.reflected c p.1 p.2 < a := by
      dsimp [OffCuspScalarKernel.reflected,A] at *
      linarith [hr.1]
    have hz : g (OffCuspScalarKernel.reflected c p.1 p.2)=0 := by
      by_contra hn
      exact (not_le_of_gt hga) (hg hn).1
    simp [integrand,hz]
  · have hz : h p.1=0 := by by_contra hn; exact hr (hh hn)
    simp [integrand,hz]

lemma continuous_integrand (g h : ℝ → ℂ) (hg : Continuous g) (hh : Continuous h) (c : ℝ) :
    Continuous (integrand g h c) := by
  have hl : Continuous (fun p : ℝ × ℝ=>Real.log (1+p.2^2)) :=
    (continuous_const.add (continuous_snd.pow 2)).log (fun p=> (by positivity : 0<1+p.2^2).ne')
  have hr : Continuous (fun p : ℝ × ℝ=>OffCuspScalarKernel.reflected c p.1 p.2) :=
    (continuous_fst.neg.sub continuous_const).sub hl
  exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (hl.neg.div_const 2))).mul
    ((hh.comp continuous_fst).mul (Complex.continuous_conj.comp (hg.comp hr)))

lemma integrable_integrand (g h : ℝ → ℂ) (hg : Continuous g) (hh : Continuous h) {a b e f : ℝ}
    (hgs : Function.support g ⊆ Icc a b) (hhs : Function.support h ⊆ Icc e f) (c : ℝ) :
    Integrable (integrand g h c) :=
  (continuous_integrand g h hg hh c).integrable_of_hasCompactSupport (compact_integrand g h hgs hhs c)

/-- Justified physical-space swap for the actual reflected scalar kernel and compact tests. -/
theorem integral_kernel (g h : ℝ → ℂ) (hg : Continuous g) (hh : Continuous h) {a b e f : ℝ}
    (hgs : Function.support g ⊆ Icc a b) (hhs : Function.support h ⊆ Icc e f) (c : ℝ) :
    (∫ r, h r*OffCuspScalarKernel.kernel g c r)=((|c|⁻¹:ℝ):ℂ)*
      ∫ u : ℝ, (Real.exp (-Real.log (1+u^2)/2):ℂ)*
        ∫ r : ℝ, h r*conj (g (-r-OffCuspMellinMultiplier.offset c u)) := by
  calc
    _ = ((|c|⁻¹:ℝ):ℂ)*∫ r : ℝ, ∫ u : ℝ, integrand g h c (r,u) := by
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with r
      simp only [OffCuspScalarKernel.kernel,integrand]
      simp_rw [mul_left_comm _ (h r)]
      rw [integral_const_mul]
      ring
    _ = ((|c|⁻¹:ℝ):ℂ)*∫ u : ℝ, ∫ r : ℝ, integrand g h c (r,u) := by
      congr 1
      exact integral_integral_swap (integrable_integrand g h hg hh hgs hhs c)
    _ = _ := by simp only [integrand,OffCuspMellinMultiplier.reflected_eq,integral_const_mul]

end DirichletWeylBound.OffCuspScalarPair
