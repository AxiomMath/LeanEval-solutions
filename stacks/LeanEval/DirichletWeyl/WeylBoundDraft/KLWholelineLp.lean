module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KLHilbertMeasures
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.KLWholelineLp
open Complex Set MeasureTheory PositiveWeightedL2Core KLHilbertMeasures
open scoped SchwartzMap

/-- Schwartz decay of the actual weighted packet supplies genuine spectral L1 integrability. -/
theorem integrable (h : ℝ → ℂ) (W : 𝓢(ℝ,ℂ))
    (hW : ∀t, W t=h t*((t*Real.sinh (Real.pi*t):ℝ):ℂ)) :
    Integrable (fun t : Positive => h t) spectral := by
  rw [spectral,integrable_weighted continuous_spectralWeight (fun t => (spectralWeight_pos t).le) h]
  have he : (fun t : ℝ => spectralWeight t • h t) = fun t => (2/Real.pi^2:ℂ)*W t := by
    funext t
    rw [hW]
    simp only [spectralWeight,Complex.real_smul,
      Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat]
    ring
  rw [he]
  exact (W.integrable.const_mul _).integrableOn

lemma bounded_positive (h : ℝ → ℂ) (hh : Continuous h) (W : 𝓢(ℝ,ℂ))
    (hW : ∀t, W t=h t*((t*Real.sinh (Real.pi*t):ℝ):ℂ)) :
    ∃ C : ℝ, 0≤C ∧ ∀t : ℝ,0<t → ‖h t‖≤C := by
  obtain ⟨A,hA⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).exists_bound_of_continuousOn hh.continuousOn
  obtain ⟨B,hB,hBb⟩ := W.decay 0 0
  simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero] at hBb
  have hd : 0<Real.sinh Real.pi := Real.sinh_pos_iff.mpr Real.pi_pos
  refine ⟨max A 0+B/Real.sinh Real.pi,add_nonneg (le_max_right _ _) (div_nonneg hB.le hd.le),fun t ht => ?_⟩
  by_cases ht1 : t≤1
  · exact (hA t ⟨ht.le,ht1⟩).trans ((le_max_left A 0).trans (le_add_of_nonneg_right (div_nonneg hB.le hd.le)))
  have ht1' : 1≤t := le_of_not_ge ht1
  have hw : Real.sinh Real.pi ≤ (t*Real.sinh (Real.pi*t)) := by
    have H : Real.sinh Real.pi ≤ Real.sinh (Real.pi*t) :=
      Real.sinh_le_sinh.mpr (by nlinarith [Real.pi_pos])
    nlinarith
  have hnorm : ‖W t‖=‖h t‖*(t*Real.sinh (Real.pi*t)) := by
    rw [hW,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hd.le.trans hw)]
  have hb : ‖h t‖≤B/Real.sinh Real.pi := by
    rw [le_div_iff₀ hd]
    calc
      _ ≤ ‖h t‖*(t*Real.sinh (Real.pi*t)) := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
      _ = ‖W t‖ := hnorm.symm
      _ ≤ B := hBb t
  exact hb.trans (le_add_of_nonneg_left (le_max_right _ _))

/-- Spectral L2 membership follows from continuity and the actual weighted Schwartz identity. -/
theorem memLp (h : ℝ → ℂ) (hh : Continuous h) (W : 𝓢(ℝ,ℂ))
    (hW : ∀t, W t=h t*((t*Real.sinh (Real.pi*t):ℝ):ℂ)) :
    MemLp (fun t : Positive => h t) 2 spectral := by
  have hm : AEStronglyMeasurable (fun t : Positive => h t) spectral :=
    (hh.comp continuous_subtype_val).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  obtain ⟨C,hC,hB⟩ := bounded_positive h hh W hW
  apply ((integrable h W hW).norm.const_mul C).mono' (hm.norm.pow 2)
  apply Filter.Eventually.of_forall
  intro t
  change ‖‖h t‖^2‖ ≤ C*‖h t‖
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  nlinarith [hB t t.property,norm_nonneg (h t)]

@[expose] def vector (h : ℝ → ℂ) (hh : Continuous h) (W : 𝓢(ℝ,ℂ))
    (hW : ∀t, W t=h t*((t*Real.sinh (Real.pi*t):ℝ):ℂ)) : Hspec :=
  (memLp h hh W hW).toLp (fun t : Positive => h t)

lemma vector_ae (h : ℝ → ℂ) (hh : Continuous h) (W : 𝓢(ℝ,ℂ))
    (hW : ∀t, W t=h t*((t*Real.sinh (Real.pi*t):ℝ):ℂ)) :
    (vector h hh W hW : Positive → ℂ) =ᵐ[spectral] (fun t => h t) :=
  (memLp h hh W hW).coeFn_toLp

end DirichletWeylBound.KLWholelineLp
