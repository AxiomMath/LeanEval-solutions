module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KLWholelineBilinear
public import LeanEval.DirichletWeyl.WeylBoundDraft.MixedSeedDiagonal
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalKLSynthesisSeed

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalKLMixedDiagonal
open Complex MeasureTheory Set
open scoped ComplexConjugate SchwartzMap

lemma scaled_kernel {c:ℝ} (hc:0<c) (f g:ℝ→ℂ) {y:ℝ} (hy:0<y) :
    MixedSeedDiagonal.kernel (PoincareKLSeed.seed c f) (PoincareKLSeed.seed c g) y=
      (c:ℂ)*(f (c*y)*conj (g (c*y))/((c*y:ℝ):ℂ)) := by
  have hs : (Real.sqrt y:ℂ)^2=(y:ℂ) := by exact_mod_cast Real.sq_sqrt hy.le
  simp only [MixedSeedDiagonal.kernel,PoincareKLSeed.seed,map_mul,conj_ofReal,ofReal_mul]
  have hc0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hy0 := Complex.ofReal_ne_zero.mpr hy.ne'
  field_simp
  linear_combination f (c*y)*conj (g (c*y))*hs

/-- The original square-root and 2pi spatial scaling preserve the literal mixed dx/x pairing. -/
lemma scaled_integral {c:ℝ} (hc:0<c) (f g:ℝ→ℂ) :
    (∫y:ℝ in Ioi 0,MixedSeedDiagonal.kernel (PoincareKLSeed.seed c f) (PoincareKLSeed.seed c g) y)=
      ∫x:ℝ in Ioi 0,f x*conj (g x)/(x:ℂ) := by
  calc
    _ = ∫y:ℝ in Ioi 0,(c:ℂ)*(f (c*y)*conj (g (c*y))/((c*y:ℝ):ℂ)) :=
      setIntegral_congr_fun measurableSet_Ioi (fun y hy => scaled_kernel hc f g hy)
    _ = _ := by
      rw [integral_const_mul,integral_comp_mul_left_Ioi (fun x:ℝ => f x*conj (g x)/(x:ℂ)) 0 hc,
        mul_zero,Complex.real_smul]
      push_cast
      rw [←mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne'),one_mul]

/-- Exact actual original mixed diagonal, retaining the conjugation of the second packet. -/
lemma identity (h g:ℝ→ℂ) (hh:Continuous h) (hg:Continuous g) (W V:𝓢(ℝ,ℂ))
    (hW:∀t,W t=h t*(KLSpectralPacketLimit.weight t:ℂ))
    (hV:∀t,V t=g t*(KLSpectralPacketLimit.weight t:ℂ)) :
    (∫y:ℝ in Ioi 0,MixedSeedDiagonal.kernel (OriginalKLSynthesisSeed.seed h) (OriginalKLSynthesisSeed.seed g) y)=
      (2/Real.pi^2:ℂ)*(∫t:ℝ in Ioi 0,h t*conj (g t)*(t:ℂ)*(Real.sinh (Real.pi*t):ℂ)) := by
  rw [OriginalKLSynthesisSeed.seed,OriginalKLSynthesisSeed.seed,scaled_integral (by positivity)]
  exact KLWholelineBilinear.integral_pairing h g hh hg W V hW hV

end DirichletWeylBound.OriginalKLMixedDiagonal
