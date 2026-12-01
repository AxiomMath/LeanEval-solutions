module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactLogMellin

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactLogTransformLinearity
open Complex Real Set MeasureTheory ProductMellin

lemma integrable {d : ℕ}{f : Space d→ℂ}(hf : Continuous f)(hfc : HasCompactSupport f)(s : Fin d→ℂ) :
    Integrable (fun z=>Complex.exp (-∑i,s i*(z i:ℂ))*f z) := by
  have he : Continuous (fun z : Space d=>Complex.exp (-∑i,s i*(z i:ℂ))) := by
    fun_prop
  exact (he.mul hf).integrable_of_hasCompactSupport hfc.mul_left

lemma transform_add {d : ℕ}{f g : Space d→ℂ}(hf : Continuous f)(hg : Continuous g)
    (hfc : HasCompactSupport f)(hgc : HasCompactSupport g)(s : Fin d→ℂ) :
    CompactLogMellin.transform (fun z=>f z+g z) s=
      CompactLogMellin.transform f s+CompactLogMellin.transform g s := by
  simp only [CompactLogMellin.transform,mul_add]
  exact integral_add (integrable hf hfc s) (integrable hg hgc s)

lemma transform_const_mul {d : ℕ}(A : ℂ)(f : Space d→ℂ)(s : Fin d→ℂ) :
    CompactLogMellin.transform (fun z=>A*f z) s=A*CompactLogMellin.transform f s := by
  simp only [CompactLogMellin.transform,←integral_const_mul,mul_left_comm]

end DirichletWeylBound.CompactLogTransformLinearity
