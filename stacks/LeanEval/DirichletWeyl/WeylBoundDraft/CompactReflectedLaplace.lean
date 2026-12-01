module
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactRealLaplace
public import LeanEval.DirichletWeyl.WeylBoundDraft.ReflectedFourierPair

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CompactReflectedLaplace
open Complex MeasureTheory CompactRealLaplace ReflectedFourierPair
open scoped FourierTransform ComplexConjugate

/-- The true entire reflected compact pair, with the same sign in both Laplace exponents. -/
def pair (g h : ℝ → ℂ) (s : ℂ) : ℂ :=
  transform h (s-1/2)*transform (fun x=>conj (g x)) (s-1/2)

lemma transform_fourier (g : ℝ → ℂ) (α ξ : ℝ) :
    transform g ((α:ℂ)+I*((2*Real.pi*ξ:ℝ):ℂ))=𝓕 (tilt g α) ξ := by
  rw [transform,Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [tilt,smul_eq_mul,RCLike.inner_apply,conj_trivial]
  rw [Complex.ofReal_exp]
  rw [←mul_assoc,←Complex.exp_add,mul_comm (g x)]
  congr 1
  congr 1
  push_cast
  ring

lemma transform_conjugate (g : ℝ → ℂ) (s : ℂ) :
    transform (fun x=>conj (g x)) s=conj (transform g (conj s)) := by
  rw [transform,transform,←integral_conj]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [map_mul,←Complex.exp_conj,map_neg,map_mul,starRingEnd_self_apply,
    Complex.conj_ofReal]

lemma pair_line (g h : ℝ → ℂ) (σ ξ : ℝ) :
    pair g h ((σ:ℂ)+I*((2*Real.pi*ξ:ℝ):ℂ))=spectralPair g h (σ-1/2) ξ := by
  unfold pair spectralPair
  have he : ((σ:ℂ)+I*((2*Real.pi*ξ:ℝ):ℂ))-1/2=
      ((σ-1/2:ℝ):ℂ)+I*((2*Real.pi*ξ:ℝ):ℂ) := by push_cast; ring
  rw [he,transform_fourier,transform_conjugate]
  have hc : conj (((σ-1/2:ℝ):ℂ)+I*((2*Real.pi*ξ:ℝ):ℂ))=
      ((σ-1/2:ℝ):ℂ)+I*((2*Real.pi*(-ξ):ℝ):ℂ) := by
    simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
    push_cast
    ring
  rw [hc,transform_fourier]

lemma differentiable_pair {g h : ℝ → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (hh : Continuous h) (hhc : HasCompactSupport h) : Differentiable ℂ (pair g h) := by
  have hconj : Continuous (fun x=>conj (g x)) := Complex.continuous_conj.comp hg
  have hcc : HasCompactSupport (fun x=>conj (g x)) := hgc.comp_left (map_zero _)
  exact ((differentiable_transform hh hhc).comp (differentiable_id.sub_const (1/2:ℂ))).mul
    ((differentiable_transform hconj hcc).comp (differentiable_id.sub_const (1/2:ℂ)))

end DirichletWeylBound.CompactReflectedLaplace
