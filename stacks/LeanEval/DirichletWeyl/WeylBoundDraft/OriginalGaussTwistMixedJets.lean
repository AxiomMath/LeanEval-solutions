module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteSumUniformDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalGaussTwist
public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierBesselCuspDecay

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalGaussTwistMixedJets
open Complex UpperHalfPlane MeasureTheory Set
open EffectiveNebentypus AutomorphicLaplacian FrickeSmoothRepresentative
open OriginalCuspBesselSeries FourierBesselSmoothSynthesis FourierBesselAllJets
open KloostermanCosets EisensteinSpatialKernel
open scoped ContDiff
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
  (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)

def shift : ℝ := (FrickeSmoothRepresentative.infinity_shift χ u lam he hc).choose

def coefficientWeight (a : ZMod q) : ℂ :=
  (GaussTwist.tau χ⁻¹)⁻¹*χ⁻¹ a*nebentypus χ (gamma q)

def displacement (a : ZMod q) : ℝ×ℝ :=
  ((a.val:ℝ)/(q:ℝ)+shift χ u lam he hc,0)

/-- Literal finite translated original cusp-series jets, retaining the original Gauss normalization. -/
def jet (h k : ℕ) (p : ℝ×ℝ) : ℂ := ∑ a : ZMod q, coefficientWeight χ a*
  seriesJet (Complex.sqrt (1/4-(lam:ℂ))) (coefficient χ u lam he (index q) (singular χ)) h k
    (p+displacement χ u lam he hc a)

lemma jet_zero {p : ℝ×ℝ} (hp : 0<p.2) :
    jet χ u lam he hc 0 0 p=OriginalGaussTwist.function χ u lam he (ofComplex (⟨p.1,p.2⟩:ℂ)) := by
  rw [OriginalGaussTwist.eq_value]
  unfold FiniteTranslationDecay.value jet
  apply Finset.sum_congr rfl
  intro a _
  rw [FiniteTranslationDecay.translate_point _ _ _ hp,
    (FrickeSmoothRepresentative.infinity_shift χ u lam he hc).choose_spec p.2 hp]
  have hpoint : p+displacement χ u lam he hc a=
      (p.1+(a.val:ℝ)/(q:ℝ)+shift χ u lam he hc,p.2) := by
    apply Prod.ext <;> simp [displacement,add_assoc]
  rw [hpoint]
  simp only [coefficientWeight,shift,OriginalCuspBesselSmooth.function,synthesis,mul_assoc]

lemma hasFDerivAt_jet (h k : ℕ) {p : ℝ×ℝ} (hp : 0<p.2) :
    HasFDerivAt (jet χ u lam he hc h k)
      (gradient (jet χ u lam he hc (h+1) k p) (jet χ u lam he hc h (k+1) p)) p := by
  have ha (a : ZMod q) := (hasFDerivAt_seriesJet (Complex.sqrt (1/4-(lam:ℂ)))
    (OriginalCuspBesselSmooth.coefficient_subexponential χ u lam he (index q) (singular χ)) h k
    (show 0<(p+displacement χ u lam he hc a).2 by simpa only [displacement,Prod.snd_add,add_zero] using hp)).comp p
      ((hasFDerivAt_id p).add_const (displacement χ u lam he hc a))
  have hh := HasFDerivAt.sum (u:=Finset.univ) (fun a _=>(ha a).const_mul (coefficientWeight χ a))
  have hD : (∑a : ZMod q,coefficientWeight χ a • gradient
      (seriesJet (Complex.sqrt (1/4-(lam:ℂ))) (coefficient χ u lam he (index q) (singular χ)) (h+1) k
        (p+displacement χ u lam he hc a))
      (seriesJet (Complex.sqrt (1/4-(lam:ℂ))) (coefficient χ u lam he (index q) (singular χ)) h (k+1)
        (p+displacement χ u lam he hc a)))=
      gradient (jet χ u lam he hc (h+1) k p) (jet χ u lam he hc h (k+1) p) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [sum_apply,smul_apply,smul_eq_mul,
      gradient_apply,jet,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro a _ <;> ring
  simp only [ContinuousLinearMap.comp_id] at hh
  rw [hD] at hh
  have hfun : (∑a : ZMod q,fun z=>coefficientWeight χ a*
      (seriesJet (Complex.sqrt (1/4-(lam:ℂ))) (coefficient χ u lam he (index q) (singular χ)) h k ∘
        fun x=>id x+displacement χ u lam he hc a) z)=jet χ u lam he hc h k := by
    funext z
    simp only [Finset.sum_apply,Function.comp_apply,id_eq]
    rfl
  rw [hfun] at hh
  exact hh

lemma contDiffOn_jet (h k : ℕ) :
    ContDiffOn ℝ ∞ (jet χ u lam he hc h k) {p : ℝ×ℝ | 0<p.2} := by
  unfold jet
  apply ContDiffOn.sum
  intro a _
  apply contDiffOn_const.mul
  apply (contDiffOn_seriesJet (Complex.sqrt (1/4-(lam:ℂ)))
    (OriginalCuspBesselSmooth.coefficient_subexponential χ u lam he (index q) (singular χ)) h k).comp
    (contDiff_id.add contDiff_const).contDiffOn
  intro p hp
  simpa [displacement] using hp

lemma norm_jet_exp_decay (h k : ℕ) : ∃C : ℝ,0<C ∧ ∀x y : ℝ,1≤y →
    ‖jet χ u lam he hc h k (x,y)‖≤C*Real.exp (-(Real.pi/4)*y) := by
  obtain ⟨C,hC,hb⟩ := FourierBesselCuspDecay.norm_seriesJet_exp_decay (Complex.sqrt (1/4-(lam:ℂ)))
    (OriginalCuspBesselSmooth.coefficient_subexponential χ u lam he (index q) (singular χ)) h k
  simp only [jet]
  apply FiniteSumUniformDecay.bound (coefficientWeight χ)
    (fun a x y=>seriesJet (Complex.sqrt (1/4-(lam:ℂ)))
      (coefficient χ u lam he (index q) (singular χ)) h k ((x,y)+displacement χ u lam he hc a)) hC
  intro a x y hy
  have hpoint : (x,y)+displacement χ u lam he hc a=
      (x+(a.val:ℝ)/(q:ℝ)+shift χ u lam he hc,y) := by
    apply Prod.ext <;> simp [displacement,add_assoc]
  rw [hpoint]
  exact hb (x+(a.val:ℝ)/(q:ℝ)+shift χ u lam he hc) y hy

end DirichletWeylBound.OriginalGaussTwistMixedJets
