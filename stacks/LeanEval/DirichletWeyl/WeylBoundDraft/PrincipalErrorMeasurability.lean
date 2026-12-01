module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalWeightRegularity
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPrincipalErrorData

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.PrincipalErrorMeasurability
open ProductMellin AnisotropicHMellin AnisotropicPrincipalCoordinate
open AnisotropicPrincipalErrorWeight AnisotropicPrincipalErrorIntegral

lemma measurableSet_good (R : ℝ) : MeasurableSet {u : Fin 3→ℝ | good u R} := by
  simp only [good,ofPred_forall]
  exact MeasurableSet.iInter (fun i=>(isClosed_le (continuous_apply i).abs continuous_const).measurableSet)

lemma vertical_integral (L : Fin 4→ℝ) (F : Amplitude) (σ : Fin 4→ℝ)
    (j : Fin 4) (a : ℝ)
    (hF : Continuous (fun p : Space×ℝ=>F (verticalLine (Function.update σ j a) p.1) p.2))
    (S : Set ℝ) :
    StronglyMeasurable (fun p : ℝ×(Fin 3→ℝ)=>∫r in S,
      AnisotropicCoordinateEnvelope.verticalWeight L F σ j p.2 a p.1 r) := by
  have hc := PrincipalWeightRegularity.continuous_weight L F (Function.update σ j a) hF
  have hm : Continuous (fun p : (ℝ×(Fin 3→ℝ))×ℝ=>(CoordinateIntegral.insert j p.2 p.1.2,p.1.1)) :=
    ((CoordinatePrincipalRadial.continuous_insert j).comp
      (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).prodMk (continuous_fst.comp continuous_fst)
  exact (hc.comp hm).stronglyMeasurable.integral_prod_right'

lemma edge (L : Fin 4→ℝ) (F : Amplitude) (c R : ℝ)
    (Hm Hp : Fin 4→ℝ→(Fin 3→ℝ)→ℝ)
    (hF : ∀ρ,Continuous (fun p : Space×ℝ=>F (verticalLine ρ p.1) p.2))
    (hHm : ∀j,StronglyMeasurable (fun p : ℝ×(Fin 3→ℝ)=>Hm j p.1 p.2))
    (hHp : ∀j,StronglyMeasurable (fun p : ℝ×(Fin 3→ℝ)=>Hp j p.1 p.2)) (j : Fin 4) :
    StronglyMeasurable (fun p : ℝ×(Fin 3→ℝ)=>edgeWeight L F c R Hm Hp p.1 j p.2) := by
  have hv (a : ℝ) (S : Set ℝ) := vertical_integral L F (AnisotropicPrincipalProduct.line (1-c) (1+c) j.val)
    j a (hF _) S
  have hfull (a : ℝ) : StronglyMeasurable (fun p : ℝ×(Fin 3→ℝ)=>∫r : ℝ,
      AnisotropicCoordinateEnvelope.verticalWeight L F (AnisotropicPrincipalProduct.line (1-c) (1+c) j.val) j p.2 a p.1 r) := by
    simpa using hv a univ
  have hy : Measurable (fun p : ℝ×(Fin 3→ℝ)=>(|p.1|-R)^4) := by fun_prop
  have hhor : StronglyMeasurable (fun p : ℝ×(Fin 3→ℝ)=>(Hm j p.1 p.2+Hp j p.1 p.2)*(2*c)/(|p.1|-R)^4) :=
    (((hHm j).add (hHp j)).measurable.mul_const _ |>.div hy).stronglyMeasurable
  exact (hhor.add (((hv (1+c) (Icc (-R) R)ᶜ).add (hv (1-c) (Icc (-R) R)ᶜ)).measurable.div_const _ |>.stronglyMeasurable)).piecewise
    ((measurableSet_good R).preimage measurable_snd) ((hfull (1+c)).add (hfull (1-c)) |>.measurable.div_const _ |>.stronglyMeasurable)

lemma mass (L : Fin 4→ℝ) (F : Amplitude) (c R : ℝ)
    (Hm Hp : Fin 4→ℝ→(Fin 3→ℝ)→ℝ)
    (hF : ∀ρ,Continuous (fun p : Space×ℝ=>F (verticalLine ρ p.1) p.2))
    (hHm : ∀j,StronglyMeasurable (fun p : ℝ×(Fin 3→ℝ)=>Hm j p.1 p.2))
    (hHp : ∀j,StronglyMeasurable (fun p : ℝ×(Fin 3→ℝ)=>Hp j p.1 p.2)) :
    StronglyMeasurable (AnisotropicPrincipalErrorIntegral.mass L F c R Hm Hp) := by
  have he := Finset.stronglyMeasurable_sum Finset.univ (fun j _=>(edge L F c R Hm Hp hF hHm hHp j).integral_prod_right' (ν:=volume))
  have hs := ((PrincipalWeightRegularity.continuous_weight L F (fun _=>1+c) (hF _)).add
    (PrincipalWeightRegularity.continuous_weight L F (fun _=>1-c) (hF _))).stronglyMeasurable.integral_prod_left' (μ:=volume)
  exact he.piecewise (isOpen_lt continuous_const continuous_abs).measurableSet (hs.measurable.div_const _).stronglyMeasurable

end DirichletWeylBound.PrincipalErrorMeasurability
