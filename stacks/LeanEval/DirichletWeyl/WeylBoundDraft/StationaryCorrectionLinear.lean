module

public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryCorrectionOperator

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.StationaryCorrectionLinear
open StationaryDirectionalJets StationaryCorrectionOperator TriplePhaseStationaryAmplitude TriplePhaseGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma directional_sum {ι : Type*} (S : Finset ι) (F : ι → E → ℂ)
    (hF : ∀i∈S, ContDiff ℝ ∞ (F i)) (v : E) :
    directional v (fun x => ∑i∈S,F i x)=fun x => ∑i∈S,directional v (F i) x := by
  funext x
  unfold directional
  rw [fderiv_fun_sum (fun i hi => (hF i hi).differentiable (by simp) x)]
  simp

lemma operator_sum {ι : Type*} (S : Finset ι) (F : ι → E → ℂ)
    (hF : ∀i∈S, ContDiff ℝ ∞ (F i)) (s : ℝ) (v : Fin 3 → E) :
    operator s v (fun x => ∑i∈S,F i x)=fun x => ∑i∈S,operator s v (F i) x := by
  funext x
  simp only [operator,directional_sum S F hF,
    directional_sum S _ (fun i hi => contDiff_directional (hF i hi) _)]
  simp only [mul_sub,mul_add,mul_neg,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,Finset.mul_sum]

lemma iterate_sum {ι : Type*} (S : Finset ι) (F : ι → E → ℂ)
    (hF : ∀i∈S, ContDiff ℝ ∞ (F i)) (s : ℝ) (v : Fin 3 → E) (J : ℕ) :
    iterate s v J (fun x => ∑i∈S,F i x)=fun x => ∑i∈S,iterate s v J (F i) x := by
  induction J with
  | zero => rfl
  | succ J ih =>
    simp only [iterate_succ]
    rw [ih,operator_sum S _ (fun i hi => contDiff_iterate (hF i hi) s v J)]

lemma joint_sum {ι : Type*} (S : Finset ι) (F : ι → Vector → ℂ) :
    joint (fun x => ∑i∈S,F i x)=fun p => ∑i∈S,joint (F i) p := by
  funext p
  simp only [joint,transformed,Finset.mul_sum]

/-- Genuine linearity of the actual stationary coefficient on any finite smooth amplitude family. -/
lemma raw_sum {ι : Type*} (S : Finset ι) (F : ι → Vector → ℂ)
    (hF : ∀i∈S, ContDiff ℝ ∞ (F i)) (s : ℝ) (J : ℕ) :
    raw s J (fun x => ∑i∈S,F i x)=fun a => ∑i∈S,raw s J (F i) a := by
  funext a
  unfold raw
  rw [joint_sum,iterate_sum S _ (fun i hi => contDiff_joint (hF i hi))]

end DirichletWeylBound.StationaryCorrectionLinear
