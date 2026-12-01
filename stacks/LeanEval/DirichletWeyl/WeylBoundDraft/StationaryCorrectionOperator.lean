module

public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryDirectionalJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.TripleStationaryAllOrders

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set LineDeriv
open scoped ContDiff
namespace DirichletWeylBound.StationaryCorrectionOperator
open TriplePhaseStationaryAmplitude TriplePhaseGeometry

abbrev directions (i : Fin 3) : Config := (0,TripleStationaryOperator.direction i)

lemma norm_directions (i : Fin 3) : ‖directions i‖≤1 := by
  simp [directions,Prod.norm_def,TripleStationaryOperator.direction]

lemma directional_slice {F : Config → ℂ} (hF : ContDiff ℝ ∞ F) (a : Param) (i : Fin 3) (u : Vector) :
    StationaryDirectionalJets.directional (TripleStationaryOperator.direction i) (fun u => F (a,u)) u=
      StationaryDirectionalJets.directional (directions i) F (a,u) := by
  have hd := ((hF.differentiable (by simp) (a,u)).hasFDerivAt).comp u
    ((hasFDerivAt_const a u).prodMk (hasFDerivAt_id u))
  have he := congrArg (fun L : Vector →L[ℝ] ℂ => L (TripleStationaryOperator.direction i)) hd.fderiv
  simpa only [StationaryDirectionalJets.directional,Function.comp_def,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply,zero_apply,ContinuousLinearMap.id_apply] using he

lemma operator_slice {F : Config → ℂ} (hF : ContDiff ℝ ∞ F) (a : Param) (s : ℝ) :
    StationaryDirectionalJets.operator s TripleStationaryOperator.direction (fun u => F (a,u))=
      fun u => StationaryDirectionalJets.operator s directions F (a,u) := by
  have he (i : Fin 3) : StationaryDirectionalJets.directional (TripleStationaryOperator.direction i)
      (fun u => F (a,u))=fun u => StationaryDirectionalJets.directional (directions i) F (a,u) :=
    funext (directional_slice hF a i)
  funext u
  simp only [StationaryDirectionalJets.operator,he,
    directional_slice (StationaryDirectionalJets.contDiff_directional hF _)]

lemma iterate_slice {F : Config → ℂ} (hF : ContDiff ℝ ∞ F) (a : Param) (s : ℝ) (J : ℕ) :
    StationaryDirectionalJets.iterate s TripleStationaryOperator.direction J (fun u => F (a,u))=
      fun u => StationaryDirectionalJets.iterate s directions J F (a,u) := by
  induction J with
  | zero => rfl
  | succ J ih =>
    simp only [StationaryDirectionalJets.iterate_succ]
    rw [ih,operator_slice (StationaryDirectionalJets.contDiff_iterate hF s directions J)]

lemma operator_schwartz (s : ℝ) (H : SchwartzMap Vector ℂ) :
    StationaryDirectionalJets.operator s TripleStationaryOperator.direction H=
      (TripleStationaryOperator.operator s H : Vector → ℂ) := by
  funext u
  rfl

lemma iterate_schwartz (s : ℝ) (J : ℕ) (H : SchwartzMap Vector ℂ) :
    StationaryDirectionalJets.iterate s TripleStationaryOperator.direction J H=
      (TripleStationaryOperator.iterate s J H : Vector → ℂ) := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [StationaryDirectionalJets.iterate_succ,ih,operator_schwartz]
    congr 1
    exact (Function.iterate_succ_apply' _ _ _).symm

/-- The actual full Jacobian amplitude, retaining genuine joint chart geometry. -/
def joint (f : Vector → ℂ) (p : Config) : ℂ := transformed p.1 f p.2

lemma contDiff_joint {f : Vector → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (joint f) :=
  contDiff_multiplier.mul (hf.comp contDiff_smoothInverse)

/-- Exactly the signed quadratic differential coefficient evaluated at the true chart origin. -/
def raw (s : ℝ) (J : ℕ) (f : Vector → ℂ) (a : Param) : ℂ :=
  StationaryDirectionalJets.iterate s directions J (joint f) (a,0)

lemma raw_eq_iterate (s : ℝ) (J : ℕ) (a : Param) (ha : a∈parameterBox)
    (f : Vector → ℂ) (hf : ContDiff ℝ ∞ f) (hs : Function.support f ⊆ sourceBox) :
    raw s J f a=TripleStationaryOperator.iterate s J
      (TriplePhaseStationaryIntegral.transformedSchwartz a ha f hf hs) 0 := by
  have h := iterate_slice (contDiff_joint hf) a s J
  have h' := iterate_schwartz s J (TriplePhaseStationaryIntegral.transformedSchwartz a ha f hf hs)
  exact (congrFun h 0).symm.trans (congrFun h' 0)

lemma contDiff_raw {f : Vector → ℂ} (hf : ContDiff ℝ ∞ f) (s : ℝ) (J : ℕ) :
    ContDiff ℝ ∞ (raw s J f) :=
  (StationaryDirectionalJets.contDiff_iterate (contDiff_joint hf) s directions J).comp
    (contDiff_id.prodMk contDiff_const)

lemma raw_const_mul {f : Vector → ℂ} (hf : ContDiff ℝ ∞ f) (s : ℝ) (J : ℕ) (c : ℂ) :
    raw s J (fun u => c*f u)=fun a => c*raw s J f a := by
  have he : joint (fun u => c*f u)=fun p => c*joint f p := by
    funext p
    unfold joint transformed
    ring
  unfold raw
  rw [he,StationaryDirectionalJets.iterate_const_mul (contDiff_joint hf)]

lemma main_eq_sum (R : ℕ) (s X : ℝ) (a : Param) (ha : a∈parameterBox)
    (f : Vector → ℂ) (hf : ContDiff ℝ ∞ f) (hs : Function.support f ⊆ sourceBox) :
    TripleStationaryAllOrders.main R s X a ha f hf hs=
      TriplePhaseStationaryIntegral.cubicFactor s X a*
        (((((2*X)^(-3/2 : ℝ) : ℝ) : ℂ)*Complex.exp (-I*s*Real.pi/4))*
          ∑ J ∈ Finset.range R, TripleStationaryOperator.coefficient X J*raw s J f a) := by
  unfold TripleStationaryAllOrders.main TripleStationaryOperator.expansion
  simp only [sum_apply,smul_apply,smul_eq_mul]
  simp_rw [raw_eq_iterate s _ a ha f hf hs]

end DirichletWeylBound.StationaryCorrectionOperator
