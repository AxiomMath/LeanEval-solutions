module

public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryDirectionalJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierSupportIBP
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ParametricCarrierIBP
open Complex Real Set MeasureTheory
open scoped ContDiff
variable {P : Type*}[NormedAddCommGroup P][NormedSpace ℝ P]

/-- Repeated physical-variable integration by parts with the logarithmic parameters left free. -/
def jet : ℕ→(P×ℝ→ℂ)→(P×ℝ→ℂ)→P×ℝ→ℂ
  | 0,_,a=>a
  | n+1,w,a=>StationaryDirectionalJets.directional (0,1) (fun p=>w p*jet n w a p)

lemma smooth (n : ℕ){w a : P×ℝ→ℂ}(hw : ContDiff ℝ ∞ w)(ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (jet n w a) := by
  induction n with
  | zero=>exact ha
  | succ n ih=>exact StationaryDirectionalJets.contDiff_directional (ContDiff.mul hw ih) _

lemma directional_snd {F : P×ℝ→ℂ}(hF : ContDiff ℝ ∞ F)(p : P)(u : ℝ) :
    StationaryDirectionalJets.directional (0,1) F (p,u)=deriv (fun v=>F (p,v)) u := by
  have h := HasFDerivAt.comp_hasDerivAt u ((hF.differentiable (by simp)) (p,u)).hasFDerivAt
    ((hasDerivAt_const u p).prodMk (hasDerivAt_id u))
  exact h.deriv.symm

lemma slice (n : ℕ){w a : P×ℝ→ℂ}(hw : ContDiff ℝ ∞ w)(ha : ContDiff ℝ ∞ a)(p : P) :
    (fun u=>jet n w a (p,u))=CompactPartialIBP.jet n (fun u=>w (p,u)) (fun u=>a (p,u)) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    funext u
    change StationaryDirectionalJets.directional (0,1) (fun p=>w p*jet n w a p) (p,u)=_
    rw [directional_snd (ContDiff.mul hw (smooth n hw ha))]
    simp only [CompactPartialIBP.jet]
    congr 1
    funext v
    rw [congrFun ih v]

/-- Full joint logarithmic/physical derivative bounds for the repeated IBP amplitude.
Only n+k original amplitude and normalized reciprocal derivatives enter. -/
theorem norm_jet (n k : ℕ){w a : P×ℝ→ℂ}(hw : ContDiff ℝ ∞ w)(ha : ContDiff ℝ ∞ a)
    {D B : ℝ}(hD : 0≤D)(_hB : 0≤B)(p : P×ℝ)
    (hwB : ∀j≤n+k,‖iteratedFDeriv ℝ j w p‖≤D)
    (haB : ∀j≤n+k,‖iteratedFDeriv ℝ j a p‖≤B) :
    ‖iteratedFDeriv ℝ k (jet n w a) p‖≤CompactPartialIBP.jetConstant n k D*B := by
  induction n generalizing k with
  | zero=>simpa only [jet,CompactPartialIBP.jetConstant,one_mul] using haB k (by omega)
  | succ n ih=>
    have hdir := StationaryDirectionalJets.norm_directional_jet (ContDiff.mul hw (smooth n hw ha)) (0,1) k p
    have hv : ‖((0,1):P×ℝ)‖=1 := by simp
    rw [hv,mul_one] at hdir
    apply hdir.trans
    apply (norm_iteratedFDeriv_mul_le hw (smooth n hw ha) p (n:=k+1) (by simp)).trans
    rw [CompactPartialIBP.jetConstant,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i≤k+1 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hh := ih (k+1-i) (fun j hj=>hwB j (by omega)) (fun j hj=>haB j (by omega))
    calc
      _ ≤ ((k+1).choose i:ℝ)*D*(CompactPartialIBP.jetConstant n (k+1-i) D*B) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hwB i (by omega)) (by positivity)) hh (norm_nonneg _) (by positivity)
      _ = _ := by ring

lemma tsupport_subset (n : ℕ)(w a : P×ℝ→ℂ) : tsupport (jet n w a)⊆tsupport a := by
  induction n with
  | zero=>exact Subset.rfl
  | succ n ih=>
    exact (tsupport_fderiv_apply_subset ℝ (0,1)).trans (tsupport_mul_subset_right.trans ih)

/-- Exact complex IBP identity, before any parameter differentiation or norm inequality. -/
lemma identity (n : ℕ)(R Λ : ℝ){φ : ℝ→ℝ}{w a : ℝ→ℂ}{u₀ u₁ : ℝ}
    (hφ : ContDiff ℝ ∞ φ)(hw : ContDiff ℝ ∞ w)(ha : ContDiff ℝ ∞ a)
    (hs : Function.support a⊆Icc u₀ u₁)
    (hd : ∀u∈tsupport a,w u*((deriv φ u : ℝ):ℂ)=(Λ:ℂ)) :
    (-I*((R*Λ:ℝ):ℂ))^n*CompactPartialIBP.J 0 R φ w a=CompactPartialIBP.J n R φ w a := by
  induction n with
  | zero=>simp
  | succ n ih=>
    have h := CarrierSupportIBP.J_recurrence n R Λ hφ hw ha hs hd
    rw [pow_succ]
    calc
      _ = (-I*((R*Λ:ℝ):ℂ))*((-I*((R*Λ:ℝ):ℂ))^n*CompactPartialIBP.J 0 R φ w a) := by ring
      _ = _ := by rw [ih];linear_combination -h

end DirichletWeylBound.ParametricCarrierIBP
