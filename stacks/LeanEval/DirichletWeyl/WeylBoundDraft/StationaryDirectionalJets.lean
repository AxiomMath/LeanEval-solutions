module
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Nat.Choose.Multinomial

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.StationaryDirectionalJets
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def directional (v : E) (F : E → ℂ) (x : E) : ℂ := fderiv ℝ F x v

def operator (s : ℝ) (v : Fin 3 → E) (F : E → ℂ) (x : E) : ℂ :=
  (s : ℂ)*(-directional (v 0) (directional (v 0) F) x+
    directional (v 1) (directional (v 1) F) x-directional (v 2) (directional (v 2) F) x)

def iterate (s : ℝ) (v : Fin 3 → E) (J : ℕ) (F : E → ℂ) : E → ℂ := (operator s v)^[J] F

lemma iterate_succ (s : ℝ) (v : Fin 3 → E) (J : ℕ) (F : E → ℂ) :
    iterate s v (J+1) F=operator s v (iterate s v J F) := Function.iterate_succ_apply' _ _ _

lemma contDiff_directional {F : E → ℂ} (hF : ContDiff ℝ ∞ F) (v : E) :
    ContDiff ℝ ∞ (directional v F) :=
  (hF.fderiv_right (by simp)).clm_apply contDiff_const

/-- A fixed directional derivative costs exactly one actual full derivative. -/
lemma norm_directional_jet {F : E → ℂ} (hF : ContDiff ℝ ∞ F) (v : E) (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ k (directional v F) x‖≤‖iteratedFDeriv ℝ (k+1) F x‖*‖v‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  change ‖iteratedFDeriv ℝ k (fun y => fderiv ℝ F y v) x m‖≤_
  have hd : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  rw [iteratedFDeriv_clm_apply_const_apply hd (by simp)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ k (fderiv ℝ F) x m‖*‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖iteratedFDeriv ℝ k (fderiv ℝ F) x‖*∏ i, ‖m i‖)*‖v‖ :=
      mul_le_mul_of_nonneg_right (ContinuousMultilinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = _ := by rw [norm_iteratedFDeriv_fderiv];ring

lemma contDiff_operator {F : E → ℂ} (hF : ContDiff ℝ ∞ F) (s : ℝ) (v : Fin 3 → E) :
    ContDiff ℝ ∞ (operator s v F) :=
  contDiff_const.mul (((contDiff_directional (contDiff_directional hF (v 0)) (v 0)).neg.add
    (contDiff_directional (contDiff_directional hF (v 1)) (v 1))).sub
    (contDiff_directional (contDiff_directional hF (v 2)) (v 2)))

lemma contDiff_iterate {F : E → ℂ} (hF : ContDiff ℝ ∞ F) (s : ℝ) (v : Fin 3 → E) (J : ℕ) :
    ContDiff ℝ ∞ (iterate s v J F) := by
  induction J with
  | zero => exact hF
  | succ J ih => rw [iterate_succ];exact contDiff_operator ih s v

lemma norm_operator_jet {F : E → ℂ} (hF : ContDiff ℝ ∞ F) {s : ℝ} (hs : |s|≤1)
    {v : Fin 3 → E} (hv : ∀ i, ‖v i‖≤1) (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ k (operator s v F) x‖≤3*‖iteratedFDeriv ℝ (k+2) F x‖ := by
  have hd i := contDiff_directional (contDiff_directional hF (v i)) (v i)
  have hb (i : Fin 3) : ‖iteratedFDeriv ℝ k (directional (v i) (directional (v i) F)) x‖≤
      ‖iteratedFDeriv ℝ (k+2) F x‖ := by
    calc
      _ ≤ ‖iteratedFDeriv ℝ (k+1) (directional (v i) F) x‖*‖v i‖ :=
        norm_directional_jet (contDiff_directional hF _) _ _ _
      _ ≤ (‖iteratedFDeriv ℝ (k+1+1) F x‖*‖v i‖)*‖v i‖ :=
        mul_le_mul_of_nonneg_right (norm_directional_jet hF _ _ _) (norm_nonneg _)
      _ ≤ (‖iteratedFDeriv ℝ (k+2) F x‖*1)*1 := by gcongr <;> exact hv i
      _ = _ := by ring
  unfold operator
  change ‖iteratedFDeriv ℝ k (fun x => (s : ℂ) • (-directional (v 0) (directional (v 0) F) x+
    directional (v 1) (directional (v 1) F) x-directional (v 2) (directional (v 2) F) x)) x‖≤_
  rw [iteratedFDeriv_const_smul_apply' (((hd 0).neg.add (hd 1)).sub (hd 2) |>.contDiffAt.of_le (by simp)),norm_smul,
    Complex.norm_real,Real.norm_eq_abs,
    fun_iteratedFDeriv_sub_apply (((hd 0).neg.add (hd 1)).contDiffAt.of_le (by simp)) ((hd 2).contDiffAt.of_le (by simp)),
    fun_iteratedFDeriv_add_apply ((hd 0).neg.contDiffAt.of_le (by simp)) ((hd 1).contDiffAt.of_le (by simp)),
    ← Pi.neg_def,iteratedFDeriv_neg_apply]
  calc
    _ ≤ 1*((‖iteratedFDeriv ℝ k (directional (v 0) (directional (v 0) F)) x‖+
      ‖iteratedFDeriv ℝ k (directional (v 1) (directional (v 1) F)) x‖)+
      ‖iteratedFDeriv ℝ k (directional (v 2) (directional (v 2) F)) x‖) := by
        apply mul_le_mul hs ?_ (norm_nonneg _) zero_le_one
        apply (norm_sub_le _ _).trans
        have ht := norm_add_le
          (-iteratedFDeriv ℝ k (directional (v 0) (directional (v 0) F)) x)
          (iteratedFDeriv ℝ k (directional (v 1) (directional (v 1) F)) x)
        rw [norm_neg] at ht
        linarith
    _ ≤ _ := by linarith [hb 0,hb 1,hb 2]

/-- Repeated signed quadratic differentiation has exact derivative cost two per correction. -/
theorem norm_iterate_jet {F : E → ℂ} (hF : ContDiff ℝ ∞ F) {s : ℝ} (hs : |s|≤1)
    {v : Fin 3 → E} (hv : ∀ i, ‖v i‖≤1) (J k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ k (iterate s v J F) x‖≤3^J*‖iteratedFDeriv ℝ (k+2*J) F x‖ := by
  induction J generalizing k with
  | zero => simp [iterate]
  | succ J ih =>
    rw [iterate_succ]
    apply (norm_operator_jet (contDiff_iterate hF s v J) hs hv k x).trans
    calc
      _ ≤ 3*(3^J*‖iteratedFDeriv ℝ (k+2+2*J) F x‖) := mul_le_mul_of_nonneg_left (ih (k+2)) (by norm_num)
      _ = _ := by rw [show k+2+2*J=k+2*(J+1) by omega,pow_succ];ring

lemma directional_const_mul {F : E → ℂ} (hF : ContDiff ℝ ∞ F) (a : ℂ) (v : E) :
    directional v (fun x => a*F x)=fun x => a*directional v F x := by
  funext x
  unfold directional
  rw [fderiv_const_mul (hF.differentiable (by simp) x)]
  rfl

lemma operator_const_mul {F : E → ℂ} (hF : ContDiff ℝ ∞ F) (a : ℂ) (s : ℝ) (v : Fin 3 → E) :
    operator s v (fun x => a*F x)=fun x => a*operator s v F x := by
  funext x
  simp only [operator,directional_const_mul hF,directional_const_mul (contDiff_directional hF _)]
  ring

lemma iterate_const_mul {F : E → ℂ} (hF : ContDiff ℝ ∞ F) (a : ℂ) (s : ℝ) (v : Fin 3 → E) (J : ℕ) :
    iterate s v J (fun x => a*F x)=fun x => a*iterate s v J F x := by
  induction J with
  | zero => rfl
  | succ J ih =>
    simp only [iterate_succ]
    rw [ih,operator_const_mul (contDiff_iterate hF s v J)]

end DirichletWeylBound.StationaryDirectionalJets
