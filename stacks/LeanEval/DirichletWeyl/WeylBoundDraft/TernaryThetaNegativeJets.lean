module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaNegativeDifferential
import all Mathlib.Basic.Real.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaNegativeJets
open TernaryThetaCoordinates TernaryThetaOddSchwartz Set Complex
open scoped ContDiff

def coefficient (i : Fin 3) (p : ℝ×ℝ) : ℂ :=
  ![((2*p.1*Real.exp (-p.2):ℝ):ℂ),(Real.exp (-p.2):ℂ),
    ((-p.1^2*Real.exp (-p.2)-Real.exp p.2:ℝ):ℂ)] i

def logNegative (p : ℝ×ℝ) (w : Fin 3→ℝ) : ℂ := (negative (logPoint p) w:ℂ)

lemma logNegative_eq_sum (p : ℝ×ℝ) (w : Fin 3→ℝ) :
    logNegative p w=∑i : Fin 3, (w i:ℂ)*coefficient i p := by
  simp only [logNegative,negative_formula,logPoint_re,logPoint_im]
  simp [coefficient,Fin.sum_univ_succ,Real.exp_neg]
  ring

lemma coefficient_contDiff (i : Fin 3) : ContDiff ℝ ⊤ (coefficient i) := by
  change ContDiff ℝ ⊤ (fun p => coefficient i p)
  fin_cases i <;> unfold coefficient <;> dsimp <;>
    exact (show ContDiff ℝ ⊤ (fun x : ℝ => (x:ℂ)) from Complex.ofRealCLM.contDiff).comp (by fun_prop)

lemma logNegative_contDiff (w : Fin 3→ℝ) : ContDiff ℝ ∞ (fun p => logNegative p w) := by
  simp_rw [logNegative_eq_sum]
  exact (ContDiff.sum (fun i _ => contDiff_const.mul (coefficient_contDiff i))).of_le (by simp)

lemma derivative_sum (n : ℕ) (p : ℝ×ℝ) (w : Fin 3→ℝ) :
    iteratedFDeriv ℝ n (fun z => logNegative z w) p=
      ∑i : Fin 3,(w i:ℂ) • iteratedFDeriv ℝ n (coefficient i) p := by
  simp_rw [logNegative_eq_sum]
  rw [iteratedFDeriv_fun_sum_apply (fun i _ =>
    (contDiff_const.mul (coefficient_contDiff i)).contDiffAt.of_le (by simp))]
  apply Finset.sum_congr rfl
  intro i _
  exact iteratedFDeriv_const_smul_apply' (a:=(w i:ℂ)) (f:=coefficient i)
    ((coefficient_contDiff i).contDiffAt.of_le (by simp))

lemma norm_derivative_le (n : ℕ) (p : ℝ×ℝ) (w : Fin 3→ℝ) :
    ‖iteratedFDeriv ℝ n (fun z => logNegative z w) p‖≤
      ‖w‖*∑i : Fin 3,‖iteratedFDeriv ℝ n (coefficient i) p‖ := by
  rw [derivative_sum,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (norm_le_pi_norm w i) (norm_nonneg _)

lemma compact_jet_bound {K : Set (ℝ×ℝ)} (hK : IsCompact K) (n : ℕ) :
    ∃C : ℝ,0<C ∧ ∀p∈K,∀j≤n,∀w : Fin 3 → ℝ,
      ‖iteratedFDeriv ℝ j (fun z => logNegative z w) p‖≤C*‖w‖ := by
  let J (p : ℝ×ℝ) := ∑j∈Finset.range (n+1),∑i : Fin 3,‖iteratedFDeriv ℝ j (coefficient i) p‖
  have hJ : Continuous J := by
    apply continuous_finsetSum
    intro j _
    apply continuous_finsetSum
    intro i _
    exact ((coefficient_contDiff i).continuous_iteratedFDeriv (by simp)).norm
  obtain ⟨C,hC⟩ := (hK.image hJ).bddAbove
  refine ⟨max C 0+1,by positivity,?_⟩
  intro p hp j hj w
  have hi : (∑i : Fin 3,‖iteratedFDeriv ℝ j (coefficient i) p‖)≤J p := by
    exact Finset.single_le_sum (s:=Finset.range (n+1))
      (f:=fun k : ℕ => ∑i : Fin 3,‖iteratedFDeriv ℝ k (coefficient i) p‖) (a:=j)
      (fun k _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hJC : J p≤max C 0+1 := (hC ⟨p,hp,rfl⟩).trans (by linarith [le_max_left C 0])
  exact (norm_derivative_le j p w).trans (by nlinarith [mul_le_mul_of_nonneg_left (hi.trans hJC) (norm_nonneg w)])

end DirichletWeylBound.TernaryThetaNegativeJets
