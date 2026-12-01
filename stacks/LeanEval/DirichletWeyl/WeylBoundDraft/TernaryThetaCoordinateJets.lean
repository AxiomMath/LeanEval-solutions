module
public import Mathlib.Data.Nat.Choose.Multinomial
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCoordinates

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaCoordinateJets
open TernaryThetaCoordinates Set

/-- Six actual coefficient functions of the quadratic majorant in global z coordinates. -/
def coefficient (i : Fin 6) (p : ℝ×ℝ) : ℝ :=
  ![1+2*p.1^2*Real.exp (-2*p.2),Real.exp (-2*p.2)/2,
    p.1^2+p.1^4*Real.exp (-2*p.2)/2+Real.exp (2*p.2)/2,
    2*p.1*Real.exp (-2*p.2),-2*p.1-2*p.1^3*Real.exp (-2*p.2),
    -p.1^2*Real.exp (-2*p.2)] i

def monomial (w : Fin 3→ℝ) : Fin 6→ℝ := ![w 0^2,w 1^2,w 2^2,w 0*w 1,w 0*w 2,w 1*w 2]

lemma logMajorant_eq_sum (p : ℝ×ℝ) (w : Fin 3→ℝ) :
    logMajorant p w=∑i : Fin 6,monomial w i*coefficient i p := by
  simp [logMajorant,monomial,coefficient,Fin.sum_univ_succ]
  ring

lemma coefficient_contDiff (i : Fin 6) : ContDiff ℝ ⊤ (coefficient i) := by
  change ContDiff ℝ ⊤ (fun p => coefficient i p)
  fin_cases i <;> unfold coefficient <;> dsimp <;> fun_prop

lemma monomial_norm_le (w : Fin 3→ℝ) (i : Fin 6) : ‖monomial w i‖≤‖w‖^2 := by
  have h (a b : Fin 3) : ‖w a*w b‖≤‖w‖^2 := by
    rw [norm_mul,pow_two]
    exact mul_le_mul (norm_le_pi_norm w a) (norm_le_pi_norm w b) (norm_nonneg _) (norm_nonneg _)
  fin_cases i
  · simpa [monomial,pow_two] using h 0 0
  · simpa [monomial,pow_two] using h 1 1
  · simpa [monomial,pow_two] using h 2 2
  · simpa [monomial] using h 0 1
  · simpa [monomial] using h 0 2
  · simpa [monomial] using h 1 2

lemma logMajorant_contDiff (w : Fin 3→ℝ) : ContDiff ℝ ⊤ (fun p => logMajorant p w) :=
  contDiff_logMajorant.comp (f:=fun p : ℝ×ℝ => (p,w)) (contDiff_id.prodMk contDiff_const)

/-- Exact derivatives of the actual majorant, keeping its quadratic lattice-coordinate degree. -/
lemma derivative_sum (n : ℕ) (p : ℝ×ℝ) (w : Fin 3→ℝ) :
    iteratedFDeriv ℝ n (fun z => logMajorant z w) p=
      ∑i : Fin 6,monomial w i • iteratedFDeriv ℝ n (coefficient i) p := by
  simp_rw [logMajorant_eq_sum]
  rw [iteratedFDeriv_fun_sum_apply (fun i _ =>
    (contDiff_const.mul (coefficient_contDiff i)).contDiffAt.of_le (by simp))]
  apply Finset.sum_congr rfl
  intro i _
  exact iteratedFDeriv_const_smul_apply' (a:=monomial w i) (f:=coefficient i)
    ((coefficient_contDiff i).contDiffAt.of_le (by simp))

lemma norm_derivative_le (n : ℕ) (p : ℝ×ℝ) (w : Fin 3→ℝ) :
    ‖iteratedFDeriv ℝ n (fun z => logMajorant z w) p‖≤
      ‖w‖^2*∑i : Fin 6,‖iteratedFDeriv ℝ n (coefficient i) p‖ := by
  rw [derivative_sum,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (monomial_norm_le w i) (norm_nonneg _)

/-- Positive compact-uniform majorant for every coefficient jet through a specified order. -/
lemma compact_jet_bound {K : Set (ℝ×ℝ)} (hK : IsCompact K) (n : ℕ) :
    ∃C : ℝ,0<C ∧ ∀p∈K,∀j≤n,∀w : Fin 3→ℝ,
      ‖iteratedFDeriv ℝ j (fun z => logMajorant z w) p‖≤C*‖w‖^2 := by
  let J (p : ℝ×ℝ) := ∑j∈Finset.range (n+1),∑i : Fin 6,‖iteratedFDeriv ℝ j (coefficient i) p‖
  have hJ : Continuous J := by
    apply continuous_finsetSum
    intro j _
    apply continuous_finsetSum
    intro i _
    exact ((coefficient_contDiff i).continuous_iteratedFDeriv (by simp)).norm
  obtain ⟨C,hC⟩ := (hK.image hJ).bddAbove
  refine ⟨max C 0+1,by positivity,?_⟩
  intro p hp j hj w
  have hi : (∑i : Fin 6,‖iteratedFDeriv ℝ j (coefficient i) p‖)≤J p := by
    exact Finset.single_le_sum (s:=Finset.range (n+1))
      (f:=fun k : ℕ => ∑i : Fin 6,‖iteratedFDeriv ℝ k (coefficient i) p‖) (a:=j)
      (fun k _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hJC : J p≤max C 0+1 := (hC ⟨p,hp,rfl⟩).trans (by linarith [le_max_left C 0])
  exact (norm_derivative_le j p w).trans (by nlinarith [mul_le_mul_of_nonneg_left (hi.trans hJC) (sq_nonneg ‖w‖)])

end DirichletWeylBound.TernaryThetaCoordinateJets
