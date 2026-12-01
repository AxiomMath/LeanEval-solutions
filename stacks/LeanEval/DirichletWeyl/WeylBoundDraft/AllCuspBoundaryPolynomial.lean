module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspBoundaryMatrix
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspCriticalGrowth

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspBoundaryPolynomial
open Classical Complex Set AllCuspLogPackets
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma continuous_entry (i j : SingularCusp χ) :
    Continuous (fun t : ℝ=>AllCuspBoundaryMatrix.matrix χ t i j) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have ha := AllCuspBoundaryMatrix.analyticAt_patched χ j i
    (s:=(1/2:ℂ)+I*(t:ℂ)) (by simp) (by
      intro he
      have hr := congrArg Complex.re he
      norm_num at hr)
  exact ha.continuousAt.comp (f:=fun t : ℝ=>(1/2:ℂ)+I*(t:ℂ)) (by fun_prop)

/-- The genuine boundary entry has polynomial growth at all heights, including its filled threshold. -/
lemma exists_entry_bound (i j : SingularCusp χ) : ∃ C : ℝ, 0<C ∧ ∀ t : ℝ,
    ‖AllCuspBoundaryMatrix.matrix χ t i j‖≤C*(1+|t|)^15 := by
  obtain ⟨D,hD⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).exists_bound_of_continuousOn
    (continuous_entry χ i j).continuousOn
  obtain ⟨C,hC,hc⟩ := AllCuspCriticalGrowth.exists_scattering_bound χ j i
  refine ⟨C+(max D 0+1),by positivity,?_⟩
  intro t
  have hp : 1≤(1+|t|)^15 := one_le_pow₀ (by linarith [abs_nonneg t])
  by_cases ht : 1≤|t|
  · have hh : (1/2:ℂ)+I*(t:ℂ)≠1/2 := by
      intro he
      have hi : t=0 := by simpa using congrArg Complex.im he
      norm_num [hi] at ht
    rw [AllCuspBoundaryMatrix.matrix,AllCuspBoundaryMatrix.patched_eq χ j i hh]
    have he := hc (1/2) t (by norm_num) (by norm_num) ht
    simp only [ofReal_div,ofReal_one,ofReal_ofNat] at he
    exact he.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
  · have hm : t∈Icc (-1:ℝ) 1 := abs_le.mp (le_of_lt (lt_of_not_ge ht))
    calc
      _ ≤ max D 0+1 := (hD t hm).trans (by linarith [le_max_left D 0])
      _ ≤ (max D 0+1)*(1+|t|)^15 := le_mul_of_one_le_right (by positivity) hp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- One actual finite-cusp polynomial bound, with no unitary matrix hypothesis. -/
lemma exists_matrix_bound : ∃ C : ℝ, 0<C ∧ ∀ (t : ℝ) (i j : SingularCusp χ),
    ‖AllCuspBoundaryMatrix.matrix χ t i j‖≤C*(1+|t|)^15 := by
  choose C hC hc using exists_entry_bound χ
  have hs : 0≤∑ i,∑ j,C i j := Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>(hC i j).le))
  refine ⟨(∑ i,∑ j,C i j)+1,by linarith,?_⟩
  intro t i j
  have hij : C i j≤∑ a,∑ b,C a b :=
    (Finset.single_le_sum (fun b _=>(hC i b).le) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun a _=>Finset.sum_nonneg (fun b _=>(hC a b).le)) (Finset.mem_univ i))
  exact (hc i j t).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end DirichletWeylBound.AllCuspBoundaryPolynomial
