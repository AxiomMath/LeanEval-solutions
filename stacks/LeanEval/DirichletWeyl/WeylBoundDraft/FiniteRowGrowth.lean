module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PeriodicLGrowth
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteRowRegularized
public import LeanEval.DirichletWeyl.WeylBoundDraft.ReciprocalL

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FiniteRowGrowth
open Complex FiniteRowCharacterProjection PeriodicRowLFunction

/-- The actual finite row regularization has quadratic growth uniformly on Re(w)>=3/2. -/
lemma exists_regularized_bound (q : ℕ+) (K : ZMod q → ZMod q → ℂ) :
    ∃ C : ℝ, 0<C ∧ ∀ w : ℂ, (3/2:ℝ)≤w.re →
      ‖FiniteRowRegularized.regularized q K w‖≤C*(1+‖w‖)^2 := by
  classical
  choose C hC hbound using fun ψ : DirichletCharacter ℂ q=>
    PeriodicLGrowth.exists_regularized_bound q (mass q (project q K ψ))
  let D : ℝ := rightLineMajorant (3/2)
  have hD : 0≤D := rightLineMajorant_nonneg _
  have hsum : 0≤∑ ψ : DirichletCharacter ℂ q,C ψ := Finset.sum_nonneg (fun ψ _=>(hC ψ).le)
  refine ⟨4*D*(∑ ψ : DirichletCharacter ℂ q,C ψ)+1,by positivity,?_⟩
  intro w hw
  have hn : 1+‖w-1‖≤2*(1+‖w‖) := by
    have h := norm_sub_le w (1:ℂ)
    simp only [norm_one] at h
    linarith [norm_nonneg w]
  unfold FiniteRowRegularized.regularized
  calc
    _ ≤ ∑ ψ : DirichletCharacter ℂ q,
        ‖PeriodicLRegularized.regularized q (mass q (project q K ψ)) (w-1)/ψ.LFunction w‖ := norm_sum_le _ _
    _ ≤ ∑ ψ : DirichletCharacter ℂ q,C ψ*(2*(1+‖w‖))^2*D := by
      apply Finset.sum_le_sum
      intro ψ hψ
      have hCψ := (hC ψ).le
      rw [div_eq_mul_inv,norm_mul]
      apply mul_le_mul _ (ReciprocalL.norm_inv_LFunction_le (by norm_num : (1:ℝ)<3/2) ψ hw)
        (norm_nonneg _) (by positivity)
      exact (hbound ψ (w-1) (by simp; linarith)).trans (by gcongr)
    _ = 4*D*(∑ ψ : DirichletCharacter ℂ q,C ψ)*(1+‖w‖)^2 := by
      simp only [←Finset.sum_mul]
      ring
    _ ≤ _ := by nlinarith [sq_nonneg (1+‖w‖)]

end DirichletWeylBound.FiniteRowGrowth
