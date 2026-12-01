module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryReciprocalTransfer
public import LeanEval.DirichletWeyl.WeylBoundDraft.PeriodicLHorizontal
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharacterHorizontalReciprocal

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CharacterBoundaryReciprocal
open Complex

lemma exists_bound (q : ℕ+) (χ : DirichletCharacter ℂ q) : ∃ C : ℝ, 1≤C ∧
    ∀ t : ℝ, 1≤|t| → ‖(χ.LFunction (1+I*(t:ℂ)))⁻¹‖≤C*(1+|t|)^10 := by
  obtain ⟨M,hM,hm⟩ := CharacterHorizontalReciprocal.exists_bound q χ
  obtain ⟨D,hD,hd⟩ := PeriodicLHorizontal.exists_bound q χ
  refine ⟨16*M^4*D^3,?_,?_⟩
  · have hp := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=4) hM) (one_le_pow₀ (n:=3) hD)
    nlinarith
  · intro t ht
    have hnz (x : ℝ) (hx : 0<x) (hx1 : x≤1) : χ.LFunction (1+(x:ℂ)+I*(t:ℂ))≠0 := by
      apply χ.LFunction_ne_zero_of_one_le_re
      · right; intro he
        have hr := congrArg Complex.re he
        simp at hr
        linarith
      · simp; linarith
    have he := BoundaryReciprocalTransfer.bound (fun x=>χ.LFunction (1+(x:ℂ)+I*(t:ℂ))) hM hD
      (by linarith [abs_nonneg t] : 1≤1+|t|) hnz
      (fun x hx hx1=>hm x t hx hx1 ht)
      (fun x hx hx1=>by simpa only [Complex.ofReal_zero,add_zero,DirichletCharacter.LFunction] using hd x t hx.le hx1 ht)
    simpa only [Complex.ofReal_zero,add_zero] using he

end DirichletWeylBound.CharacterBoundaryReciprocal
