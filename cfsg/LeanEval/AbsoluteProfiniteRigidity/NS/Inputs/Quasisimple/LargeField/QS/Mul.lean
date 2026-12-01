module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.E.Frame

/-!
# `StdCover` for pointwise products of sets (`lf-QS-mul`)
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.QS

open NikolovSegal.Quasisimple.LargeField NikolovSegal.Quasisimple.LargeField.A
  NikolovSegal.Quasisimple.LargeField.E
open scoped Pointwise

variable {G : Type*} [Group G]

theorem stdCover_mul {S₁ S₂ : Set G} {𝒜 : Set (MulAut G)} {L₁ L₂ : ℕ}
    (h₁ : StdCover S₁ 𝒜 L₁) (h₂ : StdCover S₂ 𝒜 L₂) : StdCover (S₁ * S₂) 𝒜 (L₁ + L₂) := by
  intro γ hγ
  obtain ⟨c₁, hc₁⟩ := h₁ (fun l => γ (Fin.castAdd L₂ l)) (fun l => hγ _)
  obtain ⟨c₂, hc₂⟩ := h₂ (fun l => γ (Fin.natAdd L₁ l)) (fun l => hγ _)
  refine ⟨Fin.append c₁ c₂, ?_⟩
  have h := hc₁.mul hc₂
  have e : (fun i : Fin (L₁ + L₂) => MulAut.conj (Fin.append c₁ c₂ i) * γ i) =
      Fin.append (fun l : Fin L₁ => MulAut.conj (c₁ l) * γ (Fin.castAdd L₂ l))
        (fun l : Fin L₂ => MulAut.conj (c₂ l) * γ (Fin.natAdd L₁ l)) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Fin.append_left]
    · rw [Fin.append_right, Fin.append_right]
  rw [e]
  exact h

end NikolovSegal.Quasisimple.LargeField.QS
