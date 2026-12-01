module
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteRowContinuation

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.FiniteRowParity
open Complex FiniteRowCharacterProjection PeriodicRowLFunction

lemma project_even (q : ℕ+) (K : ZMod q→ZMod q→ℂ)
    (hK : ∀ c d,K (-c) (-d)=K c d) (ψ : DirichletCharacter ℂ q) (c d : ZMod q) :
    project q K ψ (-c) (-d)=project q K ψ c d := by
  simp only [project,mul_neg,hK]

lemma mass_even (q : ℕ+) (K : ZMod q→ZMod q→ℂ)
    (hK : ∀ c d,K (-c) (-d)=K c d) : Function.Even (mass q K) := by
  intro c
  unfold mass
  rw [←Equiv.sum_comp (Equiv.neg (ZMod q)) (fun d=>K (-c) d)]
  exact Finset.sum_congr rfl (fun d _=>hK c d)

lemma projected_mass_even (q : ℕ+) (K : ZMod q→ZMod q→ℂ)
    (hK : ∀ c d,K (-c) (-d)=K c d) (ψ : DirichletCharacter ℂ q) :
    Function.Even (mass q (project q K ψ)) :=
  mass_even q _ (project_even q K hK ψ)

end DirichletWeylBound.FiniteRowParity
