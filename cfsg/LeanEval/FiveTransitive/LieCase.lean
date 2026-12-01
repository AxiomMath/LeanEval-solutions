module

public import LeanEval.FiveTransitive.Hyp
public import LeanEval.FiveTransitive.LiePSL2
public import LeanEval.FiveTransitive.LieAWire
public import LeanEval.FiveTransitive.Lie2A
public import LeanEval.FiveTransitive.LieB
public import LeanEval.FiveTransitive.LieC
public import LeanEval.FiveTransitive.LieD
public import LeanEval.FiveTransitive.ExcCase
public import LeanEval.FiveTransitive.LieSzRee

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Equiv MulAction

/-- **Node LIE.** The 4-transitive simple socle of a 5-transitive group of degree `≥ 81` not
containing `Alt(X)` is not a group of Lie type. `ih` is the classification in smaller degrees (available by strong
induction in node LD). -/
theorem SocleSetup.not_lie (hCFSG : TauCeti.ClassificationStatement.{0})
    {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N)
    (ih : ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (Q : Subgroup (Perm Y)),
      5 ≤ Fintype.card Y → Fintype.card Y < Fintype.card X → IsMultiplyPretransitive Q Y 5 →
      alternatingGroup Y ≤ Q ∨ (Fintype.card Y = 12 ∧ Nat.card Q = 95040) ∨
        (Fintype.card Y = 24 ∧ Nat.card Q = 244823040))
    (d : TauCeti.ValidLieTypeIndex) (e : N ≃* (TauCeti.CFSGIndex.lie d).Group) : False := by
  obtain ⟨d1, hv⟩ := d
  have hrange := (TauCeti.LieTypeIndex.inStandardRange_iff _).1
    ((TauCeti.LieTypeIndex.valid_iff _).1 hv).1
  cases d1 with
  | A r q =>
    have hr : 1 ≤ r := hrange.1
    rcases Nat.lt_or_ge r 2 with h1 | h2
    · obtain rfl : r = 1 := by omega
      exact h.not_lie_A1 q hv e
    · exact h.not_lie_A ⟨_, hv⟩ ⟨r, q, rfl, h2⟩ e
  | twistedA r q => exact h.not_lie_2A hCFSG ih ⟨_, hv⟩ ⟨r, q, rfl⟩ e
  | B r q => exact h.not_lie_B hCFSG ih ⟨_, hv⟩ ⟨r, q, rfl⟩ e
  | C r q => exact h.not_lie_C hCFSG ih ⟨_, hv⟩ ⟨r, q, rfl⟩ e
  | D r q => exact h.not_lie_D hCFSG ih ⟨_, hv⟩ (Or.inl ⟨r, q, rfl⟩) e
  | twistedD r q => exact h.not_lie_D hCFSG ih ⟨_, hv⟩ (Or.inr ⟨r, q, rfl⟩) e
  | E6 q => exact h.not_lie_Exc_all hCFSG ih ⟨_, hv⟩ (by exact trivial) e
  | E7 q => exact h.not_lie_Exc_all hCFSG ih ⟨_, hv⟩ (by exact trivial) e
  | E8 q => exact h.not_lie_Exc_all hCFSG ih ⟨_, hv⟩ (by exact trivial) e
  | F4 q => exact h.not_lie_Exc_all hCFSG ih ⟨_, hv⟩ (by exact trivial) e
  | G2 q => exact h.not_lie_Exc_all hCFSG ih ⟨_, hv⟩ (by exact trivial) e
  | twistedE6 q => exact h.not_lie_Exc_all hCFSG ih ⟨_, hv⟩ (by exact trivial) e
  | trialityD4 q => exact h.not_lie_Exc_all hCFSG ih ⟨_, hv⟩ (by exact trivial) e
  | suzuki m => exact h.not_lie_SzRee hCFSG ih ⟨_, hv⟩ (Or.inl ⟨m, rfl⟩) e
  | reeG2 m => exact h.not_lie_SzRee hCFSG ih ⟨_, hv⟩ (Or.inr (Or.inl ⟨m, rfl⟩)) e
  | reeF4 m => exact h.not_lie_SzRee hCFSG ih ⟨_, hv⟩ (Or.inr (Or.inr (Or.inl ⟨m, rfl⟩))) e
  | tits => exact h.not_lie_SzRee hCFSG ih ⟨_, hv⟩ (Or.inr (Or.inr (Or.inr rfl))) e

end CFSG.Applications.LeanEval.FiveTransitive
