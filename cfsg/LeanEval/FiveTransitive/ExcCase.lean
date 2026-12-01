module

public import LeanEval.FiveTransitive.ExcGlueG2Main
public import LeanEval.FiveTransitive.ExcGlueF4
public import LeanEval.FiveTransitive.ExcGlueE6
public import LeanEval.FiveTransitive.ExcGlueD4tw
public import LeanEval.FiveTransitive.G2C3Glue
public import LeanEval.FiveTransitive.F4O
public import LeanEval.FiveTransitive.ExcGlueE7
public import LeanEval.FiveTransitive.ExcGlueE8
public import LeanEval.FiveTransitive.ExcGlueE6tw

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Equiv MulAction

/-- The exceptional families handled so far: `G2` with `p ≠ 3`, `F4` with `p` odd, `E6` any `q`. -/
def ExcGood : TauCeti.LieTypeIndex → Prop
  | .G2 q => q.p ≠ 3
  | .F4 q => q.p ≠ 2
  | .E6 _ => True
  | _ => False

theorem SocleSetup.not_lie_Exc_partial {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N)
    (d : TauCeti.ValidLieTypeIndex) (hd : ExcFamily d.1) (hgood : ExcGood d.1)
    (e : N ≃* (TauCeti.CFSGIndex.lie d).Group) : False := by
  obtain ⟨idx, hv⟩ := d
  cases idx with
  | G2 q => exact h.not_lie_G2_ne3 ⟨_, hv⟩ ⟨q, rfl⟩ (fun q' hq' => by
      have : q' = q := by injection hq' with h; exact h.symm
      subst this; exact hgood) e
  | F4 q => exact h.not_lie_F4_odd ⟨_, hv⟩ ⟨q, rfl⟩ (fun q' hq' => by
      have : q' = q := by injection hq' with h; exact h.symm
      subst this; exact hgood) e
  | E6 q => exact h.not_lie_E6 ⟨_, hv⟩ ⟨q, rfl⟩ e
  | _ => exact hgood.elim

/-- **Node Exc (assembled).** No exceptional group (`ExcFamily`, LieExc.lean) is the socle;
proved by a per-group dispatch. -/
theorem SocleSetup.not_lie_Exc_all (hCFSG : TauCeti.ClassificationStatement.{0})
    {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N)
    (ih : ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (Q : Subgroup (Perm Y)),
      5 ≤ Fintype.card Y → Fintype.card Y < Fintype.card X → IsMultiplyPretransitive Q Y 5 →
      alternatingGroup Y ≤ Q ∨ (Fintype.card Y = 12 ∧ Nat.card Q = 95040) ∨
        (Fintype.card Y = 24 ∧ Nat.card Q = 244823040))
    (d : TauCeti.ValidLieTypeIndex) (hd : ExcFamily d.1)
    (e : N ≃* (TauCeti.CFSGIndex.lie d).Group) : False := by
  obtain ⟨idx, hv⟩ := d
  cases idx with
  | G2 q =>
    by_cases h3 : q.p = 3
    · exact h.not_lie_G2_p3 ⟨_, hv⟩ ⟨q, rfl⟩ (fun q' hq' => by
        have : q' = q := by injection hq' with h; exact h.symm
        subst this; exact h3) e
    · exact h.not_lie_G2_ne3 ⟨_, hv⟩ ⟨q, rfl⟩ (fun q' hq' => by
        have : q' = q := by injection hq' with h; exact h.symm
        subst this; exact h3) e
  | F4 q =>
    by_cases h2 : q.p = 2
    · exact h.not_lie_F4_even ⟨_, hv⟩ ⟨q, rfl⟩ (fun q' hq' => by
        have : q' = q := by injection hq' with h; exact h.symm
        subst this; exact h2) e
    · exact h.not_lie_F4_odd ⟨_, hv⟩ ⟨q, rfl⟩ (fun q' hq' => by
        have : q' = q := by injection hq' with h; exact h.symm
        subst this; exact h2) e
  | E6 q => exact h.not_lie_E6 ⟨_, hv⟩ ⟨q, rfl⟩ e
  | E7 q => exact h.not_lie_E7 ⟨_, hv⟩ ⟨q, rfl⟩ e
  | E8 q => exact h.not_lie_E8 ⟨_, hv⟩ ⟨q, rfl⟩ e
  | twistedE6 q => exact h.not_lie_E6tw ⟨_, hv⟩ ⟨q, rfl⟩ e
  | trialityD4 q => exact h.not_lie_D4tw ⟨_, hv⟩ ⟨q, rfl⟩ e
  | _ => exact hd.elim

end CFSG.Applications.LeanEval.FiveTransitive
