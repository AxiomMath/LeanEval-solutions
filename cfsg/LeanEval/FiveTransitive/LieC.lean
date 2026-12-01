module

public import LeanEval.FiveTransitive.LieCSp
public import CFSG.LocalAnalysis.QuasithinUnique.SQTK.TypeCCarrier

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Equiv MulAction

/-- **Node LIE, family C** (`PSp(2m, q)`, `m ≥ 3`): reduced to the open minimal-index bound
`psp_index_lower` (`LieBCSp.lean`); the transvection class bound (`SpClass.psp_class`) and node CC
(`SocleSetup.false_of_class_index`) are proved. -/
theorem SocleSetup.not_lie_C (hCFSG : TauCeti.ClassificationStatement.{0})
    {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N)
    (ih : ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (Q : Subgroup (Perm Y)),
      5 ≤ Fintype.card Y → Fintype.card Y < Fintype.card X → IsMultiplyPretransitive Q Y 5 →
      alternatingGroup Y ≤ Q ∨ (Fintype.card Y = 12 ∧ Nat.card Q = 95040) ∨
        (Fintype.card Y = 24 ∧ Nat.card Q = 244823040))
    (d : TauCeti.ValidLieTypeIndex) (hd : ∃ r q, d.1 = .C r q)
    (e : N ≃* (TauCeti.CFSGIndex.lie d).Group) : False := by
  obtain ⟨⟨d1, hv⟩, rfl⟩ := (⟨d, rfl⟩ : ∃ d', d' = d)
  obtain ⟨r, q, hrq⟩ := hd
  simp only at hrq
  subst hrq
  exact h.not_psp_all (CFSG.QuasithinUnique.SQTK.statedClassicalModel_typeC r q hv e)

end CFSG.Applications.LeanEval.FiveTransitive
