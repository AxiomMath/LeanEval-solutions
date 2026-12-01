module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Defs

/-! # `Inn X` is normal in `Aut X` (instance, so that `Out X` is a group) -/

public section

namespace NikolovSegal.OutDerived

instance innNormal (X : Type*) [Group X] : (MulAut.conj (G := X)).range.Normal :=
  ⟨fun _ ⟨s, hs⟩ g => ⟨g s, by
    subst hs; ext y; simp [MulAut.conj_apply, mul_assoc]⟩⟩

end NikolovSegal.OutDerived
