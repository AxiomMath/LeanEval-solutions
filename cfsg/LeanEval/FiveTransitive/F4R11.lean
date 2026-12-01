module

public import LeanEval.FiveTransitive.F4R10

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.F4Ree

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps
open CFSG.LieType.Ree CFSG.LieType.Ree.ReeTag CFSG.LieType.Ree.LargeReeCover MulAction

variable {K : Type} [Field K] [CharP K 2] {a : ℕ} [Finite K]

theorem F4tag_eq : F4.tag = Tag.F4 := rfl

/-- The `AbelPair` data for `²F₄(q)`. -/
@[expose] noncomputable def reeData (hK : Nat.card K = 2 ^ (2 * a + 1)) :
    AbelPair.Data (F4.reeGamma K a) (K × K × K × K) K where
  ψ :=
    { toFun := fun x => ⟨Gel (a := a) (Multiplicative.toAdd x).1 (Multiplicative.toAdd x).2,
        Gel_mem hK _ _⟩
      map_one' := Subtype.ext (Gel_zero (a := a) (K := K))
      map_mul' := fun x y => Subtype.ext (Gel_mul (a := a) _ _ _ _).symm.symm.symm }
  n := fun c => ⟨Nel (a := a) c, Nel_mem hK c⟩
  B := Bf
  conj := fun c d u => Subtype.ext (Nel_conj (a := a) c d u)

end CFSG.Applications.LeanEval.FiveTransitive.F4Ree
