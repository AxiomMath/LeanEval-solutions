module

public import CFSG.Sporadic.Schreier.RuIso
public import LeanEval.Ore.Basic
public import CFSG.Blueprint.NativeSporadic

/-!
# Ru: transfer of the commutator statement from the permutation model `ruP` to the native carrier

`ruEquivP : Ru ≃* ruP` is the corpus isomorphism with the permutation group `ruP = ⟨ruA0, ruA1⟩ ≤ Sym(4060)`.
-/

public section

namespace CFSG.LeanEval.Ore.RuS

open CFSG.Sporadic.RuSchreier

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- Ore for the native carrier of `Ru` from Ore for the permutation model `ruP`. -/
theorem ore_Carrier_Ru_of_ruP (h : commutatorSet ruP = Set.univ) :
    commutatorSet (CFSG.Blueprint.NativeSporadic.Carrier .Ru) = Set.univ :=
  CFSG.LeanEval.Ore.commutatorSet_eq_univ_of_mulEquiv ruEquivP h

/-- the same, for a conjugate `Gp = ρ ruP ρ⁻¹` of the permutation model (certkit relabelling `ρ`). -/
theorem ore_Carrier_Ru_of_conj (ρ : Equiv.Perm (Fin 4060))
    (h : commutatorSet (ruP.map (MulAut.conj ρ).toMonoidHom) = Set.univ) :
    commutatorSet (CFSG.Blueprint.NativeSporadic.Carrier .Ru) = Set.univ :=
  CFSG.LeanEval.Ore.commutatorSet_eq_univ_of_mulEquiv
    (ruEquivP.trans (MulEquiv.subgroupMap (MulAut.conj ρ) ruP)) h

end CFSG.LeanEval.Ore.RuS
