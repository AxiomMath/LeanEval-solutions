module

public import CFSG.Adapters.RankTwoModelTransports
public import LeanEval.Ore.Basic

/-!
# Transfer of Ore for `PSp_4` between finite fields of the same order
-/

public section

namespace CFSG.LeanEval.Ore.PSp4

open CFSG.Open

/-- Being a commutator-set-everything statement for `PSp_4(K)` depends only on the cardinality of `K`: if `|K| = |L|` and Ore's conjecture holds for `PSp_4(L)`, it holds for `PSp_4(K)`. -/
theorem ore_of_card_eq {K L : Type} [Field K] [Field L] [Finite K] [Finite L]
    (h : Nat.card K = Nat.card L) (hL : commutatorSet (StatedProj (StatedSp 2 L)) = Set.univ) :
    commutatorSet (StatedProj (StatedSp 2 K)) = Set.univ := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype L := Fintype.ofFinite L
  have hcard : Fintype.card K = Fintype.card L := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, h]
  let φ : K ≃+* L := FiniteField.ringEquivOfCardEq hcard
  let e := CFSG.Adapters.RankTwoModelTransports.statedProjCongr
    (CFSG.Adapters.RankTwoModelTransports.glCongr (ι := Fin 2 ⊕ Fin 2) φ)
    (CFSG.Adapters.RankTwoModelTransports.glCongr_statedSp φ 2)
    (CFSG.Adapters.RankTwoModelTransports.glCongr_statedScalars φ)
  exact commutatorSet_eq_univ_of_mulEquiv e hL

end CFSG.LeanEval.Ore.PSp4
