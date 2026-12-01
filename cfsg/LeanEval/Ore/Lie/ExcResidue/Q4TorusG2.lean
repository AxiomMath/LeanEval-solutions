module

public import LeanEval.Ore.Lie.ExcResidue.Q4Inst
public import LeanEval.Ore.Lie.ExcResidue.TorusSplit
public import LeanEval.Ore.Lie.ExcResidue.TorusWordsG2

/-!
# `Q4TorusIn` for `G2(4)`, from `x-rg-torus`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall

/-- every `ζ ∈ Kˣ` (`|K| = 4`) is `μ ^ 2`, i.e. `μ = ζ ^ 2` -/
theorem units_exists_pow_two {K : Type} [Field K] [Finite K] (hK : Nat.card K = 4) (s : Kˣ) :
    ∃ μ : Kˣ, μ ^ 2 = s := ⟨s ^ 2, by
  have h3 := units_pow_three hK s
  calc (s ^ 2) ^ 2 = s * s ^ 3 := by group
    _ = s := by rw [h3, mul_one]⟩

noncomputable def q4TorusG2 (K : Type) [Field K] [Finite K] [CharP K 2] (hK : Nat.card K = 4) :
    Q4TorusIn Tag.G2 K nodeG2 where
  lev := levelElt Tag.G2 K
  lev_mem ζ := by simpa [routePVec] using levelElt_mem_torusGroup (τ := Tag.G2) (K := K) ζ
  lev_mul := levelElt_mul
  lev_one := levelElt_one
  lev_act ζ d x hx := levelElt_act ζ hx
  split t ht := coset_split (τ := Tag.G2) (K := K) (fun s => by
    obtain ⟨μ, hμ⟩ := units_exists_pow_two hK s
    exact ⟨μ, by simpa [routePVec, routePNode] using hμ⟩) ht
  w := wordG2
  hw := hw_G2
  inv := nWord_levelElt wordG2 (fun β hβ => hnode_G2 hβ)

end CFSG.LeanEval.Ore.ExcResidue
