module

public import LeanEval.Ore.Lie.ExcResidue.Q4TorusG2
public import LeanEval.Ore.Lie.ExcResidue.TorusWordsE7

/-!
# `Q4TorusIn` for `E7(4)` and `E8(4)`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall

theorem units_pow_four {K : Type} [Field K] [Finite K] (hK : Nat.card K = 4) (s : Kˣ) :
    (s ^ 2) ^ 2 = s := by
  have h3 := units_pow_three hK s
  calc (s ^ 2) ^ 2 = s * s ^ 3 := by group
    _ = s := by rw [h3, mul_one]

@[expose] noncomputable def q4TorusE7 (K : Type) [Field K] [Finite K] [CharP K 2] (hK : Nat.card K = 4) :
    Q4TorusIn Tag.E7 K nodeE7 where
  lev := levelElt Tag.E7 K
  lev_mem ζ := by
    have := levelElt_mem_torusGroup (τ := Tag.E7) (K := K) (ζ ^ 2)
    simpa [routePVec, units_pow_four hK] using this
  lev_mul := levelElt_mul
  lev_one := levelElt_one
  lev_act ζ d x hx := levelElt_act ζ hx
  split t ht := coset_split (τ := Tag.E7) (K := K) (fun s => by
    refine ⟨s, ?_⟩
    have h3 := units_pow_three hK s
    simp only [routePVec, routePNode]
    calc s ^ 7 = s * (s ^ 3) ^ 2 := by group
      _ = s := by rw [h3]; simp) ht
  w := wordE7
  hw := hw_E7
  inv := nWord_levelElt wordE7 (fun β hβ => hnode_E7 hβ)

@[expose] noncomputable def q4TorusE8 (K : Type) [Field K] [Finite K] [CharP K 2] (hK : Nat.card K = 4) :
    Q4TorusIn Tag.E8 K nodeE8 where
  lev := levelElt Tag.E8 K
  lev_mem ζ := by simpa [routePVec] using levelElt_mem_torusGroup (τ := Tag.E8) (K := K) ζ
  lev_mul := levelElt_mul
  lev_one := levelElt_one
  lev_act ζ d x hx := levelElt_act ζ hx
  split t ht := coset_split (τ := Tag.E8) (K := K) (fun s => by
    refine ⟨s ^ 2, ?_⟩
    have h3 := units_pow_three hK s
    simp only [routePVec, routePNode]
    calc (s ^ 2) ^ 8 = s * (s ^ 3) ^ 5 := by group
      _ = s := by rw [h3]; simp) ht
  w := wordE8
  hw := hw_E8
  inv := nWord_levelElt wordE8 (fun β hβ => hnode_E8 hβ)

theorem q4TorusE8_lev (K : Type) [Field K] [Finite K] [CharP K 2] (hK : Nat.card K = 4) :
    (q4TorusE8 K hK).lev = levelElt Tag.E8 K := rfl

end CFSG.LeanEval.Ore.ExcResidue
