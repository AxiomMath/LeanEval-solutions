module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.DStar.TypeO.PlusZ4
public import CFSG.LieType.Steinberg.CentralExt.OrthogonalTwoMultiplier
public import CFSG.LieType.Steinberg.CentralExt.POmegaPlusMultiplier
public import CFSG.Adapters.TauCetiLieModels

/-!
# `δ*`, type D: final leaf and catalogue form (node `qs-dstar-typeO-plus-final`)
-/

public section

namespace NikolovSegal.Quasisimple.DStar.TypeO

open CFSG.Assembly.LowTwoRank CFSG.LieType.Universal.Spin CFSG.ClassicalGroups.Orthogonal
  CFSG.LieType.Steinberg.CentralExt.SpinPlusClosed CliffordAlgebra NikolovSegal.Quasisimple.DStar
  NikolovSegal.Quasisimple.DStar.TypeU CFSG.Open
open scoped commutatorElement

variable {K : Type} [Field K] {n : ℕ}

universe u

/-- (`qs-dstar-typeO-plus`) The leaf for `PΩ⁺_{2n}(K)`. -/
theorem typePlus_leaf [Finite K] (hg : PGood n (Nat.card K))
    {S : Type u} [Group S] [Finite S] (hperf : Group.IsPerfect S)
    (e : (S ⧸ Subgroup.center S) ≃* StatedProj (StatedOmega (StatedQuadPlus n K))) :
    NikolovSegal.Quasisimple.DStar.CentralGen2 S := by
  obtain ⟨hn4, hq⟩ := hg
  have hn : 3 ≤ n := by omega
  by_cases h2 : (2 : K) = 0
  · -- even characteristic: trivial multiplier
    haveI : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    haveI := Fintype.ofFinite K
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨f, hf, hcard⟩ := FiniteField.card K 2
    have hK : Nat.card K = 2 ^ (f : ℕ) := by rw [Nat.card_eq_fintype_card]; exact hcard
    have hfpos : 1 ≤ (f : ℕ) := f.pos
    have hgen : CFSG.Blueprint.Multiplier.genericOrders .POmegaPlus n 2 f = (1, 1) := by
      simp only [CFSG.Blueprint.Multiplier.genericOrders]
      exact ite_eq_left (Nat.even_pow.2 ⟨even_two, by omega⟩)
    have hM : Nat.card (CFSG.Open.griessHopfMultiplier
        (StatedProj (StatedOmega (StatedQuadPlus n K)))) = 1 := by
      by_cases hf1 : (f : ℕ) = 1
      · have hK2 : Nat.card K = 2 := by rw [hK, hf1]; norm_num
        have hn5 : 5 ≤ n := by
          rcases hq with h3 | ⟨-, hn5⟩
          · omega
          · exact hn5
        obtain ⟨-, ⟨eM⟩⟩ :=
          CFSG.LieType.Steinberg.CentralExt.OrthogonalTwo.pomegaPlus_two_hopfMultiplier
          (p := 2) (f := f) hn5 hK hK2
        rw [Nat.card_congr eM.toEquiv]
        simp only [CFSG.Blueprint.Multiplier.generic, hgen]
        simp
      · have h4 : 4 ≤ Nat.card K := by
          rw [hK]
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (f : ℕ) := Nat.pow_le_pow_right (by norm_num) (by omega)
        obtain ⟨-, ⟨eM⟩⟩ :=
          CFSG.LieType.Steinberg.CentralExt.SpinPlusClosed.pomegaPlus_hopfMultiplier
          (p := 2) (f := f) hn hK h4
        rw [Nat.card_congr eM.toEquiv]
        simp only [CFSG.Blueprint.Multiplier.generic, hgen]
        simp
    exact NikolovSegal.Quasisimple.DStar.CentralGen.toGen2 (centralGen_of_hopf_card_one hperf e hM)
  · have hK : 4 ≤ Nat.card K ∨ (Nat.card K = 3 ∧ 4 ≤ n) := by
      have hodd : Nat.card K % 2 = 1 := by
        haveI := Fintype.ofFinite K
        have hc : ringChar K ≠ 2 := fun h => h2 (by
          have : ((2 : ℕ) : K) = 0 := by rw [← h]; exact ringChar.Nat.cast_ringChar
          exact_mod_cast this)
        rw [Nat.card_eq_fintype_card]
        exact FiniteField.odd_card_of_char_ne_two hc
      rcases hq with h3 | ⟨h2', -⟩
      · by_cases h4 : 4 ≤ Nat.card K
        · exact Or.inl h4
        · exact Or.inr ⟨by omega, hn4⟩
      · omega
    refine centralGen2_reduce hperf e fun T _ _ hT eT => ?_
    exact typePlus_leaf0 h2 hn hK (fun ho hsq => exists_z4_commutator hn ho h2 hsq) hT eT

theorem typeD_leaf_catalog (r : ℕ) (q : TauCeti.PrimePower) (hv :
    (TauCeti.LieTypeIndex.D r q).Valid)
    (hg : PGood r (q.p ^ q.exponent))
    {S : Type u} [Group S] [Finite S] (hperf : Group.IsPerfect S)
    (e : (S ⧸ Subgroup.center S) ≃* TauCeti.ValidLieTypeIndex.Group ⟨.D r q, hv⟩) :
    NikolovSegal.Quasisimple.DStar.CentralGen2 S := by
  have hm := CFSG.Models.lieModel_D r q hv (MulEquiv.refl _)
  rcases hm.2 with ⟨-, K, _, _, hK, ⟨φ⟩⟩ | ⟨h0, -⟩
  · have hg' := hg
    rw [← hK] at hg'
    exact typePlus_leaf hg' hperf (e.trans φ)
  · have := hg.1; omega

end NikolovSegal.Quasisimple.DStar.TypeO
