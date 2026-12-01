module

public import LeanEval.Ore.Sporadic.B.SylowEscape
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BThreeFi23Reps
public import CFSG.Sporadic.Fi23.Setup
public import CFSG.Sporadic.Fi23.Simple
public import CFSG.Monster.B.Final.PinnedBOrder
public import Mathlib.Tactic.NormNum.Prime

public section

namespace CFSG.LeanEval.Ore.BSylow

open CFSG.Blueprint.NativeSporadic

private theorem fact3_of {N : ℕ} (h1 : 3 ^ 13 ∣ N) (h2 : ¬ 3 ^ 14 ∣ N) (hN : N ≠ 0) :
    N.factorization 3 = 13 := by
  have hp : (3 : ℕ).Prime := by norm_num
  have a := (Nat.Prime.pow_dvd_iff_le_factorization hp hN).mp h1
  have b : ¬ 14 ≤ N.factorization 3 := fun h => h2 ((Nat.Prime.pow_dvd_iff_le_factorization hp hN).mpr h)
  omega

/-- Let `φ : A → C` be an injective homomorphism with `|A|` and `|C|` the orders of the Fischer
group `Fi23` and the Baby Monster, respectively, and suppose every element of `A` is a
commutator. Then every element of `C` of order a power of 3 is a commutator. -/
theorem three_generic {A C : Type*} [Group A] [Group C] (φ : A →* C)
    (hf : Function.Injective φ) (hcA : Nat.card A = 4089470473293004800)
    (hcC : Nat.card C = 4154781481226426191177580544000000)
    (hA : commutatorSet A = Set.univ) :
    ∀ (k : ℕ) (g : C), orderOf g = 3 ^ k → g ∈ commutatorSet C := by
  haveI : Finite C := Nat.finite_of_card_ne_zero (by rw [hcC]; norm_num)
  haveI : Finite A := Nat.finite_of_card_ne_zero (by rw [hcA]; norm_num)
  have hfac : (Nat.card A).factorization 3 = (Nat.card C).factorization 3 := by
    rw [hcC, hcA, fact3_of (by norm_num) (by norm_num) (by norm_num),
      fact3_of (by norm_num) (by norm_num) (by norm_num)]
  intro k g hg
  exact p_element_commutator φ hf (by norm_num) hfac hA g ⟨k, hg⟩

/-- The embedding `Fi23 ↪ B`. -/
noncomputable def fi23ToB : CFSG.Blueprint.NativeSporadic.Fi23 →* CFSG.Blueprint.NativeSporadic.B :=
  (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BThreeFi23.phiB).comp
    (CFSG.Sporadic.Fi23.fi23EquivJ : CFSG.Blueprint.NativeSporadic.Fi23 →*
      CFSG.Sporadic.Fi23.J)

/-- The embedding of `Fi23` into the Baby Monster is injective. -/
theorem fi23ToB_injective : Function.Injective fi23ToB := by
  intro x y h
  exact CFSG.Sporadic.Fi23.fi23EquivJ.injective
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BThreeFi23.phiB_injective h)

/-- E2 (Sylow escape): `Fi23 ↪ B` through `phiB` contains a Sylow 3-subgroup of `B`
(`|B|₃ = |Fi23|₃ = 3^13`), so every 3-element of `B` is a commutator, given Ore for `Fi23`. -/
theorem B_three_elements
    (hFi23 : commutatorSet CFSG.Blueprint.NativeSporadic.Fi23 = Set.univ) :
    ∀ (k : ℕ) (g : CFSG.Blueprint.NativeSporadic.B), orderOf g = 3 ^ k →
      g ∈ commutatorSet CFSG.Blueprint.NativeSporadic.B :=
  three_generic fi23ToB fi23ToB_injective CFSG.Sporadic.Fi23.card_Fi23
    CFSG.Monster.B.pinned_B_explicit_native_isomorphism_simplicity_and_order.2.2.2.2 hFi23

end CFSG.LeanEval.Ore.BSylow
