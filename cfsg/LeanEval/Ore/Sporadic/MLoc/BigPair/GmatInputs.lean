module

public import LeanEval.Ore.Sporadic.MLoc.BigPair.Final13
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Words41
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Words29
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Words59
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Words71
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Facts2
public import LeanEval.Ore.Sporadic.MLoc.ExclPrimes

/-!
# `HBigPair13` for the Monster `Gmat`, from named residual inputs

Proved here: the words for 29, 41, 59, 71 (`Words*`), `F2` for 29, 41?, 59, 71 (`Facts2`), the
square-freeness facts.  Named inputs: `w17`, `w23`, `w41F` (a 41-word whose multiplier order is a
multiple of 5), `F11` (13, 17, 29, 59), `F5` (13, 23), `G19Inputs Gmat`, the 31/47 lemma, and the
pairs `(13,17)`, `(13,29)`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.BigPair

open CFSG.Monster.Generated (Gmat)
open CFSG.Open

theorem orderOf_two_71 : orderOf ((2 : ℕ) : ZMod 71) = 35 := by
  rw [orderOf_eq_iff (by norm_num)]; refine ⟨by decide, ?_⟩; decide

theorem not_dvd_pow_four_Gmat : ¬ 13 ^ 4 ∣ Nat.card Gmat := by
  rw [CFSG.YGroups.Y443.natCard_Gmat_eq_monsterOrder]
  norm_num [monsterOrder]

/-- everything except the named residual inputs -/
theorem bp13inputs_Gmat
    (w17 : HasNormWordDvd Gmat 17 16) (w23 : HasNormWordDvd Gmat 23 11)
    (w41F : HasNormWordDvd Gmat 41 5)
    (f2_41 : NoOrderCommute Gmat 2 41)
    (f11_13 : NoOrderCommute Gmat 11 13) (f11_17 : NoOrderCommute Gmat 11 17)
    (f11_29 : NoOrderCommute Gmat 11 29) (f11_59 : NoOrderCommute Gmat 11 59)
    (f5_13 : NoOrderCommute Gmat 5 13) (f5_23 : NoOrderCommute Gmat 5 23)
    (g19 : G19Inputs Gmat)
    (h3147 : ∀ g : Gmat, ∀ p ∈ ({31, 47} : Finset ℕ), ∀ q ∈ bigPrimes13', p ∣ orderOf g →
      q ∣ orderOf g → p = q)
    (h13_17 : ∀ g : Gmat, 13 ∣ orderOf g → 17 ∣ orderOf g → False)
    (h13_29 : ∀ g : Gmat, 13 ∣ orderOf g → 29 ∣ orderOf g → False) :
    BP13Inputs Gmat := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  exact
  { nd := fun p hp => sq_not_dvd_Gmat hp
    nd13 := not_dvd_pow_four_Gmat
    w17 := w17, w23 := w23
    w29 := (hasNormWord_of ny29 orderOf_twelve_29).toDvd (by norm_num)
    w41 := (hasNormWord_of ny41 orderOf_three_41).toDvd (by norm_num)
    w41' := w41F
    w59 := (hasNormWord_of ny59 orderOf_three_59).toDvd (by norm_num)
    w71 := ⟨35, by norm_num, by norm_num, hasNormWord_of ny71 orderOf_two_71⟩
    f2_29 := noInvolCommute_Gmat_29, f2_41 := f2_41
    f2_59 := noInvolCommute_Gmat_59, f2_71 := noInvolCommute_Gmat_71
    f11_13 := f11_13, f11_17 := f11_17, f11_29 := f11_29, f11_59 := f11_59
    f5_13 := f5_13, f5_23 := f5_23, g19 := g19, h3147 := h3147
    h13_17 := h13_17, h13_29 := h13_29 }

/-- **`HBigPair13`** for `Gmat`, modulo the named inputs of `bp13inputs_Gmat` -/
theorem bigpair13_Gmat (I : BP13Inputs Gmat) (g : Gmat) :
    ∀ p ∈ bigPrimes13', ∀ q ∈ bigPrimes13', p ∣ orderOf g → q ∣ orderOf g → p = q :=
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  bigpair13_core I g

end CFSG.LeanEval.Ore.M.BigPair
