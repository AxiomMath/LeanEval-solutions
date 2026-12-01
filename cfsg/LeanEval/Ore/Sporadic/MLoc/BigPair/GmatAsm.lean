module

public import LeanEval.Ore.Sporadic.MLoc.BigPair.GmatInputs
public import LeanEval.Ore.Sporadic.MLoc.Excl13.X13
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Words23
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Words17
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Words41F
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Facts11
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Facts5
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Cent5B
public import LeanEval.Ore.Sporadic.MLoc.BigPair.G19Gmat
public import LeanEval.Ore.Sporadic.MLoc.BigPair.P13_17
public import LeanEval.Ore.Sporadic.MLoc.BigPair.P13_29
public import LeanEval.Ore.Sporadic.MLoc.BigPair.H3147
public import LeanEval.Ore.Sporadic.MLoc.BigPair.NoComm7_29
public import LeanEval.Ore.Sporadic.MLoc.BigPair.U3Cent29

/-!
# `HBigPair13` from the genuinely missing inputs

Discharged here: `w23` (`Words23`), `w41F` (`Words41F`, `3`... multiplier `6` of order `40`),
`f2_41` (`Facts2`), `f11_*` (`Facts11`), `f5_13`, `f5_23` (from `cent5BDvd`),
`w17` (`Words17`, modulo the sorried `ny17`), `h13_17` (`P13_17`).
`h13_29` (`P13_29`, modulo `noOrderCommute_Gmat_7_29`, `exists_u3_cent29`).
`h3147` is `h3147_Gmat` (`H3147`: normaliser pairs lifted from `B`; `bigpair_31_47`).
`G19Inputs Gmat` is `g19Inputs_Gmat`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.BigPair

open CFSG.Monster.Generated (Gmat)

theorem orderOf_six_41 : orderOf ((6 : ℕ) : ZMod 41) = 40 := by
  rw [orderOf_eq_iff (by norm_num)]; refine ⟨by decide, ?_⟩; decide

/-- **`(13,29)`** for the Monster, modulo `noOrderCommute_Gmat_7_29`, `exists_u3_cent29` and the inputs of the
other pairs (`ny17`). -/
theorem h13_29_Gmat :
    ∀ g : Gmat, 13 ∣ orderOf g → 29 ∣ orderOf g → False := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have hM : Nat.card Gmat = 2 ^ 46 * 3 ^ 20 * 5 ^ 9 * 7 ^ 6 * 11 ^ 2 * 13 ^ 3 * 17 * 19 * 23 *
      29 * 31 * 41 * 47 * 59 * 71 := by
    rw [CFSG.YGroups.Y443.natCard_Gmat_eq_monsterOrder]; norm_num [CFSG.Open.monsterOrder]
  refine h13_29_of hM ?_ noInvolCommute_Gmat_29
    (fun t z ht hz => not_commute_five cent5BDvd (Or.inr (Or.inr rfl)) ht hz)
    noOrderCommute_Gmat_7_29
    (noOrderCommute_eleven (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) exists_u3_cent29
  intro r hr g hrg h29
  exact pairs29_of (fun p hp => sq_not_dvd_Gmat hp) hasNormWordDvd_Gmat_17
    ((hasNormWord_of ny23 orderOf_twelve_23).toDvd (by norm_num))
    ((hasNormWord_of ny29 orderOf_twelve_29).toDvd (by norm_num))
    ((hasNormWord_of ny41 orderOf_three_41).toDvd (by norm_num))
    ((hasNormWord_of ny59 orderOf_three_59).toDvd (by norm_num))
    ⟨35, by norm_num, by norm_num, hasNormWord_of ny71 orderOf_two_71⟩
    noInvolCommute_Gmat_29 noInvolCommute_Gmat_59 noInvolCommute_Gmat_71
    (noOrderCommute_eleven (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) g19Inputs_Gmat h3147_Gmat hr hrg h29

/-- **`HBigPair13`** for the Monster, modulo the genuinely missing inputs. -/
theorem hBigPair13_of :
    CFSG.LeanEval.Ore.M.HBigPair13 := by
  have I := bp13inputs_Gmat hasNormWordDvd_Gmat_17
    ((hasNormWord_of ny23 orderOf_twelve_23).toDvd (by norm_num))
    ⟨40, by norm_num, by norm_num, hasNormWord_of ny41F orderOf_six_41⟩
    noInvolCommute_Gmat_41
    (noOrderCommute_eleven (Or.inl rfl)) (noOrderCommute_eleven (Or.inr (Or.inl rfl)))
    (noOrderCommute_eleven (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    (noOrderCommute_eleven (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    (fun t z ht hz => not_commute_five cent5BDvd (Or.inl rfl) ht hz)
    (fun t z ht hz => not_commute_five cent5BDvd (Or.inr (Or.inl rfl)) ht hz)
    g19Inputs_Gmat h3147_Gmat h13_17_Gmat h13_29_Gmat
  exact fun g p hp q hq => bigpair13_Gmat I g p hp q hq

end CFSG.LeanEval.Ore.M.BigPair
