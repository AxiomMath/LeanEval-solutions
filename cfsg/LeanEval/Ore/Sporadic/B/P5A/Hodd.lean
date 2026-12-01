module

public import LeanEval.Ore.Sporadic.B.P5A.GlueInner
public import LeanEval.Ore.Sporadic.B.P5A.HoddGen
public import LeanEval.Ore.Sporadic.B.P5A.HS2Cover
public import LeanEval.Ore.Sporadic.Local.Cover

/-!
# P5A: assembly of `hodd5A`

Modulo the named inputs
* `hcov : HS2Cover reps` (the outer-coset cover of `C(sFiveA)`; cb375a49),
* `hwit` (`H_P5A_outer_wit`): commutator witnesses in `B` for `sFiveA ^ a * reps i ^ n`,
* `hnorm` (`H_P5A_norm_wit`): a normaliser element `n` of `⟨sFiveA⟩` centralising `E`,
every `g ∈ C(sFiveA)` with `sFiveA ∈ ⟨g⟩`, `3 ∤ o(g)` is a commutator in `B`.
-/

public section

namespace CFSG.LeanEval.Ore.P5A

open CFSG.Blueprint CFSG.HardMathSupport.Timmesfeld.SporadicBalance
open scoped commutatorElement

/-- Elements of `KFiveA` are `sFiveA ^ i * k` with `k ∈ E`. -/
theorem KFiveA_decomp {g : NativeSporadic.B} (hg : g ∈ KFiveA) :
    ∃ (i : ℕ) (k : NativeSporadic.B), k ∈ EFiveA ∧ g = sFiveA ^ i * k := by
  haveI : Finite NativeSporadic.B :=
    Nat.finite_of_card_ne_zero (by rw [CFSG.RankThree.OddKernel.card_B_eq]; norm_num)
  exact decomp_zpowers_sup (G := NativeSporadic.B) sFiveA EFiveA
    (fun k hk => (Subgroup.mem_centralizer_iff.mp (EFiveA_le hk)) sFiveA rfl) hg

end CFSG.LeanEval.Ore.P5A
