module

public import LeanEval.Ore.Sporadic.BD.Inputs
public import LeanEval.Ore.Sporadic.B.P5A.Hodd5AWords2
public import LeanEval.Ore.Sporadic.B.P5A.OuterAll
public import LeanEval.Ore.Sporadic.B.P5A.HS2U1
public import LeanEval.Ore.Sporadic.B.P5A.Pinned
public import LeanEval.Ore.Sporadic.B.P5AQ.Conj
public import LeanEval.Ore.Sporadic.B.P5AR.Conj

/-!
# Baby Monster `hodd5A`: the residual B-side facts

Matrix checks in the 4370-dimensional GF(2) model of `B` (certificate layout as in `B/Slp31`,
`B/Slp17`: `Prog`, `Data*`, `Check*` with `#bm_mul4`, `Regs`, `Fact`).
-/

public section

namespace CFSG.LeanEval.Ore.BD

open CFSG.Blueprint CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.RankThree.Native
  CFSG.LeanEval.Ore.P5A CFSG.HardMathSupport.Dickson.I271

/-- **B-side conjugation identity (A).** `q0B · hsAFive · q0B⁻¹` equals the word `w1Letters`
evaluated in `hsAFive, hsBFive` (both elements of `E = HS ≤ C_B(sFiveA)`). Matrix check. -/
theorem q0B_conj_hsAFive :
    q0B * hsAFive * q0B⁻¹ = evalW hsAFive hsBFive 1 w1Letters :=
  CFSG.LeanEval.Ore.P5AR.q0B_conj_hsAFive'

/-- **B-side conjugation identity (B).** As `q0B_conj_hsAFive`, for `hsBFive` and `w2Letters`. -/
theorem q0B_conj_hsBFive :
    q0B * hsBFive * q0B⁻¹ = evalW hsAFive hsBFive 1 w2Letters :=
  CFSG.LeanEval.Ore.P5AQ.q0B_conj_hsBFive'

/-- **Outer witnesses.** Given the cover `HS2Cover` (proved in `BD/Hodd5A`), every outer, non-2B-rooted
element `sFiveA^a * rep_i^n` of `5 × HS:2` (reps = `evalW hsAFive hsBFive q0B (vWords k) ^ liftExp k`)
with `sFiveA` in its power group and order prime to 3 is a commutator in `B`.  Reduced
(`P5A.P5A_outer_wit2_of_base`) to the 38 base witnesses `outer_wit_<k>_<n>` (files `B/P5A/OuterW<k>`). -/
theorem P5A_outer_wit2_vWords :
    HS2Cover (fun k => (evalW hsAFive hsBFive q0B ((vWords.getD k []))) ^ liftExp k) →
    H_P5A_outer_wit2 (fun k => (evalW hsAFive hsBFive q0B ((vWords.getD k []))) ^ liftExp k)
      Sporadic.Local.BA.zB := fun hcov =>
  P5A_outer_wit2_of_base hcov _ outerWit_all

end CFSG.LeanEval.Ore.BD
