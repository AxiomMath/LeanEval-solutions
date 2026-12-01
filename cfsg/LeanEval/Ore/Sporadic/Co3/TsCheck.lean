module

public import LeanEval.Ore.Sporadic.Co3.GensCodes
public import LeanEval.Ore.Sporadic.Co3.TsLit

/-! # Co₃: transversal consistency checks

Defines the boolean check `tsOK i N` that the level-`i` transversal data of the Co₃ stabiliser chain are consistent, and verifies it for all seven levels by `decide +kernel`.
-/

public section

namespace CFSG.LeanEval.Ore.Co3S

open CFSG.LeanEval.Ore.Sporadic

/-- Level `i` transversal data are consistent: the stored codes are those of the words, the two
codes are mutually inverse, the element fixes the first `i` base points, and the images of the
`i`-th base point are distinct, `N` in number. -/
@[expose] noncomputable def tsOK (i N : Nat) : Bool :=
  let ws := TsWords i
  let ts := TsLit i
  decide (ws.length = ts.length) && decide (ts.length = N) &&
  (ws.zip ts).all (fun p =>
    ev9 p.1 == p.2.1 && ev9 (invW p.1) == p.2.2 &&
    mc p.2.1 p.2.2 == idC && (List.range i).all fun j => dg p.2.1 j == j) &&
  decide ((ts.map fun p => dg p.1 i).Nodup)

theorem tsOK0 : tsOK 0 276 = true := by
  set_option maxRecDepth 100000 in
  decide +kernel

theorem tsOK1 : tsOK 1 275 = true := by
  set_option maxRecDepth 100000 in
  decide +kernel

theorem tsOK2 : tsOK 2 112 = true := by
  set_option maxRecDepth 100000 in
  decide +kernel

theorem tsOK3 : tsOK 3 81 = true := by
  set_option maxRecDepth 100000 in
  decide +kernel

theorem tsOK4 : tsOK 4 20 = true := by
  set_option maxRecDepth 100000 in
  decide +kernel

theorem tsOK5 : tsOK 5 18 = true := by
  set_option maxRecDepth 100000 in
  decide +kernel

theorem tsOK6 : tsOK 6 2 = true := by
  set_option maxRecDepth 100000 in
  decide +kernel

end CFSG.LeanEval.Ore.Co3S
