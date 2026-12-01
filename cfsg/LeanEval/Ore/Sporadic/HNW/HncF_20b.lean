module

public import LeanEval.Ore.Sporadic.HNW.Hnc5

/-!
# HN: the mixed-centraliser cross pairs `10x`/`20x`, separated by their fixed points on `Ω₂`

`Fix_{Ω₂}(r)`: `10a: 26`, `10c: 10`, `10d, 10e: 0`, `10g, 10h: 5`, `20a, 20b: 6`, `20d, 20e: 0`
(`FixKit.fixOKP` kernel checks, 1 539 000 lanes).  Conjugate elements have equally many fixed points
(`Hnc5.hnc_fix`).
-/

public section

namespace CFSG.LeanEval.Ore.HNW

open CFSG.Sporadic.HNSchreier CFSG.LeanEval.Ore.HNCls CFSG.LeanEval.Ore.HND

@[expose] def rep20bw : List ℕ := [3, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 3, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 3, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0]

theorem repW_20b : repW ⟨39, by decide⟩ = rep20bw := by decide +kernel

theorem fix_ok_20b : FixKit.fixOKP 21 1539000 HN5b.LL 4 rep20bw 6 = true := by decide +kernel

theorem fix_20b : Nat.card {x : Fin 1539000 // HN5b.ev rep20bw • x = x} = 6 := by
  have := FixKit.fixOKP_sound (k := 21) (n := 1539000) (m := 4) (by norm_num) FixKit.popOK_K21
    HN5b.sigL HN5b.LL HN5b.hL fix_ok_20b
  simpa [HN5b.prod_sigL] using this

end CFSG.LeanEval.Ore.HNW
