module

public import LeanEval.Ore.Sporadic.HNW.Chunk
public import LeanEval.Ore.Sporadic.HNW.Wit4

/-!
# HN: kernel-checked conjugation `y r y⁻¹ = t` of two words (the second through the chunk table)
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.HNW

open CFSG.Sporadic.HNSchreier CFSG.Sporadic.LySchreier CFSG.LeanEval.Ore CFSG.KD.OrdHN

theorem conj_of_check {R Rep Y : Nat} {r t y : JH} (hR : PR R r) (hT : PR Rep t) (hY : PR Y y)
    (h : Nat.beq (mul Y R) (mul Rep Y) = true) : y * r * y⁻¹ = t := by
  have e := Nat.eq_of_beq_eq_true h
  have h1 := hY.mul hR
  have h2 := hT.mul hY
  rw [e] at h1
  have h3 : y * r = t * y := PR.unique h1 h2
  rw [h3]; group

end CFSG.LeanEval.Ore.HNW
