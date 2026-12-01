module

public import LeanEval.Ore.Sporadic.M3B.WordBridge.Pairs

/-!
# `cover_nonfree`, splitting for type `(6,0)`: the native words

`Lh` is the native word of an element `h ∈ H0` with `ρ h = (A C A D c a D)²` (letters in the
generators `a = ρ b₂, c = ρ b₁², d = ρ(b₁ b₂ b₁⁻¹)`) corrected by an element of `Q`; `Lz` is the native word of
`zH0 = Qz · b₂³³`.  Certificates: `Lz h = h Lz` and `h³ = 1` in the Monster (found with `mmgroup`).
-/

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.M3B.Split

open CFSG.KC.KDenseP.Norton CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Monster.AxisCount CFSG.YGroups.Y443 CFSG.YGroups.Y443Native
open CFSG.Applications.LeanEval.Ore.Sporadic.M3B.WordBridge

/-- native word of the token `t`: `0 a, 1 a⁻¹, 2 c, 3 c⁻¹, 4 d, 5 d⁻¹, 6+i q_i`. -/
@[expose] def tokN : ℕ → List Native.Gen
  | 0 => ntbB2
  | 1 => ntbB2i
  | 2 => ntbB1 ++ ntbB1
  | 3 => ntbB1i ++ ntbB1i
  | 4 => ntbB1i ++ ntbB2 ++ ntbB1
  | 5 => ntbB1i ++ ntbB2i ++ ntbB1
  | 6 => ntbQ0 | 7 => ntbQ1 | 8 => ntbQ2 | 9 => ntbQ3 | 10 => ntbQ4 | 11 => ntbQ5
  | 12 => ntbQ6 | 13 => ntbQ7 | 14 => ntbQ8 | 15 => ntbQ9 | 16 => ntbQ10 | 17 => ntbQ11
  | _ => []

/-- the native word of the product of the tokens (in order). -/
@[expose] def natW (T : List ℕ) : List Native.Gen := T.reverse.flatMap tokN

/-- the tokens of `h`. -/
@[expose] def hT : List ℕ := [1, 3, 1, 5, 2, 0, 5, 1, 3, 1, 5, 2, 0, 5, 15, 15, 14, 13, 13, 12, 10, 8, 8, 7, 7, 6]

@[expose] def Lh : List Native.Gen := natW hT

/-- exponents of the `q_i` in `zH0` -/
@[expose] def zv : List ℕ := [0, 1, 2, 0, 1, 2, 0, 0, 0, 0, 0, 0]

@[expose] def powN (k : ℕ) (w : List Native.Gen) : List Native.Gen := (List.replicate k w).flatten

@[expose] def Lz : List Native.Gen :=
  powN 33 ntbB2 ++ (List.range 12).flatMap (fun i => powN (zv.getD i 0) (tokN (6 + i))) ++ powN 2 ntbW

/-- Word equation `Lz · Lh = Lh · Lz`: `h` commutes with `zH0` (checked by `agreeAll` in
`Split/MA`). -/
@[expose] def eqsA : Prs := [(Lz ++ Lh, Lh ++ Lz)]
/-- Word equation `Lh³ = 1` (checked by `agreeAll` in `Split/MB`). -/
@[expose] def eqsB : Prs := [(Lh ++ Lh ++ Lh, ([] : List Native.Gen))]

end CFSG.Applications.LeanEval.Ore.Sporadic.M3B.Split
