module

public import LeanEval.Ore.Lie.TwistedE6.G.Sl3Cov9

/-!
# `SL₃(F₉)` cover: the two shape families, the sources, and the chunk checks

Sources (`α = ofN 3`, `α² = α + 1`): `cA = comp(0, 1+α)`, `cB = comp(0, α)`, `comp(t,m) = [[0,0,1],[1,0,-m],[0,1,t]]`;
`eOf c = W θ(c)ᵀ W` with `W = [[0,0,1],[0,-1,0],[1,0,0]]`, `θ x = x³`.
-/

public section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open M3

namespace GF9
@[expose] def cube (x : GF9) : GF9 := x * x * x
end GF9

@[expose] def compM (t m : GF9) : M3 GF9 := ⟨0, 0, 1, 1, 0, -m, 0, 1, t⟩

@[expose] def cA : M3 GF9 := compM 0 (1 + GF9.ofN 3)
@[expose] def cB : M3 GF9 := compM 0 (GF9.ofN 3)

@[expose] def Wg : M3 GF9 := ⟨0, 0, 1, 0, -1, 0, 1, 0, 0⟩

/-- `θ(c)ᵀ` -/
@[expose] def cubeT (c : M3 GF9) : M3 GF9 :=
  ⟨c.a00.cube, c.a10.cube, c.a20.cube, c.a01.cube, c.a11.cube, c.a21.cube,
    c.a02.cube, c.a12.cube, c.a22.cube⟩

@[expose] def eOf (c : M3 GF9) : M3 GF9 := mul3 Wg (mul3 (cubeT c) Wg)

@[expose] def shape3 (z s t : GF9) : M3 GF9 := ⟨0, 0, z⁻¹, 1, 0, s, 0, z, t⟩
@[expose] def shape2 (x y u s t : GF9) : M3 GF9 := ⟨0, x, u, 1, y, s, 0, 0, t⟩

/-- family 3 (`z = ofN (a+1)`): codes indexed by `s * 9 + t` -/
@[expose] def chunk3 (c e Ke : M3 GF9) (a : ℕ) (codes : List ℕ) : Bool :=
  (List.range 9).all fun s => (List.range 9).all fun t =>
    chk c e Ke (shape3 (GF9.ofN (a + 1)) (GF9.ofN s) (GF9.ofN t)) (codes.getD (s * 9 + t) 0)

/-- family 2 (`x = ofN (a+1)`, `t = -x⁻¹`): codes indexed by `(y * 9 + u) * 9 + s` -/
@[expose] def chunk2 (c e Ke : M3 GF9) (a : ℕ) (codes : List ℕ) : Bool :=
  (List.range 9).all fun y => (List.range 9).all fun u => (List.range 9).all fun s =>
    chk c e Ke (shape2 (GF9.ofN (a + 1)) (GF9.ofN y) (GF9.ofN u) (GF9.ofN s)
      (-(GF9.ofN (a + 1))⁻¹)) (codes.getD ((y * 9 + u) * 9 + s) 0)

end CFSG.LeanEval.Ore.TwistedE6Core
