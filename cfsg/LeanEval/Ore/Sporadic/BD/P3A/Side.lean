module

public import LeanEval.Ore.Sporadic.BD.P3A.Final
public import LeanEval.Ore.Sporadic.BD.P3A.PinData
public import LeanEval.Ore.Sporadic.BD.P3A.PermFacts
public import LeanEval.Ore.Sporadic.BD.P3A.BSide
public import LeanEval.Ore.Sporadic.BD.P3A.Struct

/-!
# P3A: `P3AOuterR` from the B-side facts

`P3ABSide z` collects everything about matrices of `B` that is needed (SlpGen identities, 9ea295d6 /
54e3e89f): a 3A element `s0` inverted by a 2A involution `τ` (`τ` conjugate to `alphaB`), the elements
`C`, `D` of `Q = C(s0) ∩ C(τ)`, `b = Bw(C,D)`, the Fi22 relators on `(C, b)`, four conjugation identities
and the commutator witnesses `⁅a, w⁆ = s0 · treeWs[i](C,D)` for the 18 classes and `y q₁₆⁸ y⁻¹ = z` for 16b.
-/

public section

namespace CFSG.HardMathSupport.Dickson.I271

open CFSG.Monster.B CFSG.Monster.B.TwoA CFSG.Monster.B.TwoA.Amalgam CFSG.Monster.B.Fischer
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen
  CFSG.LeanEval.Ore.P3A CFSG.LeanEval.Ore.Fi22S CFSG.Blueprint CFSG.Monster.Existence
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSeven

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

attribute [local instance] commutatorElement

/-- The B-side input of P3A. `Bw`, `u3w`, `u4w`, `treeSpecs` (with `treeQ`) are the word data of `PermData.lean`/`Struct.lean`. -/
@[expose] def P3ABSide (z : NativeSporadic.B) : Prop :=
  ∃ s0 τ C D : NativeSporadic.B,
    s0 ^ 3 = 1 ∧ s0 ≠ 1 ∧ τ * τ = 1 ∧ IsConj τ alphaB ∧ τ * s0 * τ⁻¹ = s0⁻¹ ∧
    (∀ X ∈ [C, D, wordProd (img2 C D) Bw], X * s0 = s0 * X ∧ X * τ = τ * X) ∧
    (∀ r ∈ (TauCeti.Sporadic.fi22Presentation).relatorLetters,
      wordProd (img2 C (wordProd (img2 C D) Bw)) r = 1) ∧
    C ≠ 1 ∧
    C * C * C⁻¹ = wordProd (img2 C (wordProd (img2 C D) Bw)) [(0, true)] ∧
    C * wordProd (img2 C D) Bw * C⁻¹ =
      wordProd (img2 C (wordProd (img2 C D) Bw)) [(0, true), (1, true), (0, true)] ∧
    D * C * D⁻¹ = wordProd (img2 C (wordProd (img2 C D) Bw)) u3w ∧
    D * wordProd (img2 C D) Bw * D⁻¹ = wordProd (img2 C (wordProd (img2 C D) Bw)) u4w ∧
    (∀ i : Fin 18, ∃ a w : NativeSporadic.B,
      ⁅a, w⁆ = s0 * treeQ C D (treeSpecs.getD (i.castSucc : Fin 19) dTree)) ∧
    ∃ y : NativeSporadic.B,
      y * (treeQ C D (treeSpecs.getD (Fin.last 18 : Fin 19) dTree)) ^ 8 * y⁻¹ = z

end CFSG.HardMathSupport.Dickson.I271
