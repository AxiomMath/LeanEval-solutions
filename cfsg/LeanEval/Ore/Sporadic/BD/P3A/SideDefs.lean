module

public import LeanEval.Ore.Sporadic.BD.P3A.Side
public import LeanEval.Ore.Sporadic.Local.BA.ZB

/-!
# P3A: the B-side fact bundles `KernelFacts`, `TauFacts`

Definitions only; the instances for `s0 = regS 37`, `C = regS 110`, `D = regS 161`, `z0 = regS 1125`
are proved piecewise in `SideRel`, `SideTree`, `SideZ0`, `SideTau` and assembled in `SideMissing`.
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

/-- the facts obtained from the `B/P3A` kernel certificates (`P3A_witnesses`, `P3A_16b`,
`GRF.relBlocks_hold`, `GUF.conj_u3/u4`, `GG0F.bB_eq`, `GT*F.reg_q_*`, plus `s0^3 = 1`, `s0 ≠ 1`,
`C ≠ 1`, `[C,s0] = [D,s0] = 1`). -/
@[expose] def KernelFacts (s0 C D z0 : NativeSporadic.B) : Prop :=
  s0 ^ 3 = 1 ∧ s0 ≠ 1 ∧ C ≠ 1 ∧ C * s0 = s0 * C ∧ D * s0 = s0 * D ∧
    (∀ r ∈ (TauCeti.Sporadic.fi22Presentation).relatorLetters,
      wordProd (img2 C (wordProd (img2 C D) Bw)) r = 1) ∧
    C * C * C⁻¹ = wordProd (img2 C (wordProd (img2 C D) Bw)) [(0, true)] ∧
    C * wordProd (img2 C D) Bw * C⁻¹ =
      wordProd (img2 C (wordProd (img2 C D) Bw)) [(0, true), (1, true), (0, true)] ∧
    D * C * D⁻¹ = wordProd (img2 C (wordProd (img2 C D) Bw)) u3w ∧
    D * wordProd (img2 C D) Bw * D⁻¹ = wordProd (img2 C (wordProd (img2 C D) Bw)) u4w ∧
    (∀ i : Fin 18, ∃ a w : NativeSporadic.B,
      ⁅a, w⁆ = s0 * treeQ C D (treeSpecs.getD (i.castSucc : Fin 19) dTree)) ∧
    ∃ y : NativeSporadic.B,
      y * (treeQ C D (treeSpecs.getD (Fin.last 18 : Fin 19) dTree)) ^ 8 * y⁻¹ = z0

/-- the involution `τ` (`GTAU`, `ID*` identities): 2A, inverting `s0`, centralising `C`, `D` -/
@[expose] def TauFacts (s0 C D τ : NativeSporadic.B) : Prop :=
  τ * τ = 1 ∧ IsConj τ alphaB ∧ τ * s0 * τ⁻¹ = s0⁻¹ ∧ C * τ = τ * C ∧ D * τ = τ * D


/-- the Fi22-presentation part of `KernelFacts`: the relators hold on the images of `C`, `D`, and
the four conjugation identities (`GRF.relBlocks_hold`, `GUF.conj_u3/u4`, `GG0F.bB_eq`). -/
@[expose] def RelFacts (C D : NativeSporadic.B) : Prop :=
    (∀ r ∈ (TauCeti.Sporadic.fi22Presentation).relatorLetters,
      wordProd (img2 C (wordProd (img2 C D) Bw)) r = 1) ∧
    C * C * C⁻¹ = wordProd (img2 C (wordProd (img2 C D) Bw)) [(0, true)] ∧
    C * wordProd (img2 C D) Bw * C⁻¹ =
      wordProd (img2 C (wordProd (img2 C D) Bw)) [(0, true), (1, true), (0, true)] ∧
    D * C * D⁻¹ = wordProd (img2 C (wordProd (img2 C D) Bw)) u3w ∧
    D * wordProd (img2 C D) Bw * D⁻¹ = wordProd (img2 C (wordProd (img2 C D) Bw)) u4w

/-- the 18 tree witnesses of `KernelFacts` (`P3A_witnesses`, `P3A_16b`). -/
@[expose] def TreeFacts (s0 C D : NativeSporadic.B) : Prop :=
  ∀ i : Fin 18, ∃ a w : NativeSporadic.B,
      ⁅a, w⁆ = s0 * treeQ C D (treeSpecs.getD (i.castSucc : Fin 19) dTree)

/-- the last tree element: its 8th power is conjugate to `z0` (`GT*F.reg_q_*`). -/
@[expose] def Z0Facts (C D z0 : NativeSporadic.B) : Prop :=
  ∃ y : NativeSporadic.B,
      y * (treeQ C D (treeSpecs.getD (Fin.last 18 : Fin 19) dTree)) ^ 8 * y⁻¹ = z0

theorem kernelFacts_of {s0 C D z0 : NativeSporadic.B}
    (h0 : s0 ^ 3 = 1 ∧ s0 ≠ 1 ∧ C ≠ 1 ∧ C * s0 = s0 * C ∧ D * s0 = s0 * D)
    (hR : RelFacts C D) (hT : TreeFacts s0 C D) (hZ : Z0Facts C D z0) :
    KernelFacts s0 C D z0 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h0
  obtain ⟨r1, r2, r3, r4, r5⟩ := hR
  exact ⟨a1, a2, a3, a4, a5, r1, r2, r3, r4, r5, hT, hZ⟩

end CFSG.HardMathSupport.Dickson.I271
