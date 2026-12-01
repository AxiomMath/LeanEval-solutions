module

public import LeanEval.Ore.Basic
public import CFSG.Monster.Generated.FiniteSimple
public import CFSG.Open.MonsterDefs
public import CFSG.Blueprint.NativeSporadic
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterTwoA
public import CFSG.LocalAnalysis.AGLEmbedding.Norton.MON5_7.WordCheck
public import CFSG.LocalAnalysis.AGLEmbedding.Norton.MON5_7.SevenRank
public import CFSG.LocalAnalysis.AGLEmbedding.Norton.Gen11.Data

/-!
# `ore_sporadic_M`: shared vocabulary for the local pieces

Everything is in `Gmat` (a subgroup of `SpaceB ≃ₗ[ℚ] SpaceB`).
* `t3A t3C t5A t7A t11`: the five classes of prime order whose full centraliser is handled.
* `NoInvol g`, `GoodRoot g`: the case split of the "involution first" cover.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Blueprint CFSG.Open

/-- 3A: inverted by a 2A-involution `α` with `C(α) ∩ C(t) ≅ Fi23`. -/
@[expose] def Is3A (t : Gmat) : Prop :=
  orderOf t = 3 ∧ ∃ α : Gmat, orderOf α = 2 ∧
    Nat.card ↥(Subgroup.centralizer ({α} : Set Gmat)) = 2 * monsterBabyOrder ∧
    α * t * α⁻¹ = t⁻¹ ∧
    Nonempty (↥(Subgroup.centralizer ({α} : Set Gmat) ⊓ Subgroup.centralizer ({t} : Set Gmat)) ≃*
      NativeSporadic.Fi23)

/-- 3C: inverted by a 2A-involution `α` with `C(α) ∩ C(t) ≅ Th`. -/
@[expose] def Is3C (t : Gmat) : Prop :=
  orderOf t = 3 ∧ ∃ α : Gmat, orderOf α = 2 ∧
    Nat.card ↥(Subgroup.centralizer ({α} : Set Gmat)) = 2 * monsterBabyOrder ∧
    α * t * α⁻¹ = t⁻¹ ∧
    Nonempty (↥(Subgroup.centralizer ({α} : Set Gmat) ⊓ Subgroup.centralizer ({t} : Set Gmat)) ≃*
      NativeSporadic.Th)

/-- 5A: order 5 and inverted by a 2A-involution. -/
@[expose] def Is5A (t : Gmat) : Prop :=
  orderOf t = 5 ∧ CFSG.HardMathSupport.Timmesfeld.SporadicBalance.InvertedByTwoA t

open Classical in
/-- some element satisfying `P` (or `1`) -/
@[expose] noncomputable def pick (P : Gmat → Prop) : Gmat :=
  if h : ∃ t, P t then h.choose else 1

theorem pick_spec {P : Gmat → Prop} (h : ∃ t, P t) : P (pick P) := by
  classical
  unfold pick; rw [dif_pos h]; exact h.choose_spec

/-- class representatives, chosen by their defining property (see `Inputs.lean` for existence). -/
@[expose] noncomputable def t3A : Gmat := pick Is3A
@[expose] noncomputable def t3C : Gmat := pick Is3C
@[expose] noncomputable def t5A : Gmat := pick Is5A
/-- 7A and 11: the corpus words (`dG` has order 7, `gw gen11W0` order 11) -/
@[expose] noncomputable def t7A : Gmat := CFSG.AGLEmbedding.Norton.MON5_7.dG
@[expose] noncomputable def t11 : Gmat :=
  CFSG.AGLEmbedding.Norton.MON5_7.gw CFSG.AGLEmbedding.Norton.Gen11.gen11W0

/-- `Hmat = C(2B)`, as a subgroup of `Gmat`; it contains a Sylow 2-subgroup. -/
@[expose] noncomputable def HmatG : Subgroup Gmat := Hmat.subgroupOf Gmat

/-- no involution of `Gmat` commutes with `g` (equivalently `|C(g)|` is odd) -/
@[expose] def NoInvol (g : Gmat) : Prop := ∀ w : Gmat, orderOf w = 2 → w * g ≠ g * w

/-- some non-trivial power of `g` is conjugate to `t3A`, `t3C`, `t5A`, `t7A` or `t11` -/
@[expose] def GoodRoot (g : Gmat) : Prop :=
  ∃ t ∈ Subgroup.zpowers g, t ≠ 1 ∧
    (IsConj t3A t ∨ IsConj t3C t ∨ IsConj t5A t ∨ IsConj t7A t ∨ IsConj t11 t)

end CFSG.LeanEval.Ore.M
