module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import CFSG.Monster.B.Fischer.Fi22Model

/-!
# Fi22:2: from a centraliser bound in `fi22P` to one in `fi22R`

`fi22P` has index 2 in `fi22R`, so `|C_R(x)| ≤ 2 |C_P(x)|`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi22S

open CFSG.Monster.B.Fischer

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem card_quot_fi22R : Nat.card (↥fi22R ⧸ fi22P.subgroupOf fi22R) = 2 := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (fi22P.subgroupOf fi22R)
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe fi22P_le_R).toEquiv, card_fi22R,
    card_fi22P] at h
  have h' : 2 * 64561751654400 =
      Nat.card (↥fi22R ⧸ fi22P.subgroupOf fi22R) * 64561751654400 := by
    rw [← h]
  exact (Nat.eq_of_mul_eq_mul_right (by norm_num) h').symm

theorem cent_le_fi22R (x : ↥fi22R) {B : ℕ}
    (h : Nat.card {h : fi22P // h.1 * x.1 = x.1 * h.1} ≤ B) :
    Nat.card (Subgroup.centralizer ({x} : Set ↥fi22R)) ≤ 2 * B := by
  set C := Subgroup.centralizer ({x} : Set ↥fi22R) with hC
  haveI : (fi22P.subgroupOf fi22R).Normal := fi22R_semidirect.1
  let φ : C →* ↥fi22R ⧸ fi22P.subgroupOf fi22R :=
    (QuotientGroup.mk' (fi22P.subgroupOf fi22R)).comp C.subtype
  haveI : Finite {h : fi22P // h.1 * x.1 = x.1 * h.1} :=
    Finite.of_injective (fun h => h.1) Subtype.val_injective
  have hker : Nat.card φ.ker ≤ Nat.card {h : fi22P // h.1 * x.1 = x.1 * h.1} := by
    let f : φ.ker → {h : fi22P // h.1 * x.1 = x.1 * h.1} := fun c =>
      ⟨⟨c.1.1.1, (QuotientGroup.eq_one_iff c.1.1).1 (MonoidHom.mem_ker.1 c.2)⟩, by
        have := Subgroup.mem_centralizer_iff.1 c.1.2 x rfl
        exact (congrArg Subtype.val this).symm⟩
    refine Nat.card_le_card_of_injective f fun a b hab => ?_
    have := congrArg (fun t => t.1.1) hab
    exact Subtype.ext (Subtype.ext (Subtype.ext this))
  have hq : Nat.card (C ⧸ φ.ker) ≤ 2 := by
    rw [← card_quot_fi22R]
    exact Nat.card_le_card_of_injective _ (QuotientGroup.kerLift_injective φ)
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker]
  exact (Nat.mul_le_mul hq (hker.trans h)).trans_eq' rfl |>.trans_eq rfl

end CFSG.LeanEval.Ore.Fi22S
