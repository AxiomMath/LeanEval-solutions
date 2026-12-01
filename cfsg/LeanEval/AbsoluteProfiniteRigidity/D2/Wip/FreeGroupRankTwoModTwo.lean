module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7PowerAbelianizationWitness
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! Detecting free rank two from a small mod-two abelianization. -/

namespace Submission.FreeGroupRankTwoModTwo

open Submission.Section7PowerAbelianizationWitness

noncomputable section

/-- Three selected free generators give three independent mod-two coordinates. -/
def threeCoordinateHom {X : Type*} (sel : Fin 3 ↪ X) :
    FreeGroup X →* Multiplicative (Fin 3 → ZMod 2) := by
  classical
  exact FreeGroup.lift fun x => Multiplicative.ofAdd (fun i => if x = sel i then 1 else 0)

theorem threeCoordinateHom_surjective {X : Type*} (sel : Fin 3 ↪ X) :
    Function.Surjective (threeCoordinateHom sel) := by
  classical
  intro v
  refine ⟨(FreeGroup.of (sel 0)) ^ (v.toAdd 0).val *
      (FreeGroup.of (sel 1)) ^ (v.toAdd 1).val *
      (FreeGroup.of (sel 2)) ^ (v.toAdd 2).val, ?_⟩
  simp only [map_mul, map_pow, threeCoordinateHom, FreeGroup.lift_apply_of]
  apply Multiplicative.toAdd.injective
  funext i
  change (v.toAdd 0).val • (if sel 0 = sel i then (1 : ZMod 2) else 0) +
    (v.toAdd 1).val • (if sel 1 = sel i then (1 : ZMod 2) else 0) +
    (v.toAdd 2).val • (if sel 2 = sel i then (1 : ZMod 2) else 0) = v.toAdd i
  fin_cases i <;> simp [sel.injective.eq_iff]

/-- A free group with three selected basis elements has at least eight
classes in its mod-two abelianization. -/
theorem eight_le_modTwo_of_three_generators
    (N : Type*) [Group N] [IsFreeGroup N] [Group.FG N]
    (sel : Fin 3 ↪ IsFreeGroup.Generators N) :
    8 ≤ Nat.card (ModPowerAbelianization N 2) := by
  let q : N →* Multiplicative (Fin 3 → ZMod 2) :=
    (threeCoordinateHom sel).comp (IsFreeGroup.toFreeGroup N).toMonoidHom
  have hq : Function.Surjective q :=
    (threeCoordinateHom_surjective sel).comp (IsFreeGroup.toFreeGroup N).surjective
  have hqab : Function.Surjective (Abelianization.lift q) := by
    intro x
    obtain ⟨y, rfl⟩ := hq x
    exact ⟨Abelianization.of y, Abelianization.lift_apply_of q y⟩
  have hpow (x : Multiplicative (Fin 3 → ZMod 2)) : x ^ 2 = 1 := by
    apply Multiplicative.toAdd.injective
    change 2 • x.toAdd = 0
    exact ZModModule.char_nsmul_eq_zero 2 x.toAdd
  obtain ⟨qbar, hqbar⟩ :=
    exists_surjective_modPowerAbelianization_lift hpow (Abelianization.lift q) hqab
  let : Finite (ModPowerAbelianization N 2) := modPowerAbelianization_finite N (by decide)
  have hcard := Nat.card_le_card_of_surjective qbar hqbar
  have hc : Nat.card (Multiplicative (Fin 3 → ZMod 2)) = 8 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
    norm_num
  rwa [hc] at hcard

/-- A noncyclic free group with mod-two abelianization of cardinality at most
four has exactly two free generators. -/
theorem rankTwo_of_modTwo_card_le_four
    (N : Type*) [Group N] [IsFreeGroup N] [Group.FG N]
    (hnoncyclic : ¬ IsCyclic N)
    (hcard : Nat.card (ModPowerAbelianization N 2) ≤ 4) :
    Nonempty (N ≃* FreeGroup (Fin 2)) := by
  classical
  let X := IsFreeGroup.Generators N
  have hno : ¬ Nonempty (Fin 3 ↪ X) := by
    rintro ⟨sel⟩
    have h := eight_le_modTwo_of_three_generators N sel
    omega
  have hfin : Finite X := by
    rcases finite_or_infinite X with h | h
    · exact h
    · let := h
      exact (hno ⟨Fin.valEmbedding.trans (Infinite.natEmbedding X)⟩).elim
  let : Fintype X := Fintype.ofFinite X
  have hupper : Fintype.card X ≤ 2 := by
    by_contra h
    have hthree : 3 ≤ Fintype.card X := by omega
    exact hno ⟨(Fin.castLEEmb hthree).trans (Fintype.equivFin X).symm.toEmbedding⟩
  have hlower : 2 ≤ Fintype.card X := by
    by_contra h
    have hsub : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    let := hsub
    have hcyclic : IsCyclic (FreeGroup X) := by
      rcases isEmpty_or_nonempty X with hempty | hnonempty
      · let := hempty
        infer_instance
      · let : Unique X := uniqueOfSubsingleton (Classical.choice hnonempty)
        infer_instance
    let := hcyclic
    exact hnoncyclic (isCyclic_of_surjective
      (IsFreeGroup.toFreeGroup N).symm.toMonoidHom (IsFreeGroup.toFreeGroup N).symm.surjective)
  have hrank : Fintype.card X = 2 := by omega
  exact ⟨(IsFreeGroup.toFreeGroup N).trans
    (FreeGroup.freeGroupCongr (Fintype.equivFinOfCardEq hrank))⟩

end

end Submission.FreeGroupRankTwoModTwo
