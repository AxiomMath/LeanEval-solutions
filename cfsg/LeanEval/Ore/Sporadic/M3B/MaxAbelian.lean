module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-!
# Maximal normal abelian subgroups of finite p-groups are self-centralising

`exists_normal_comm_selfCentralizing`: a finite `p`-group has a normal commutative subgroup `A`
with `centralizer A ≤ A`.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.M3B

open Subgroup

variable {G : Type*} [Group G] [Finite G]

/-- Normal commutative subgroups. -/
def IsNormalComm (A : Subgroup G) : Prop := A.Normal ∧ ∀ a ∈ A, ∀ b ∈ A, a * b = b * a

theorem exists_max_normalComm :
    ∃ A : Subgroup G, IsNormalComm A ∧ ∀ B : Subgroup G, IsNormalComm B → Nat.card B ≤ Nat.card A := by
  classical
  have hne : ∃ n, ∃ A : Subgroup G, IsNormalComm A ∧ Nat.card A = n :=
    ⟨_, ⊥, ⟨inferInstance, fun a ha b hb => by
      rw [mem_bot.mp ha, mem_bot.mp hb]⟩, rfl⟩
  have hbd : ∀ n, (∃ A : Subgroup G, IsNormalComm A ∧ Nat.card A = n) → n ≤ Nat.card G :=
    fun n ⟨A, _, hA⟩ => hA ▸ A.card_le_card_group
  let n := Nat.findGreatest (fun n => ∃ A : Subgroup G, IsNormalComm A ∧ Nat.card A = n)
    (Nat.card G)
  obtain ⟨m, hm⟩ := hne
  have hn : ∃ A : Subgroup G, IsNormalComm A ∧ Nat.card A = n :=
    Nat.findGreatest_spec (P := fun n => ∃ A : Subgroup G, IsNormalComm A ∧ Nat.card A = n)
      (hbd m hm) hm
  obtain ⟨A, hA, hcard⟩ := hn
  refine ⟨A, hA, fun B hB => ?_⟩
  rw [hcard]
  exact Nat.le_findGreatest (B.card_le_card_group) ⟨B, hB, rfl⟩

theorem centralizer_normal' {A : Subgroup G} (hA : A.Normal) :
    (centralizer (A : Set G)).Normal := by
  constructor
  intro n hn g
  rw [mem_centralizer_iff]
  intro a ha
  have ha' : g⁻¹ * a * g ∈ A := by simpa using hA.conj_mem a ha g⁻¹
  have := (mem_centralizer_iff.mp hn) _ ha'
  calc a * (g * n * g⁻¹) = g * ((g⁻¹ * a * g) * n) * g⁻¹ := by group
    _ = g * (n * (g⁻¹ * a * g)) * g⁻¹ := by rw [this]
    _ = g * n * g⁻¹ * a := by group

/-- A maximal normal commutative subgroup of a finite `p`-group is self-centralising. -/
theorem centralizer_le_of_max {p : ℕ} [Fact p.Prime] (hp : IsPGroup p G) {A : Subgroup G}
    (hA : IsNormalComm A) (hmax : ∀ B : Subgroup G, IsNormalComm B → Nat.card B ≤ Nat.card A) :
    centralizer (A : Set G) ≤ A := by
  haveI := hA.1
  by_contra hle
  set N := centralizer (A : Set G)
  haveI hN : N.Normal := centralizer_normal' hA.1
  set Nb := N.map (QuotientGroup.mk' A)
  haveI : Nb.Normal := Subgroup.Normal.map hN _ (QuotientGroup.mk'_surjective A)
  have hNb : Nb ≠ ⊥ := by
    intro h
    apply hle
    intro x hx
    have : QuotientGroup.mk' A x ∈ Nb := ⟨x, hx, rfl⟩
    rw [h, mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at this
    exact this
  haveI : Group.IsNilpotent (G ⧸ A) := (hp.to_quotient A).isNilpotent
  have hc := Group.IsNilpotent.inf_center_ne_bot_of_normal hNb
  obtain ⟨⟨q, hq⟩, hq1'⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hc
  have hq1 : q ≠ 1 := fun h => hq1' (Subtype.ext h)
  obtain ⟨⟨x, hxN, rfl⟩, hz⟩ := hq
  have hxA : x ∉ A := by
    intro h; apply hq1
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact h
  -- the enlarged subgroup
  set A' := closure ((A : Set G) ∪ {x})
  have hcomm : ∀ a ∈ (A : Set G) ∪ {x}, ∀ b ∈ (A : Set G) ∪ {x}, a * b = b * a := by
    rintro a (ha | rfl) b (hb | rfl)
    · exact hA.2 a ha b hb
    · exact (mem_centralizer_iff.mp hxN) a ha
    · exact ((mem_centralizer_iff.mp hxN) b hb).symm
    · rfl
  haveI hA'comm : IsMulCommutative A' :=
    Subgroup.isMulCommutative_closure (fun a ha b hb _ => hcomm a ha b hb)
  letI : CommGroup A' :=
    { (inferInstance : Group A') with
      mul_comm := fun a b => hA'comm.is_comm.comm a b }
  have hconjx : ∀ g : G, g * x * g⁻¹ * x⁻¹ ∈ A := by
    intro g
    have := (Subgroup.mem_center_iff.mp hz) (QuotientGroup.mk' A g)
    rw [← QuotientGroup.eq_one_iff (g * x * g⁻¹ * x⁻¹)]
    simp only [QuotientGroup.mk'_apply] at this
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      QuotientGroup.mk_inv, this]
    group
  have hA'n : A'.Normal := by
    constructor
    intro h hh g
    induction hh using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with hy | rfl
      · exact subset_closure (Or.inl (hA.1.conj_mem y hy g))
      · have : g * y * g⁻¹ = (g * y * g⁻¹ * y⁻¹) * y := by group
        rw [this]
        exact A'.mul_mem (subset_closure (Or.inl (hconjx g))) (subset_closure (Or.inr rfl))
    | one => simp
    | mul a b _ _ ha hb =>
      have : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
      rw [this]; exact A'.mul_mem ha hb
    | inv a _ ha =>
      have : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
      rw [this]; exact A'.inv_mem ha
  have hA'c : IsNormalComm A' := ⟨hA'n, fun a ha b hb => by
    have := mul_comm (⟨a, ha⟩ : A') ⟨b, hb⟩
    exact congrArg Subtype.val this⟩
  have hlt : A < A' := by
    refine lt_of_le_of_ne (fun a ha => subset_closure (Or.inl ha)) ?_
    intro h; apply hxA; rw [h]; exact subset_closure (Or.inr rfl)
  have h1 := hmax A' hA'c
  exact hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le h1)

end CFSG.LeanEval.Ore.M3B
