module

public import LeanEval.FiveTransitive.Lie2AFieldCount
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.ClassicalGroups.Unitary
open scoped Pointwise

variable {K : Type*} [Field K] [Finite K] {σ : K ≃+* K}

/-- The units fixed by `σ` (the units of the fixed field). -/
@[expose] def Fu (σ : K ≃+* K) : Subgroup Kˣ where
  carrier := {u | σ (u : K) = u}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Units.val_mul, map_mul] at *
    rw [ha, hb]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq, Units.val_inv_eq_inv_val, map_inv₀] at *
    rw [ha]

theorem mem_Fu {u : Kˣ} : u ∈ Fu σ ↔ σ (u : K) = u := Iff.rfl

theorem card_ne_add_one (α : Type*) [Finite α] (a : α) : Nat.card {x : α // x ≠ a} + 1 = Nat.card α := by
  classical
  haveI := Fintype.ofFinite α
  simp only [ne_eq]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have h := Fintype.card_subtype_compl (fun x : α => x = a)
  simp only [Fintype.card_subtype_eq] at h
  have h1 : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  omega

theorem card_Fu (hσ : IsUnitaryInvolution σ) : Nat.card (Fu σ) + 1 = fixCard σ := by
  have e : Fu σ ≃ {x : (trAdd σ).range // x ≠ 0} :=
    { toFun := fun u => ⟨⟨(u.1 : K), (mem_range_trAdd hσ).mpr u.2⟩, fun h => u.1.ne_zero
        (congrArg Subtype.val h)⟩
      invFun := fun x => ⟨Units.mk0 (x.1 : K) (fun h => x.2 (Subtype.ext h)),
        (mem_range_trAdd hσ).mp x.1.2⟩
      left_inv := fun u => by ext; rfl
      right_inv := fun x => by ext; rfl }
  rw [Nat.card_congr e, card_ne_add_one]
  rfl

theorem card_le_ncard_orbit (hσ : IsUnitaryInvolution σ) (C : AddSubgroup K)
    (hCT : C ≤ (trAdd σ).ker) (hne : C ≠ (trAdd σ).ker) :
    Nat.card C ≤ (MulAction.orbit (Fu σ) C).ncard := by
  classical
  obtain ⟨t, htT, htC⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hCT hne)
  set S := MulAction.stabilizer (Fu σ) C with hS
  have hmem : ∀ s : Fu σ, s ∈ S → ∀ a ∈ C, ((s : Kˣ) : K) * a ∈ C := by
    intro s hs a ha
    have : s • a ∈ s • C := AddSubgroup.smul_mem_pointwise_smul a s C ha
    rw [MulAction.mem_stabilizer_iff.mp hs] at this
    exact this
  have hinv : ∀ s : Fu σ, s ∈ S → ∀ a ∈ C, ((s : Kˣ) : K)⁻¹ * a ∈ C := by
    intro s hs a ha
    have := hmem s⁻¹ (S.inv_mem hs) a ha
    simpa using this
  have hT : ∀ (s : K), σ s = s → ∀ x ∈ (trAdd σ).ker, s * x ∈ (trAdd σ).ker := by
    intro s hs x hx
    rw [AddMonoidHom.mem_ker, trAdd_apply] at hx ⊢
    rw [map_mul, hs]; linear_combination s * hx
  -- the injection `S × C → T ∖ {0}`
  have hinj : Nat.card (S × C) ≤ Nat.card {x : (trAdd σ).ker // x ≠ 0} := by
    refine Nat.card_le_card_of_injective
      (fun p : S × C => (⟨⟨((p.1 : Fu σ) : Kˣ) * t + (p.2 : K), ?_⟩, ?_⟩ :
        {x : (trAdd σ).ker // x ≠ 0})) ?_
    · exact (trAdd σ).ker.add_mem (hT _ ((p.1 : Fu σ).2) t htT) (hCT p.2.2)
    · intro h
      have h0 : ((p.1 : Fu σ) : Kˣ) * t + (p.2 : K) = 0 := congrArg Subtype.val h
      apply htC
      have hs0 : (((p.1 : Fu σ) : Kˣ) : K) ≠ 0 := Units.ne_zero _
      have : t = -(((p.1 : Fu σ) : Kˣ) : K)⁻¹ * (p.2 : K) := by
        field_simp
        linear_combination h0
      rw [this, neg_mul]
      exact C.neg_mem (hinv _ p.1.2 _ p.2.2)
    · rintro ⟨s, a⟩ ⟨s', a'⟩ h
      have h1 : (((s : Fu σ) : Kˣ) : K) * t + (a : K) = (((s' : Fu σ) : Kˣ) : K) * t + (a' : K) :=
        congrArg (fun x : {x : (trAdd σ).ker // x ≠ 0} => (x.1 : K)) h
      by_cases hss : s = s'
      · subst hss
        have : (a : K) = a' := add_left_cancel h1
        exact Prod.ext rfl (Subtype.ext this)
      · exfalso
        have hne' : (((s : Fu σ) : Kˣ) : K) - (((s' : Fu σ) : Kˣ) : K) ≠ 0 := by
          intro h0
          apply hss
          have : (((s : Fu σ) : Kˣ) : K) = (((s' : Fu σ) : Kˣ) : K) := sub_eq_zero.mp h0
          exact Subtype.ext (Subtype.ext (Units.ext this))
        let g : C → C := fun x => ⟨((((s : Fu σ) : Kˣ) : K) - (((s' : Fu σ) : Kˣ) : K)) * (x : K), by
          rw [sub_mul]
          exact C.sub_mem (hmem _ s.2 _ x.2) (hmem _ s'.2 _ x.2)⟩
        have hg : Function.Injective g := by
          intro x y hxy
          have := congrArg Subtype.val hxy
          exact Subtype.ext (mul_left_cancel₀ hne' this)
        obtain ⟨x, hx⟩ := Finite.surjective_of_injective hg ⟨(a' : K) - a, C.sub_mem a'.2 a.2⟩
        apply htC
        have hx' : ((((s : Fu σ) : Kˣ) : K) - (((s' : Fu σ) : Kˣ) : K)) * (x : K) = (a' : K) - a :=
          congrArg Subtype.val hx
        have : (x : K) = t := by
          apply mul_left_cancel₀ hne'
          rw [hx']
          linear_combination -h1
        rw [← this]
        exact x.2
  have hS0 : 0 < Nat.card S := Nat.card_pos
  have hprod : Nat.card (S × C) = Nat.card S * Nat.card C := Nat.card_prod _ _
  have hcardT := card_ne_add_one ((trAdd σ).ker) 0
  have hkerT : Nat.card (trAdd σ).ker = fixCard σ := card_ker_trAdd hσ
  have hFu := card_Fu hσ
  have hidx : S.index = (MulAction.orbit (Fu σ) C).ncard := MulAction.index_stabilizer _ _
  have hSi := Subgroup.card_mul_index S
  rw [← hidx]
  have h1 : Nat.card S * Nat.card C ≤ Nat.card S * S.index := by
    have : Nat.card S * Nat.card C ≤ Nat.card (Fu σ) := by
      rw [← hprod]; omega
    rwa [hSi]
  exact Nat.le_of_mul_le_mul_left h1 hS0

end CFSG.Applications.LeanEval.FiveTransitive
