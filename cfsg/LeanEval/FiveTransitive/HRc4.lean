module

public import LeanEval.FiveTransitive.HRc3

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

attribute [local instance] commutatorElement

namespace HRc

variable {K F I : Type} [Group K] [Field F] [DecidableEq I] 

open Classical in
/-- The number of non-central indices. -/
@[expose] noncomputable def nP (D : HRc K F I) [Fintype I] : ℕ := (Finset.univ.filter fun i => D.ε i ≠ 0).card

variable (D : HRc K F I) [Fintype I] [Fintype F] [Finite K]

theorem card_Wz : Nat.card D.Wz = Fintype.card F ^ D.nP := by
  classical
  let e : D.Wz ≃ ({i // D.ε i ≠ 0} → F) :=
    { toFun := fun v i => v.1 i.1
      invFun := fun u => ⟨fun k => if h : D.ε k ≠ 0 then u ⟨k, h⟩ else 0, fun k hk => by simp [hk]⟩
      left_inv := fun v => by
        apply Subtype.ext
        funext k
        by_cases h : D.ε k ≠ 0
        · simp [h]
        · push Not at h; simp [h, v.2 k h]
      right_inv := fun u => by
        funext i; simp [i.2] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_subtype]
  rfl

/-- The centre `A` of the radical: the kernel of the coordinate map. -/
@[expose] noncomputable def A : Subgroup K := D.phi.ker.map D.E.subtype

theorem card_ker_mul : Nat.card D.A * Fintype.card F ^ D.nP = Nat.card D.E := by
  have h := Subgroup.card_ker_mul_card_range D.phi
  have hr : Nat.card D.phi.range = Fintype.card F ^ D.nP := by
    rw [phi_range_eq]
    exact (Nat.card_congr (show (AddSubgroup.toSubgroup D.Wz) ≃ D.Wz from
      ⟨fun x => ⟨Multiplicative.toAdd x.1, x.2⟩, fun v => ⟨Multiplicative.ofAdd v.1, v.2⟩,
        fun _ => rfl, fun _ => rfl⟩)).trans D.card_Wz
  rw [hr] at h
  rw [A, Subgroup.card_map_of_injective D.E.subtype_injective]
  exact h

theorem Z_le_A : D.Z ≤ D.A := by
  intro g hg
  obtain ⟨c, rfl⟩ := D.mem_Z_iff.1 hg
  refine ⟨⟨D.Zc c, D.Zc_mem_E c⟩, MonoidHom.mem_ker.2 ?_, rfl⟩
  rw [phi_apply]
  change Multiplicative.ofAdd (D.f (D.Zc c)) = 1
  rw [show D.f (D.Zc c) = 0 from funext (D.f_Zc c)]
  rfl

theorem A_le_E : D.A ≤ D.E := by
  rintro _ ⟨e, _, rfl⟩; exact e.2

theorem mem_A_iff {e : K} (he : e ∈ D.E) : e ∈ D.A ↔ D.f e = 0 := by
  constructor
  · rintro ⟨e', he', rfl⟩
    have := MonoidHom.mem_ker.1 he'
    rw [phi_apply] at this
    exact Multiplicative.ofAdd.injective this
  · intro h
    refine ⟨⟨e, he⟩, MonoidHom.mem_ker.2 ?_, rfl⟩
    rw [phi_apply]
    change Multiplicative.ofAdd (D.f e) = 1
    rw [h]; rfl

theorem central_A {a : K} (ha : a ∈ D.A) {e : K} (he : e ∈ D.E) : Commute a e := by
  have haE := D.A_le_E ha
  have h0 := (D.mem_A_iff haE).1 ha
  have := D.comm_formula haE he
  rw [h0, D.B_zero_left, D.Zc_zero] at this
  exact commutatorElement_eq_one_iff_commute.1 this

end HRc

end CFSG.Applications.LeanEval.FiveTransitive
