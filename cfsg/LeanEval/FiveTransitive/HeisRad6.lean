module

public import LeanEval.FiveTransitive.HeisRad5

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

attribute [local instance] commutatorElement

namespace HR

variable {K F I : Type} [Group K] [Field F] [DecidableEq I] (D : HR K F I)

theorem Zc_neg (c : F) : D.Zc (-c) = (D.Zc c)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← D.Zc_add, neg_add_cancel, D.Zc_zero])

variable [Fintype I] [Fintype F] [Finite K]

/-- **Isotropic subgroups are small.** -/
theorem hiso_bound (hcard : Nat.card D.E = Fintype.card F ^ (Fintype.card I + 1))
    (hne : ∀ i, D.par i ≠ i) (Z0 A : Subgroup K) (hZ0 : Z0 ≤ D.Z) (hZ0ne : Z0 ≠ D.Z)
    (hA : A ≤ D.E) (hAc : ∀ a ∈ A, ∀ b ∈ A, a * b * a⁻¹ * b⁻¹ ∈ Z0) :
    Nat.card A ≤ Fintype.card F ^ (Fintype.card I / 2) * Nat.card ↥(A ⊓ D.Z) := by
  classical
  obtain ⟨p, hp⟩ := CharP.exists F
  haveI : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  letI : Algebra (ZMod p) F := ZMod.algebra F p
  let Z0' : AddSubgroup F :=
    { carrier := {c | D.Zc c ∈ Z0}
      zero_mem' := by show D.Zc 0 ∈ Z0; rw [D.Zc_zero]; exact Z0.one_mem
      add_mem' := by
        intro a b ha hb
        show D.Zc (a + b) ∈ Z0
        rw [D.Zc_add]; exact Z0.mul_mem ha hb
      neg_mem' := by
        intro a ha
        show D.Zc (-a) ∈ Z0
        rw [D.Zc_neg]; exact Z0.inv_mem ha }
  have hZ0' : Z0' ≠ ⊤ := by
    intro h
    apply hZ0ne
    refine le_antisymm hZ0 ?_
    intro g hg
    obtain ⟨c, rfl⟩ := D.mem_Z_iff.1 hg
    have : c ∈ Z0' := by rw [h]; trivial
    exact this
  obtain ⟨β, hnd, hrefl, hβ⟩ := D.exists_form (p := p) Z0' hZ0'
  let S : AddSubgroup (I → F) :=
    { carrier := {v | ∃ a ∈ A, D.f a = v}
      zero_mem' := ⟨1, A.one_mem, funext D.f_one⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, A.mul_mem ha hb, funext (D.f_mul (hA ha) (hA hb))⟩
      neg_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨a⁻¹, A.inv_mem ha, funext (D.f_inv (hA ha))⟩ }
  have hS : ∀ s ∈ S, ∀ s' ∈ S, β s s' = 0 := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    apply hβ
    have h1 := D.comm_formula (hA ha) (hA hb)
    have h2 := hAc a ha b hb
    rw [← commutatorElement_def, h1] at h2
    exact h2
  have hiso := iso_card_bound β hnd hrefl S hS
  have hV : Nat.card (I → F) = Fintype.card F ^ Fintype.card I := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun]
  rw [hV] at hiso
  have heven := D.card_even hne
  obtain ⟨t, ht⟩ := heven
  have hS_le : Nat.card S ≤ Fintype.card F ^ (Fintype.card I / 2) := by
    have : Fintype.card I / 2 = t := by omega
    rw [this]
    have h2 : Fintype.card F ^ Fintype.card I = Fintype.card F ^ t * Fintype.card F ^ t := by
      rw [ht, ← pow_add]
    rw [h2] at hiso
    exact Nat.mul_self_le_mul_self_iff.1 hiso
  -- counting
  let ψ : A →* Multiplicative (I → F) := D.phi.comp (Subgroup.inclusion hA)
  have hψ : ∀ a : A, ψ a = Multiplicative.ofAdd (D.f a.1) := fun a => rfl
  have hcardA := Subgroup.card_ker_mul_card_range ψ
  have hker : Nat.card ψ.ker = Nat.card ↥(A ⊓ D.Z) := by
    have : ψ.ker = (A ⊓ D.Z).subgroupOf A := by
      ext a
      rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, hψ, ofAdd_eq_one,
        D.f_eq_zero_iff hcard (hA a.2)]
      exact ⟨fun h => ⟨a.2, h⟩, fun h => h.2⟩
    rw [this]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
  have hrange : Nat.card ψ.range = Nat.card S := by
    refine Nat.card_congr (Equiv.subtypeEquiv (Multiplicative.toAdd : Multiplicative (I → F) ≃ _) ?_)
    intro v
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a.1, a.2, rfl⟩
    · rintro ⟨a, ha, h⟩
      exact ⟨⟨a, ha⟩, by rw [hψ]; exact congrArg Multiplicative.ofAdd h⟩
  rw [hker, hrange] at hcardA
  rw [← hcardA, mul_comm]
  exact Nat.mul_le_mul_right _ hS_le

end HR

end CFSG.Applications.LeanEval.FiveTransitive
