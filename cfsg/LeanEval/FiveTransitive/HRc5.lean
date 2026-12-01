module

public import LeanEval.FiveTransitive.HRc4
public import LeanEval.FiveTransitive.Lie2AIsoBound
public import LeanEval.FiveTransitive.LieBXIso

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

attribute [local instance] commutatorElement

namespace HRc

variable {K F I : Type} [Group K] [Field F] [DecidableEq I] (D : HRc K F I)
  [Fintype I] [Fintype F] [Finite K]

theorem Zc_neg (c : F) : D.Zc (-c) = (D.Zc c)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← D.Zc_add, neg_add_cancel, D.Zc_zero])

theorem card_even_P : Even D.nP := by
  classical
  have h : ∑ i ∈ Finset.univ.filter (fun i => D.ε i ≠ 0), (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun i _ => D.par i) ?_ ?_ ?_ ?_
    · intro i _; exact CharTwo.add_self_eq_zero _
    · intro i hi _
      exact D.par_ne_of_ne (Finset.mem_filter.1 hi).2
    · intro i hi
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, D.ε_par_ne (Finset.mem_filter.1 hi).2⟩
    · intro i _; exact D.hpar i
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact (ZMod.natCast_eq_zero_iff_even).1 h

theorem hiso_bound {p : ℕ} [Fact p.Prime] [CharP F p] (Z0 S : Subgroup K) (hZ0 : Z0 ≤ D.Z)
    (hZ0ne : Z0 ≠ D.Z) (hS : S ≤ D.E) (hSc : ∀ a ∈ S, ∀ b ∈ S, ⁅a, b⁆ ∈ Z0) :
    Nat.card S ≤ Fintype.card F ^ (D.nP / 2) * Nat.card ↥(S ⊓ D.A) := by
  classical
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
  obtain ⟨l, ⟨u, hu⟩, hker⟩ := BX.exists_functional_K (p := p) Z0' hZ0'
  haveI hMV : Module (ZMod p) D.Wz := AddCommGroup.zmodModule (n := p) (G := D.Wz) (fun x => by
    apply Subtype.ext
    funext k
    show p • (x.1 k) = 0
    rw [← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero, zero_smul])
  let β1 : D.Wz → (D.Wz →+ ZMod p) := fun v => AddMonoidHom.mk' (fun w => l (D.B v.1 w.1)) (by
      intro w w'; show l (D.B v.1 (w.1 + w'.1)) = _; rw [D.B_add_right, map_add])
  have hβ1 : ∀ v v', β1 (v + v') = β1 v + β1 v' := by
    intro v v'
    refine AddMonoidHom.ext fun w => ?_
    show l (D.B (v.1 + v'.1) w.1) = _
    rw [D.B_add_left, map_add]; rfl
  have hβ0 : β1 0 = 0 := by
    refine AddMonoidHom.ext fun w => ?_
    show l (D.B 0 w.1) = 0
    rw [D.B_zero_left, map_zero]
  let β : D.Wz →+ D.Wz →+ ZMod p := { toFun := β1, map_zero' := hβ0, map_add' := hβ1 }
  have hβ : ∀ v w, β v w = l (D.B v.1 w.1) := fun v w => rfl
  have hnd : ∀ v, (∀ w, β v w = 0) → v = 0 := by
    intro v hv
    by_contra hne
    obtain ⟨i, hi⟩ : ∃ i, v.1 i ≠ 0 := by
      by_contra h; push Not at h
      exact hne (Subtype.ext (funext h))
    have hε : D.ε i ≠ 0 := fun h0 => hi (v.2 i h0)
    have hw : (Pi.single (D.par i) (u * D.ε i / v.1 i) : I → F) ∈ D.Wz := by
      intro k hk
      rw [Pi.single_apply]
      split_ifs with hkp
      · exfalso; subst hkp; exact D.ε_par_ne hε hk
      · rfl
    have := hv ⟨_, hw⟩
    rw [hβ] at this
    simp only at this
    rw [D.B_single] at this
    rw [show v.1 i * (u * D.ε i / v.1 i) / D.ε i = u by field_simp] at this
    exact hu this
  have hrefl : ∀ v w, β v w = 0 → β w v = 0 := by
    intro v w h
    rw [hβ] at h ⊢
    rw [D.B_antisymm, map_neg, h]; exact neg_zero
  let Sb : AddSubgroup D.Wz :=
    { carrier := {v | ∃ s ∈ S, D.f s = v.1}
      zero_mem' := ⟨1, S.one_mem, funext D.f_one⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, h1⟩ ⟨b, hb, h2⟩
        exact ⟨a * b, S.mul_mem ha hb, by
          rw [funext (D.f_mul (hS ha) (hS hb))]; simp only [AddSubgroup.coe_add]
          rw [← h1, ← h2]; rfl⟩
      neg_mem' := by
        rintro _ ⟨a, ha, h1⟩
        exact ⟨a⁻¹, S.inv_mem ha, by
          rw [funext (D.f_inv (hS ha))]; simp only [AddSubgroup.coe_neg]
          rw [← h1]; rfl⟩ }
  have hSb : ∀ s ∈ Sb, ∀ s' ∈ Sb, β s s' = 0 := by
    rintro v ⟨a, ha, h1⟩ w ⟨b, hb, h2⟩
    rw [hβ, ← h1, ← h2]
    apply hker
    have h3 := D.comm_formula (hS ha) (hS hb)
    have h4 := hSc a ha b hb
    rw [h3] at h4
    exact h4
  have hiso := iso_card_bound β hnd hrefl Sb hSb
  have hV : Nat.card D.Wz = Fintype.card F ^ D.nP := D.card_Wz
  obtain ⟨t, ht⟩ := D.card_even_P
  have h2t : D.nP / 2 = t := by omega
  have hSb_le : Nat.card Sb ≤ Fintype.card F ^ t := by
    have hh : Nat.card Sb * Nat.card Sb ≤ Fintype.card F ^ t * Fintype.card F ^ t := by
      rw [← pow_add, ← ht, ← hV]; exact hiso
    exact Nat.mul_self_le_mul_self_iff.1 hh
  let ψ : S →* Multiplicative D.Wz :=
    { toFun := fun s => Multiplicative.ofAdd (⟨D.f s.1, D.f_mem_Wz (hS s.2)⟩ : D.Wz)
      map_one' := by
        apply Multiplicative.toAdd.injective
        apply Subtype.ext
        exact funext D.f_one
      map_mul' := fun a b => by
        apply Multiplicative.toAdd.injective
        apply Subtype.ext
        exact funext (D.f_mul (hS a.2) (hS b.2)) }
  have hψ : ∀ s : S, ψ s = Multiplicative.ofAdd (⟨D.f s.1, D.f_mem_Wz (hS s.2)⟩ : D.Wz) := fun s => rfl
  have hcardA := Subgroup.card_ker_mul_card_range ψ
  have hker' : Nat.card ψ.ker = Nat.card ↥(S ⊓ D.A) := by
    have : ψ.ker = (S ⊓ D.A).subgroupOf S := by
      ext a
      rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, hψ, ofAdd_eq_one]
      constructor
      · intro h
        exact ⟨a.2, (D.mem_A_iff (hS a.2)).2 (congrArg Subtype.val h)⟩
      · intro h
        exact Subtype.ext ((D.mem_A_iff (hS a.2)).1 h.2)
    rw [this]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
  have hrange : Nat.card ψ.range = Nat.card Sb := by
    refine Nat.card_congr (Equiv.subtypeEquiv (Multiplicative.toAdd : Multiplicative D.Wz ≃ _) ?_)
    intro v
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a.1, a.2, rfl⟩
    · rintro ⟨a, ha, h⟩
      refine ⟨⟨a, ha⟩, ?_⟩
      rw [hψ]
      exact congrArg Multiplicative.ofAdd (Subtype.ext h)
  rw [hker', hrange] at hcardA
  rw [← hcardA, mul_comm, h2t]
  exact Nat.mul_le_mul_right _ hSb_le

end HRc

end CFSG.Applications.LeanEval.FiveTransitive
