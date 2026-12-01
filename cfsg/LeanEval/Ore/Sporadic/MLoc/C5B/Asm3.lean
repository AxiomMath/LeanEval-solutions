module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Asm2

/-!
# C(5B), assembly III: Brauer–Wielandt on `M / K`
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

variable {M : Type*} [Group M]

/-- Let `M` be a finite group of odd-order elements whose commutators lie in the normal subgroup `K`, with commuting involutive automorphisms `α`, `β` fixing `K` pointwise; then the quotient and `K` satisfy the stated bound on `|M/K| · |K|³`. -/
theorem card_quot_le [Finite M] (K : Subgroup M) [K.Normal]
    (hcomm : ∀ x y : M, x * y * x⁻¹ * y⁻¹ ∈ K) (hodd : ∀ x : M, Odd (orderOf x))
    (α β : M ≃* M) (hα : ∀ x, α (α x) = x) (hβ : ∀ x, β (β x) = x)
    (hαβ : ∀ x, α (β x) = β (α x)) (hKα : ∀ k ∈ K, α k = k) (hKβ : ∀ k ∈ K, β k = k) :
    Nat.card (M ⧸ K) * Nat.card K ^ 3 ≤
      Nat.card ↥(fixAut α) * Nat.card ↥(fixAut β) * Nat.card ↥(fixAut (β.trans α)) := by
  have hKγ : ∀ k ∈ K, (β.trans α) k = k := fun k hk => by
    simp only [MulEquiv.trans_apply]; rw [hKβ k hk, hKα k hk]
  have hγ : ∀ x, (β.trans α) ((β.trans α) x) = x := fun x => by
    simp only [MulEquiv.trans_apply]
    rw [hαβ, hα, hβ]
  have hKodd : ∀ k ∈ K, Odd (orderOf k) := fun k _ => hodd k
  have hodd' : ∀ x : M ⧸ K, Odd (orderOf x) := by
    intro x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    exact Odd.of_dvd_nat (hodd y) (orderOf_map_dvd (QuotientGroup.mk' K) y)
  have key := abelian_sylow_bound (⊤ : Subgroup (M ⧸ K))
    (fun x _ y _ => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      convert hcomm y⁻¹ x⁻¹ using 1
      group)
    (fun x _ => hodd' x) (quotAut K α hKα) (quotAut K β hKβ)
    (fun x => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      simp only [quotAut_mk, hα])
    (fun x => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      simp only [quotAut_mk, hβ])
    (fun x => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      simp only [quotAut_mk, hαβ])
    (fun _ _ => Subgroup.mem_top _) (fun _ _ => Subgroup.mem_top _)
  have hγq : (quotAut K β hKβ).trans (quotAut K α hKα) = quotAut K (β.trans α) hKγ := by
    ext x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    rfl
  rw [hγq] at key
  simp only [top_inf_eq, Subgroup.card_top] at key
  have e1 := card_fixAut_quot K α hα hKα hKodd
  have e2 := card_fixAut_quot K β hβ hKβ hKodd
  have e3 := card_fixAut_quot K (β.trans α) hγ hKγ hKodd
  calc Nat.card (M ⧸ K) * Nat.card K ^ 3
      ≤ (Nat.card ↥(fixAut (quotAut K α hKα)) * Nat.card ↥(fixAut (quotAut K β hKβ)) *
          Nat.card ↥(fixAut (quotAut K (β.trans α) hKγ))) * Nat.card K ^ 3 :=
        Nat.mul_le_mul_right _ key
    _ = (Nat.card ↥(fixAut (quotAut K α hKα)) * Nat.card K) *
          (Nat.card ↥(fixAut (quotAut K β hKβ)) * Nat.card K) *
          (Nat.card ↥(fixAut (quotAut K (β.trans α) hKγ)) * Nat.card K) := by ring
    _ = _ := by rw [e1, e2, e3]

end CFSG.LeanEval.Ore.M.C5B
