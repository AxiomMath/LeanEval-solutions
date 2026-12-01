module

public import LeanEval.Ore.Sporadic.B.P5A.Hodd

/-!
# P5A: `hodd5A` modulo the named inputs

`hodd5A_of` is the statement consumed by B-D (`BD.hodd5A`), with three named inputs:
`HS2Cover reps` (cb375a49), `H_P5A_outer_wit` (`hwit`), `H_P5A_norm_wit` (`hnorm`).
-/

public section

namespace CFSG.LeanEval.Ore.P5A

open scoped commutatorElement

/-- Generic assembly: elements of `K = ⟨t⟩E` handled by `hinner`, the rest through a cover. -/
theorem hodd_generic {G : Type*} [Group G] [Finite G] (t : G) (E : Subgroup G) {ι : Type*}
    (reps : ι → G)
    (hinner : ∀ (i : ℕ) (k : G), k ∈ E → t ^ i * k ∈ commutatorSet G)
    (hdecomp : ∀ g ∈ Subgroup.zpowers t ⊔ E, ∃ (i : ℕ) (k : G), k ∈ E ∧ g = t ^ i * k)
    (hcover : ∀ g ∈ Subgroup.centralizer ({t} : Set G), g ∉ Subgroup.zpowers t ⊔ E →
      t ∈ Subgroup.zpowers g → ¬ 3 ∣ orderOf g →
      ∃ (i : ι) (c : G) (a n : ℕ), c ∈ Subgroup.centralizer ({t} : Set G) ∧
        c * g * c⁻¹ = t ^ a * reps i ^ n)
    (hwit : ∀ (i : ι) (a n : ℕ), t ∈ Subgroup.zpowers (t ^ a * reps i ^ n) →
      ¬ 3 ∣ orderOf (t ^ a * reps i ^ n) → t ^ a * reps i ^ n ∈ commutatorSet G) :
    ∀ g ∈ Subgroup.centralizer ({t} : Set G), t ∈ Subgroup.zpowers g → ¬ 3 ∣ orderOf g →
      g ∈ commutatorSet G := by
  intro g hgC htg h3
  by_cases hK : g ∈ Subgroup.zpowers t ⊔ E
  · obtain ⟨i, k, hk, rfl⟩ := hdecomp g hK
    exact hinner i k hk
  · obtain ⟨i, c, a, n, hc, hcg⟩ := hcover g hgC hK htg h3
    have hct : c * t * c⁻¹ = t := by
      have := (Subgroup.mem_centralizer_iff.mp hc) t rfl
      rw [mul_inv_eq_iff_eq_mul]; exact this.symm
    have ho : orderOf (c * g * c⁻¹) = orderOf g := by
      have := MulEquiv.orderOf_eq (MulAut.conj c) g
      simpa [MulAut.conj_apply] using this
    have htx : t ∈ Subgroup.zpowers (c * g * c⁻¹) := by
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp htg
      refine Subgroup.mem_zpowers_iff.mpr ⟨m, ?_⟩
      rw [← hct, ← hm]
      simp [conj_zpow]
    have hmem : c * g * c⁻¹ ∈ commutatorSet G := by
      rw [hcg]
      apply hwit i a n
      · rw [← hcg]; exact htx
      · rw [← hcg, ho]; exact h3
    exact mem_commutatorSet_of_conj c hmem

end CFSG.LeanEval.Ore.P5A
