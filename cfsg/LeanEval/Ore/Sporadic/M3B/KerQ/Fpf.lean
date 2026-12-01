module

public import LeanEval.Ore.Sporadic.M3B.KerQ.Hall

/-!
# P11 (generic part): `z` acts fixed-point-freely on the Hall subgroup `E₁`
-/

public section

namespace CFSG.LeanEval.Ore.M3B.KerQ

variable {H Γ : Type*} [Group H] [Finite H] [Group Γ]

/-- counting: `ρ(C_H(z)) = ρ(H)` and `|C_H(z)| ≤ 3 |ρ(H)|` give `|C_H(z) ∩ ker ρ| ≤ 3` -/
theorem card_ker_cent_le (ρ : H →* Γ) (z : H)
    (hlift : ∀ g ∈ ρ.range, ∃ c : H, c * z = z * c ∧ ρ c = g)
    (hP13 : Nat.card (Subgroup.centralizer ({z} : Set H)) ≤ 3 * Nat.card ρ.range) :
    Nat.card ((ρ.ker).subgroupOf (Subgroup.centralizer ({z} : Set H))) ≤ 3 := by
  set D := Subgroup.centralizer ({z} : Set H) with hD
  let f : D →* Γ := ρ.comp D.subtype
  have hrange : f.range = ρ.range := by
    ext g
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨y, rfl⟩
    · intro hg
      obtain ⟨c, hc, rfl⟩ := hlift g hg
      refine ⟨⟨c, ?_⟩, rfl⟩
      rw [hD, Subgroup.mem_centralizer_singleton_iff]
      exact hc.symm ▸ rfl
  have hker : f.ker = ρ.ker.subgroupOf D := by
    ext x; simp [f, MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  have h1 := Subgroup.card_mul_index f.ker
  rw [Subgroup.index_ker, hrange, hker] at h1
  haveI : Finite ρ.range := Finite.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  have hpos : 0 < Nat.card ρ.range := Nat.card_pos
  by_contra hlt
  replace hlt := not_le.1 hlt
  have := Nat.mul_lt_mul_of_pos_right hlt hpos
  omega

/-- an element of `E₁` fixed by `z` is trivial (counting with `Z`) -/
theorem fixed_trivial (C : KerCtx H) (ρ : H →* Γ) (hK : C.K = ρ.ker) (z : H)
    (hlift : ∀ g ∈ ρ.range, ∃ c : H, c * z = z * c ∧ ρ c = g)
    (hP13 : Nat.card (Subgroup.centralizer ({z} : Set H)) ≤ 3 * Nat.card ρ.range)
    (hZnt : ∃ z0 ∈ C.Z, z0 ≠ 1) (e : H) (heK : e ∈ C.K) (he3 : Nat.Coprime (orderOf e) 3)
    (hez : e * z = z * e) : e = 1 := by
  obtain ⟨z0, hz0, hz01⟩ := hZnt
  set D := Subgroup.centralizer ({z} : Set H) with hD
  have hc := card_ker_cent_le ρ z hlift hP13
  set S : Subgroup H := Subgroup.closure {z0, e} with hS
  have hz0K : z0 ∈ C.K := C.hQK (C.hZQ hz0)
  have hz0D : z0 ∈ D := by
    rw [hD, Subgroup.mem_centralizer_singleton_iff]; exact C.hZcent z0 hz0 z
  have heD : e ∈ D := by
    rw [hD, Subgroup.mem_centralizer_singleton_iff]; exact hez
  have hSD : S ≤ D := by
    rw [hS, Subgroup.closure_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact hz0D
    · exact heD
  have hSK : S ≤ C.K := by
    rw [hS, Subgroup.closure_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact hz0K
    · exact heK
  have hSle : Nat.card S ≤ 3 := by
    refine le_trans ?_ hc
    have : S.subgroupOf D ≤ ρ.ker.subgroupOf D := by
      intro x hx
      rw [Subgroup.mem_subgroupOf] at hx ⊢
      rw [← hK]; exact hSK hx
    refine le_trans (le_of_eq ?_) (Subgroup.card_le_of_le this)
    exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hSD).toEquiv).symm
  have hz0S : z0 ∈ S := Subgroup.subset_closure (by simp)
  have heS : e ∈ S := Subgroup.subset_closure (by simp)
  have ho3 : orderOf z0 = 3 := orderOf_eq_prime (C.hZ3 z0 hz0) hz01
  have d1 : 3 ∣ Nat.card S := by
    have := Subgroup.orderOf_dvd_natCard S hz0S
    rwa [ho3] at this
  have d2 : orderOf e ∣ Nat.card S := Subgroup.orderOf_dvd_natCard S heS
  have d3 : 3 * orderOf e ∣ Nat.card S := Nat.Coprime.mul_dvd_of_dvd_of_dvd he3.symm d1 d2
  have hpos : 0 < Nat.card S := Nat.card_pos
  have := Nat.le_of_dvd hpos d3
  have ho : orderOf e = 1 := by
    have : 0 < orderOf e := orderOf_pos e
    omega
  exact orderOf_eq_one_iff.1 ho

end CFSG.LeanEval.Ore.M3B.KerQ
