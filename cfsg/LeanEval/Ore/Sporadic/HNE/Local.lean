module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Group.Commute.Basic
public import Mathlib.GroupTheory.Coset.Card

/-!
# The power trick for a local subgroup

`E ≤ C_G(z)` with a homomorphism `ρ : E → H` whose image has at least `|C_G(z)|` elements.  Then
`E = C_G(z)`, `ρ` is injective, and for `r ∈ E` with `z ∈ ⟨r⟩` the centraliser of `r` in `G` is
isomorphic to the centraliser of `ρ r` in the image of `ρ`.
-/

public section

namespace CFSG.LeanEval.Ore.HNE

variable {G H : Type*} [Group G] [Group H]

theorem cent_le_of_mem_zpowers {r z : G} (hz : z ∈ Subgroup.zpowers r) :
    Subgroup.centralizer ({r} : Set G) ≤ Subgroup.centralizer ({z} : Set G) := by
  intro y hy
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
  rw [Subgroup.mem_centralizer_iff] at hy ⊢
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  have h : r * y = y * r := hy r (Set.mem_singleton _)
  exact (Commute.zpow_left (show Commute r y from h) k).eq

theorem E_eq_cent {E : Subgroup G} {z : G} (hE : E ≤ Subgroup.centralizer ({z} : Set G))
    (ρ : E →* H) {N : ℕ} (hN : Nat.card (Subgroup.centralizer ({z} : Set G)) = N) (hN0 : 0 < N)
    (hρ : N ≤ Nat.card ρ.range) :
    E = Subgroup.centralizer ({z} : Set G) ∧ Function.Injective ρ := by
  haveI : Finite (Subgroup.centralizer ({z} : Set G)) := Nat.finite_of_card_ne_zero (by omega)
  haveI : Finite E := Finite.of_injective (Subgroup.inclusion hE) (Subgroup.inclusion_injective hE)
  have h1 : Nat.card ρ.range ≤ Nat.card E :=
    Nat.card_le_card_of_surjective _ ρ.rangeRestrict_surjective
  have h2 : Nat.card E ≤ Nat.card (Subgroup.centralizer ({z} : Set G)) := Subgroup.card_le_of_le hE
  refine ⟨Subgroup.eq_of_le_of_card_ge hE (by omega), ?_⟩
  have hker := Subgroup.card_eq_card_quotient_mul_card_subgroup ρ.ker
  have hq : Nat.card (E ⧸ ρ.ker) = Nat.card ρ.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange ρ).toEquiv
  have hpos : 0 < Nat.card ρ.range := by omega
  have hk : Nat.card ρ.ker = 1 := by
    have : Nat.card ρ.range * Nat.card ρ.ker = Nat.card ρ.range * 1 := by
      rw [mul_one, ← hq, ← hker]; omega
    exact Nat.eq_of_mul_eq_mul_left hpos this
  rw [← MonoidHom.ker_eq_bot_iff]
  exact Subgroup.eq_bot_of_card_eq _ hk


theorem card_cent_sub {E : Subgroup G} (r' : E)
    (hle : Subgroup.centralizer ({(r' : G)} : Set G) ≤ E) :
    Nat.card (Subgroup.centralizer ({(r' : G)} : Set G)) =
      Nat.card (Subgroup.centralizer ({r'} : Set E)) := by
  refine Nat.card_congr
    { toFun := fun y => ⟨⟨y.1, hle y.2⟩, ?_⟩
      invFun := fun x => ⟨x.1.1, ?_⟩
      left_inv := fun y => rfl
      right_inv := fun x => rfl }
  · have := Subgroup.mem_centralizer_iff.1 y.2 (r' : G) (Set.mem_singleton _)
    refine Subgroup.mem_centralizer_iff.2 fun h hh => ?_
    rw [Set.mem_singleton_iff] at hh
    subst hh
    exact Subtype.ext this
  · have := Subgroup.mem_centralizer_iff.1 x.2 r' (Set.mem_singleton _)
    refine Subgroup.mem_centralizer_iff.2 fun h hh => ?_
    rw [Set.mem_singleton_iff] at hh
    subst hh
    exact congrArg Subtype.val this

theorem card_cent_equiv {K L : Type*} [Group K] [Group L] (e : K ≃* L) (a : K) :
    Nat.card (Subgroup.centralizer ({a} : Set K)) =
      Nat.card (Subgroup.centralizer ({e a} : Set L)) :=
  Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun g => by
    simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
    constructor
    · intro h
      simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
      rw [← map_mul, ← map_mul, h]
    · intro h
      simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe] at h
      rw [← map_mul, ← map_mul] at h
      exact e.injective h)

/-- **Power trick.** `|C_G(r)| = |C_{ρ(E)}(ρ r)|` for `r ∈ E = C_G(z)` with `z ∈ ⟨r⟩`. -/
theorem card_cent_range {E : Subgroup G} {z : G} (hE : E = Subgroup.centralizer ({z} : Set G))
    (ρ : E →* H) (hinj : Function.Injective ρ) (r' : E) (hz : z ∈ Subgroup.zpowers (r' : G)) :
    Nat.card (Subgroup.centralizer ({(r' : G)} : Set G)) =
      Nat.card (Subgroup.centralizer ({(⟨ρ r', r', rfl⟩ : ρ.range)} : Set ρ.range)) := by
  have hle : Subgroup.centralizer ({(r' : G)} : Set G) ≤ E := by
    exact (cent_le_of_mem_zpowers hz).trans hE.ge
  rw [card_cent_sub r' hle]
  exact card_cent_equiv (MonoidHom.ofInjective hinj) r'

theorem card_cent_conj (c x : G) :
    Nat.card (Subgroup.centralizer ({c * x * c⁻¹} : Set G)) =
      Nat.card (Subgroup.centralizer ({x} : Set G)) := by
  have h := card_cent_equiv (MulAut.conj c) x
  rw [MulAut.conj_apply] at h
  exact h.symm

end CFSG.LeanEval.Ore.HNE
