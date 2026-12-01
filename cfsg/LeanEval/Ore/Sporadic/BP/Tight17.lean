module

public import LeanEval.Ore.Sporadic.BP.Tight19

/-!
# B: the 2-part of `|C_B(z)|` for `z` of order 17 is below `2^4`

Class 2A: `capB_17`.  Class 2C (the `F4(2)`-type class): the component `F ≃ F4(2)` of `C(t)` has index
`8`, so a `2`-subgroup of `C(t) ∩ C(z)` meets `F` in a nontrivial `2`-group centralising `z`; the
single missing input is `|C_{F4(2)}(y)|` odd for `y` of order 17.
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.BP

open Subgroup

/-- An element of prime order `p > 8` lies in a subgroup of index `≤ 8`. -/
theorem mem_of_order_prime_of_index_le {G : Type*} [Group G] [Finite G] (F : Subgroup G)
    (hidx : F.index ≤ 8) {p : ℕ} (hp : p.Prime) (hp8 : 8 < p) {y : G} (hy : orderOf y = p) :
    y ∈ F := by
  classical
  haveI : Fintype (G ⧸ F) := Fintype.ofFinite _
  let π := MulAction.toPermHom G (G ⧸ F)
  have hd : orderOf (π y) ∣ p := by
    rw [← hy]; exact orderOf_map_dvd π y
  rcases (Nat.dvd_prime hp).1 hd with h1 | h1
  · have hπ : π y = 1 := orderOf_eq_one_iff.1 h1
    have : y • (QuotientGroup.mk 1 : G ⧸ F) = QuotientGroup.mk 1 := by
      have := congrArg (fun σ : Equiv.Perm (G ⧸ F) => σ (QuotientGroup.mk 1)) hπ
      simpa [π] using this
    have h2 : (QuotientGroup.mk y : G ⧸ F) = QuotientGroup.mk 1 := by
      simpa [MulAction.Quotient.smul_mk] using this
    have h3 := QuotientGroup.eq.1 h2
    simpa using F.inv_mem h3
  · exfalso
    have hdv : orderOf (π y) ∣ Fintype.card (Equiv.Perm (G ⧸ F)) := orderOf_dvd_card
    rw [h1, Fintype.card_perm] at hdv
    have hn : Fintype.card (G ⧸ F) ≤ 8 := by
      have : F.index = Nat.card (G ⧸ F) := F.index_eq_card
      rw [Nat.card_eq_fintype_card] at this
      omega
    have := (Nat.Prime.dvd_factorial hp).1 hdv
    omega

/-- Abstract class-3 step: a `2^m`-subgroup (`m ≥ 4`) of `C_G(y)` cannot exist when `F` has index `≤ 8`
and `C_F(y)` has odd order. -/
theorem no_two_pow_class3_abs {G : Type*} [Group G] [Finite G] (F : Subgroup G)
    (hidx : F.index ≤ 8) {p : ℕ} (hp : p.Prime) (hp8 : 8 < p) (y : G) (hy : orderOf y = p)
    (hFodd : ∀ (y' : F), (y' : G) = y → ¬ 2 ∣ Nat.card (centralizer ({y'} : Set F)))
    (Q : Subgroup G) {m : ℕ} (hm : 4 ≤ m) (hQc : Nat.card Q = 2 ^ m)
    (hQy : ∀ q ∈ Q, q * y = y * q) : False := by
  classical
  have hyF : y ∈ F := mem_of_order_prime_of_index_le F hidx hp hp8 hy
  have hrel : F.relIndex Q ≤ 8 := by
    have h0 : F.relIndex ⊤ ≠ 0 := by
      rw [Subgroup.relIndex_top_right]; exact Subgroup.index_ne_zero_of_finite
    have := Subgroup.relIndex_le_of_le_right (H := F) (le_top : Q ≤ ⊤) h0
    rw [Subgroup.relIndex_top_right] at this
    omega
  have hmul := Subgroup.relIndex_mul_card F Q
  rw [hQc] at hmul
  have hFQ_dvd : Nat.card (F ⊓ Q : Subgroup G) ∣ 2 ^ m := by
    rw [← hQc]; exact Subgroup.card_dvd_of_le inf_le_right
  have hge : 2 ≤ Nat.card (F ⊓ Q : Subgroup G) := by
    by_contra hlt
    have h1 : Nat.card (F ⊓ Q : Subgroup G) ≤ 1 := by omega
    have : F.relIndex Q * Nat.card (F ⊓ Q : Subgroup G) ≤ 8 * 1 :=
      Nat.mul_le_mul hrel h1
    have h16 : 16 ≤ 2 ^ m := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  have h2 : 2 ∣ Nat.card (F ⊓ Q : Subgroup G) := by
    obtain ⟨j, hj, hjeq⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hFQ_dvd
    rw [hjeq]
    have hj0 : j ≠ 0 := by
      rintro rfl
      have h1 : Nat.card (F ⊓ Q : Subgroup G) = 1 := by rw [hjeq]; simp
      omega
    exact dvd_pow_self 2 hj0
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨s, hs⟩ := exists_prime_orderOf_dvd_card' (G := (F ⊓ Q : Subgroup G)) 2 h2
  have hsF : (s : G) ∈ F := s.2.1
  have hsQ : (s : G) ∈ Q := s.2.2
  let y' : F := ⟨y, hyF⟩
  let s' : F := ⟨(s : G), hsF⟩
  have hs'o : orderOf s' = 2 := by
    have : orderOf (s : G) = 2 := by rw [Subgroup.orderOf_coe]; exact hs
    rw [← this]; exact Subgroup.orderOf_mk _ _
  have hs'c : s' ∈ centralizer ({y'} : Set F) := by
    rw [mem_centralizer_singleton_iff]
    apply Subtype.ext
    exact hQy _ hsQ
  have : orderOf (⟨s', hs'c⟩ : centralizer ({y'} : Set F)) = 2 := by
    rw [Subgroup.orderOf_mk]; exact hs'o
  exact hFodd y' rfl (by
    have h := orderOf_dvd_natCard (⟨s', hs'c⟩ : centralizer ({y'} : Set F))
    rwa [this] at h)

theorem card_centralizer_eq_of_mulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B) (a : A) :
    Nat.card (centralizer ({a} : Set A)) = Nat.card (centralizer ({e a} : Set B)) := by
  refine Nat.card_congr
    { toFun := fun x => ⟨e x, ?_⟩
      invFun := fun x => ⟨e.symm x, ?_⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun x => Subtype.ext (e.apply_symm_apply _) }
  · have := mem_centralizer_singleton_iff.1 x.2
    rw [mem_centralizer_singleton_iff]
    rw [← map_mul, ← map_mul, this]
  · have := mem_centralizer_singleton_iff.1 x.2
    rw [mem_centralizer_singleton_iff]
    apply e.injective
    rw [map_mul, map_mul, e.apply_symm_apply]
    exact this

end CFSG.LeanEval.Ore.BP
