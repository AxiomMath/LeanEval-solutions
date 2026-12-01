module

public import LeanEval.Ore.Sporadic.M3B.SylowFus
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Coset.Card

/-!
# L3B: lifting a Sylow-`p` conjugacy through a normal `p'`-subgroup

`lift_conj`: if `N ⊴ G` has order prime to `p`, and `y, z` have order `p` with `z y⁻¹ ∈ N`, then
`z` is conjugate (by an element of `⟨y⟩ N`) to a generator power of `⟨y⟩`.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.M3B

variable {G : Type*} [Group G]

/-- If `p ∤ |N|` for normal `N`, then `p²` does not divide `|⟨y⟩ N|` for `y` of order `p`. -/
theorem sylow_sup_not_dvd [Finite G] {N : Subgroup G} [N.Normal] {p : ℕ} (hp : p.Prime)
    (hN : ¬ p ∣ Nat.card N) {y : G} (hy : orderOf y = p) :
    ¬ p ^ 2 ∣ Nat.card (Subgroup.zpowers y ⊔ N : Subgroup G) := by
  set S : Subgroup G := Subgroup.zpowers y ⊔ N with hS
  have hle : N ≤ S := le_sup_right
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (N.subgroupOf S)
  have h2 : Nat.card (N.subgroupOf S) = Nat.card N :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
  have h3 : Nat.card (S ⧸ N.subgroupOf S) =
      Nat.card (Subgroup.zpowers y ⧸ N.subgroupOf (Subgroup.zpowers y)) :=
    Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalQuotient (Subgroup.zpowers y) N).toEquiv.symm
  have h4 : Nat.card (Subgroup.zpowers y ⧸ N.subgroupOf (Subgroup.zpowers y)) ∣ p := by
    have := Subgroup.card_quotient_dvd_card (N.subgroupOf (Subgroup.zpowers y))
    rwa [Nat.card_zpowers, hy] at this
  rw [h1, h2, h3]
  intro hdvd
  have hcop : Nat.Coprime (p ^ 2) (Nat.card N) :=
    Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hN)
  have h5 := hcop.dvd_of_dvd_mul_right hdvd
  have h6 := h5.trans h4
  have : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos h6
  nlinarith [hp.two_le]

/-- Order-`p` elements `y, z` congruent modulo a normal `p'`-subgroup `N` are conjugate in `⟨y⟩N` up
to a unit power: `h z h⁻¹ = y^k` with `p ∤ k`. -/
theorem lift_conj [Finite G] {N : Subgroup G} [N.Normal] {p : ℕ} (hp : p.Prime)
    (hN : ¬ p ∣ Nat.card N) {y z : G} (hy : orderOf y = p) (hz : orderOf z = p)
    (hyz : z * y⁻¹ ∈ N) :
    ∃ h ∈ (Subgroup.zpowers y ⊔ N : Subgroup G), ∃ k : ℤ, ¬ (p : ℤ) ∣ k ∧ h * z * h⁻¹ = y ^ k := by
  have hyS : y ∈ (Subgroup.zpowers y ⊔ N : Subgroup G) :=
    (le_sup_left : Subgroup.zpowers y ≤ Subgroup.zpowers y ⊔ N) (Subgroup.mem_zpowers y)
  have hzS : z ∈ (Subgroup.zpowers y ⊔ N : Subgroup G) := by
    have : z = (z * y⁻¹) * y := by group
    rw [this]
    exact Subgroup.mul_mem _
      ((le_sup_right : N ≤ Subgroup.zpowers y ⊔ N) hyz) hyS
  exact sylow_fusion_sub hp (sylow_sup_not_dvd hp hN hy) hyS hzS hy hz

end CFSG.LeanEval.Ore.M3B
