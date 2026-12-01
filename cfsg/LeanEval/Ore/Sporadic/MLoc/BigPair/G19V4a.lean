module

public import LeanEval.Ore.Sporadic.MLoc.BigPair.G19Cyc
public import Mathlib.GroupTheory.SpecificGroups.KleinFour
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Classification

/-!
# GW-light, Klein-four case: preliminaries

A non-cyclic Sylow 2-subgroup of order 4 is a Klein four group, so `G` has dihedral Sylow
2-subgroups (`DihedralGroup 2`); if moreover every involution has `|C(s)| ∣ 4`, then
`O(G) = pPrimeCore 2 G = 1` (each involution inverts `O(G)`, so the product of two distinct ones
both inverts and centralises it).
-/

public section

namespace CFSG.LeanEval.Ore.M.BigPair

open Subgroup

variable {G : Type*} [Group G] [Finite G]

theorem isKleinFour_of_card (T : Subgroup G) (h4 : Nat.card T = 4) (hnc : ¬ IsCyclic T) :
    IsKleinFour T := by
  have hsq : ∀ t : T, t ^ 2 = 1 := by
    intro t
    have hd : orderOf t ∣ 2 ^ 2 := by
      have := orderOf_dvd_natCard t; rw [h4] at this; simpa using this
    obtain ⟨j, hj, hjt⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have hj2 : j ≠ 2 := by
      rintro rfl
      exact hnc (isCyclic_of_orderOf_eq_card t (by rw [hjt, h4]; norm_num))
    have : orderOf t ∣ 2 := by
      rw [hjt]; interval_cases j <;> simp_all
    exact orderOf_dvd_iff_pow_eq_one.mp this
  refine ⟨h4, ?_⟩
  have hd : Monoid.exponent T ∣ 2 := Monoid.exponent_dvd_of_forall_pow_eq_one hsq
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
  · exfalso
    have hall : ∀ t : T, t = 1 := fun t => by
      have := Monoid.pow_exponent_eq_one t; rwa [h, pow_one] at this
    have : Subsingleton T := ⟨fun a b => by rw [hall a, hall b]⟩
    have := Finite.card_le_one_iff_subsingleton.mpr this
    omega
  · exact h

theorem hasDihedralSylowTwo_of_klein (T : Sylow 2 G) [IsKleinFour T] :
    CFSG.GorensteinWalter.HasDihedralSylowTwo G := by
  intro S
  refine ⟨1, le_rfl, ⟨(Sylow.equiv S T).trans ?_⟩⟩
  have hc : Nat.card T = Nat.card (DihedralGroup (2 ^ 1)) := by
    rw [IsKleinFour.card_four, DihedralGroup.nat_card]; norm_num
  let e0 : T ≃ DihedralGroup (2 ^ 1) := Classical.choice (Finite.card_eq.mp hc)
  let e : T ≃ DihedralGroup (2 ^ 1) := e0.trans (Equiv.swap (e0 1) 1)
  have he : e 1 = 1 := by simp [e]
  haveI : IsKleinFour (DihedralGroup (2 ^ 1)) := DihedralGroup.instIsKleinFourOfNatNat
  exact IsKleinFour.mulEquiv e he

theorem pPrimeCore_eq_bot_of_klein
    (hcent : ∀ s : G, orderOf s = 2 → Nat.card (centralizer {s}) ∣ 4)
    (T : Subgroup G) [IsKleinFour T] : CFSG.pPrimeCore 2 G = ⊥ := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set X := CFSG.pPrimeCore 2 G
  haveI hXn : X.Normal := CFSG.pPrimeCore_normal
  have hXodd : Odd (Nat.card X) := by
    have := (CFSG.pPrimeCore_coprime_card (p := 2) (G := G))
    exact (Nat.coprime_two_left.mp this)
  -- two distinct involutions of `T`
  haveI : Nontrivial T :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [IsKleinFour.card_four]; norm_num)
  obtain ⟨a, ha⟩ := exists_ne (1 : T)
  obtain ⟨b, hb1, hba⟩ : ∃ b : T, b ≠ 1 ∧ b ≠ a := by
    by_contra hcon
    push Not at hcon
    have hsub : (Set.univ : Set T) ⊆ {1, a} := by
      intro y _
      by_cases hy : y = 1
      · simp [hy]
      · simp [hcon y hy]
    have : Nat.card T ≤ 2 := by
      rw [← Set.ncard_univ]
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        ((Set.ncard_insert_le 1 {a}).trans (by rw [Set.ncard_singleton]))
    rw [IsKleinFour.card_four] at this
    omega
  have hord : ∀ t : T, t ≠ 1 → orderOf (t : G) = 2 := by
    intro t ht
    rw [Subgroup.orderOf_coe]
    exact orderOf_eq_prime (by rw [sq]; exact IsKleinFour.mul_self t) ht
  have hab : a * b ≠ 1 := by
    intro h
    apply hba
    have := IsKleinFour.mul_self a
    calc b = a * (a * b) := by rw [← mul_assoc, this, one_mul]
      _ = a := by rw [h, mul_one]
  have hX : ∀ v ∈ X, ∀ t : T, t ≠ 1 → (t : G) * v * (t : G)⁻¹ = v⁻¹ := fun v hv t ht =>
    inverts_of_normalizes (hord t ht) (hcent _ (hord t ht)) X hXodd
      (fun w hw => hXn.conj_mem w hw _) v hv
  rw [eq_bot_iff]
  intro v hv
  rw [Subgroup.mem_bot]
  have h1 := hX v hv (a * b) hab
  have h2 : ((a * b : T) : G) * v * ((a * b : T) : G)⁻¹ =
      (a : G) * ((b : G) * v * (b : G)⁻¹) * (a : G)⁻¹ := by
    simp only [Subgroup.coe_mul]; group
  rw [h2, hX v hv b hb1, ← inv_inv (a : G), ← mul_inv_rev, ← mul_inv_rev, inv_inv,
    ← mul_assoc, hX v hv a ha, inv_inv] at h1
  -- now `h1 : v = v⁻¹`
  have hv2 : v ^ 2 = 1 := by
    rw [sq]; nth_rewrite 2 [h1]; exact mul_inv_cancel v
  have hodd : Odd (orderOf v) := Odd.of_dvd_nat hXodd (Subgroup.orderOf_dvd_natCard X hv)
  have hd : orderOf v ∣ 2 := orderOf_dvd_of_pow_eq_one hv2
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
  · exact orderOf_eq_one_iff.mp h
  · rw [h] at hodd; exact absurd hodd (by decide)

end CFSG.LeanEval.Ore.M.BigPair
