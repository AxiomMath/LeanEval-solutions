module

public import LeanEval.Ore.Sporadic.MLoc.BigPair.NormLemma
public import LeanEval.Ore.Sporadic.MLoc.BigPair.OrbitLemma

/-!
# The orbit route (L3 application)

A word `g y g⁻¹ = y^k` with `r ∣ ord k`, and a `q`-element commuting with `y` where `q^d ≢ 1 (mod r)`
for `d = 1, 2, 3` (and `q⁴ ∤ |G|`), give commuting elements of orders `r` and `q`.
-/

public section

namespace CFSG.LeanEval.Ore.M.BigPair

theorem orderOf_pow_prime_pred {G : Type*} [Group G] {a : G} {r e : ℕ} (hr : r.Prime)
    (ha : orderOf a = r ^ e) (he : e ≠ 0) : orderOf (a ^ (r ^ (e - 1))) = r := by
  rw [orderOf_pow' _ (pow_ne_zero _ hr.ne_zero), ha, Nat.gcd_eq_right (pow_dvd_pow r (by omega))]
  have : r ^ e = r * r ^ (e - 1) := by rw [← pow_succ']; congr 1; omega
  rw [this, Nat.mul_div_cancel _ (pow_pos hr.pos _)]

theorem pow_conj_mem {G : Type*} [Group G] {a : G} {S : Subgroup G}
    (ha : ∀ s ∈ S, a * s * a⁻¹ ∈ S) (t : ℕ) : ∀ s ∈ S, a ^ t * s * (a ^ t)⁻¹ ∈ S := by
  induction t with
  | zero => simp
  | succ t ih =>
    intro s hs
    have := ha _ (ih s hs)
    simpa [pow_succ', mul_assoc] using this

theorem exists_orders_commute_orbit {G : Type*} [Group G] [Finite G] {y : G} {p q r : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hp : orderOf y = p)
    (hq4 : ¬ q ^ 4 ∣ Nat.card G) (hmod : ∀ d, 1 ≤ d → d < 4 → ¬ q ^ d ≡ 1 [MOD r])
    {x : G} (hx : orderOf x = q) (hxy : Commute x y) {g : G} {k : ℕ}
    (hg : g * y * g⁻¹ = y ^ k) (hrk : r ∣ orderOf (k : ZMod p)) :
    ∃ u v : G, orderOf u = r ∧ orderOf v = q ∧ Commute u v := by
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : Fact r.Prime := ⟨hr⟩
  set C := Subgroup.centralizer ({y} : Set G) with hC
  have hmemC : ∀ z, z ∈ C ↔ Commute z y := by
    intro z; rw [hC, Subgroup.mem_centralizer_singleton_iff]
    exact Iff.rfl
  have hdvd : q ∣ Nat.card C := by
    have h1 : orderOf (⟨x, (hmemC x).2 hxy⟩ : C) = q := (Subgroup.orderOf_coe _).symm.trans hx
    have h2 := orderOf_dvd_natCard (⟨x, (hmemC x).2 hxy⟩ : C)
    rwa [h1] at h2
  obtain ⟨S0⟩ : Nonempty (Sylow q C) := inferInstance
  set S : Subgroup G := S0.toSubgroup.map C.subtype with hSdef
  have hSC : ∀ s ∈ S, Commute s y := by
    rintro _ ⟨s, -, rfl⟩
    exact (hmemC _).1 s.2
  have hd1 : 1 ≤ (Nat.card C).factorization q :=
    (hq.dvd_iff_one_le_factorization Nat.card_pos.ne').1 hdvd
  have hd4 : (Nat.card C).factorization q < 4 := by
    by_contra h
    have h3 : q ^ 4 ∣ Nat.card C := (Nat.Prime.pow_dvd_iff_le_factorization hq Nat.card_pos.ne').2
      (by omega)
    exact hq4 (h3.trans (Subgroup.card_subgroup_dvd_card C))
  have hScard : Nat.card S = q ^ (Nat.card C).factorization q := by
    rw [hSdef, Subgroup.card_map_of_injective C.subtype_injective, S0.card_eq_multiplicity]
  obtain ⟨g', hg'y, hg'S⟩ := exists_normalizing_elem_sylow (q := q) hScard hSC hg
  have hm0 : orderOf g' ≠ 0 := (orderOf_pos g').ne'
  obtain ⟨e, t, hrt, hmt⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 r hr.ne_one
  have ht0 : t ≠ 0 := by rintro rfl; apply hm0; rw [hmt, mul_zero]
  set a := g' ^ t with ha
  have hao : orderOf a = r ^ e := by
    rw [ha, orderOf_pow' _ ht0, hmt, Nat.gcd_eq_right (dvd_mul_left t _),
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero ht0)]
  have hay : a * y * a⁻¹ = y ^ (k ^ t) := conj_pow_pow hg'y t
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [pow_zero, orderOf_eq_one_iff] at hao
    rw [hao] at hay
    simp only [one_mul, inv_one, mul_one] at hay
    have h2 : y ^ 1 = y ^ (k ^ t) := by rw [pow_one]; exact hay
    rw [pow_eq_pow_iff_modEq, hp] at h2
    have h3 := (ZMod.natCast_eq_natCast_iff _ _ _).2 h2
    have : orderOf (k : ZMod p) ∣ t := by
      apply orderOf_dvd_of_pow_eq_one
      simpa using h3.symm
    exact hrt (hrk.trans this)
  have hSa : ∀ s ∈ S, a * s * a⁻¹ ∈ S := pow_conj_mem hg'S t
  have hmodS : ¬ Nat.card S ≡ 1 [MOD r] := by
    rw [hScard]; exact hmod _ hd1 hd4
  haveI : Finite S := inferInstance
  obtain ⟨s, hsS, hs1, hcomm⟩ := exists_ne_one_commute hao hSa hmodS
  have hso : orderOf s ∣ q ^ (Nat.card C).factorization q := by
    have h1 : orderOf (⟨s, hsS⟩ : S) = orderOf s := (Subgroup.orderOf_coe _).symm
    have h2 := orderOf_dvd_natCard (⟨s, hsS⟩ : S)
    rwa [h1, hScard] at h2
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hq).1 hso
  have hi0 : i ≠ 0 := by
    rintro rfl
    rw [pow_zero, orderOf_eq_one_iff] at hi
    exact hs1 hi
  exact ⟨a ^ (r ^ (e - 1)), s ^ (q ^ (i - 1)), orderOf_pow_prime_pred hr hao he0,
    orderOf_pow_prime_pred hq hi hi0, (show Commute a s from hcomm).pow_pow _ _⟩

end CFSG.LeanEval.Ore.M.BigPair
