module

public import LeanEval.Ore.Sporadic.MLoc.BigPair.G19V4a
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.FinalTheorem
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.PSL2Cardinality
public import CFSG.Walter.PSL2Facts.Odd
public import CFSG.LocalAnalysis.UniquenessCase.UC22L3LinPGL

/-!
# GW-light, Klein-four case

`G` finite with a Klein four Sylow 2-subgroup and `|C(s)| ∣ 4` for every involution `s`.  Then `G`
has no element of prime order `q ≥ 7`.  Gorenstein–Walter (`O(G) = 1`): `G` is a 2-group (no),
`A7` (Sylow of order 8, no), or has a normal subgroup `L` of odd index `≅ PGL2(q)` (8 divides the
order, no) or `PSL2(q)`; there `|C_L(t)| = q ∓ 1 ≤ 4` forces `q ∈ {3,5}`, so `|L| ∣ 60` and an
element `x` of order `q ≥ 7` normalises a Sylow 2-subgroup `P` of `L` (`q ∤ |Syl₂(L)|`), hence
centralises it (`|P| ≤ 4 < q`), hence commutes with an involution: impossible.
-/

public section

namespace CFSG.LeanEval.Ore.M.BigPair

open Subgroup CFSG.GorensteinWalter

variable {G : Type} [Group G] [Finite G]

/-- `8 ∣ |PGL₂(K)|` for a finite field of odd order -/
theorem eight_dvd_card_pgl2 (K : Type) [Field K] [Finite K] (hK : IsOddPrimePower (Nat.card K)) :
    8 ∣ Nat.card (PGL2 K) := by
  letI : Fintype K := Fintype.ofFinite K
  have h := CFSG.LocalAnalysis.UniquenessCase.UC22.L3Lin.card_pgl_two_mul (F := K)
  obtain ⟨p, n, hp, hpodd, hn, hcard⟩ := hK
  have hodd : Odd (Fintype.card K) := by
    rw [← Nat.card_eq_fintype_card, hcard]; exact hpodd.pow
  obtain ⟨m, hm⟩ := hodd
  have hm1 : 1 ≤ m := by
    have : 3 ≤ Fintype.card K := by
      rw [← Nat.card_eq_fintype_card, hcard]
      have h3 : 3 ≤ p := by
        rcases hp.eq_two_or_odd' with h2 | h2
        · subst h2; exact absurd hpodd (by decide)
        · obtain ⟨k, hk⟩ := h2; have := hp.two_le; omega
      calc 3 ≤ p := h3
        _ ≤ p ^ n := Nat.le_self_pow (by omega) p
    omega
  rw [hm] at h
  have e1 : 2 * m + 1 - 1 = 2 * m := by omega
  have e2 : (2 * m + 1) ^ 2 - 1 = 4 * (m * (m + 1)) := by
    have : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
    omega
  have e3 : (2 * m + 1) ^ 2 - (2 * m + 1) = 2 * m * (2 * m + 1) := by
    have : (2 * m + 1) ^ 2 = 2 * m * (2 * m + 1) + (2 * m + 1) := by ring
    omega
  rw [e1, e2, e3] at h
  have hc : Nat.card (PGL2 K) = 4 * (m * (m + 1)) * (2 * m + 1) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 * m by omega)
    rw [h]; ring
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self m
  rw [hc, hk]
  exact ⟨k * (2 * m + 1), by ring⟩

/-- the `PSL₂` branch: `L₀ ⊴ G` of odd index with `4 ∣ |L₀|`, `8 ∤ |L₀|`, `L₀ ≅ PSL₂(K)` -/
theorem false_of_psl2
    (hcent : ∀ s : G, orderOf s = 2 → Nat.card (centralizer {s}) ∣ 4)
    {x : G} {q : ℕ} (hq : q.Prime) (hq7 : 7 ≤ q) (hx : orderOf x = q)
    (L0 : Subgroup G) [L0.Normal] (h4L : 4 ∣ Nat.card L0) (h8L : ¬ 8 ∣ Nat.card L0)
    (K : Type) [Field K] [Finite K] (hK : IsOddPrimePower (Nat.card K)) (f : L0 ≃* PSL2 K) :
    False := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact q.Prime := ⟨hq⟩
  have hxne : x ≠ 1 := by rintro rfl; rw [orderOf_one] at hx; exact hq.ne_one hx.symm
  -- an involution of `L₀` and its centraliser in `PSL₂(K)`
  obtain ⟨s0, hs0⟩ := exists_prime_orderOf_dvd_card' (G := L0) 2 (dvd_trans (by norm_num) h4L)
  have hs : orderOf (s0 : G) = 2 := by rw [← hs0]; exact Subgroup.orderOf_coe s0
  have ht : orderOf (f s0) = 2 := by rw [MulEquiv.orderOf_eq, hs0]
  have hCle : Nat.card (centralizer ({f s0} : Set (PSL2 K))) ≤ 4 := by
    have hinj : Function.Injective (fun c : centralizer ({f s0} : Set (PSL2 K)) =>
        (⟨((f.symm c : L0) : G), by
          rw [mem_centralizer_singleton_iff]
          have h := mem_centralizer_singleton_iff.mp c.2
          have h' := congrArg (fun z => ((f.symm z : L0) : G)) h
          simpa using h'⟩ : centralizer ({(s0 : G)} : Set G))) := by
      intro a b hab
      have := congrArg (fun z : centralizer ({(s0 : G)} : Set G) => (z : G)) hab
      exact Subtype.ext (f.symm.injective (Subtype.ext this))
    exact (Nat.card_le_card_of_injective _ hinj).trans
      (Nat.le_of_dvd (by norm_num) (hcent _ hs))
  obtain ⟨p, n, hp, hpodd, hn, hcard⟩ := hK
  haveI : Fact p.Prime := ⟨hp⟩
  have hc := CFSG.Walter.psl2_centralizer_involution K hcard hpodd (by omega) ht
  have hQodd : Odd (p ^ n) := hpodd.pow
  have hQ3 : 3 ≤ p ^ n := by
    have h3 : 3 ≤ p := by
      rcases hp.eq_two_or_odd' with h2 | h2
      · subst h2; exact absurd hpodd (by decide)
      · obtain ⟨k, hk⟩ := h2; have := hp.two_le; omega
    exact h3.trans (Nat.le_self_pow (by omega) p)
  have hQ5 : p ^ n ≤ 5 := by
    obtain ⟨k, hk⟩ := hQodd
    rcases (by omega : p ^ n % 4 = 1 ∨ p ^ n % 4 = 3) with h | h
    · have := (hc.1 h).1; rw [this] at hCle; omega
    · have := (hc.2 h).1; rw [this] at hCle; omega
  have hL60 : Nat.card L0 ∣ 60 := by
    rw [Nat.card_congr f.toEquiv, psl2_card_formula K ⟨p, n, hp, hpodd, hn, hcard⟩, hcard]
    obtain ⟨k, hk⟩ := hQodd
    rcases (by omega : p ^ n = 3 ∨ p ^ n = 5) with h | h <;> rw [h] <;> norm_num
  -- `x` normalises a Sylow 2-subgroup of `L₀`
  have hsyl : ¬ q ∣ Nat.card (Sylow 2 L0) := by
    intro hd
    obtain ⟨P0⟩ : Nonempty (Sylow 2 L0) := inferInstance
    have h60 : q ∣ 60 :=
      hd.trans ((Sylow.card_dvd_index P0).trans ((Subgroup.index_dvd_card _).trans hL60))
    have hle : q ≤ 60 := Nat.le_of_dvd (by norm_num) h60
    interval_cases q <;> revert hq h60 <;> decide
  obtain ⟨P, hP⟩ := exists_fixed_sylow L0 (p := 2) (r := q) (k := 1) (g := x) (by simpa using hx)
    hsyl
  set S' : Subgroup G := (P : Subgroup L0).map L0.subtype
  have hS'card : Nat.card S' = Nat.card (P : Subgroup L0) :=
    Nat.card_congr ((P : Subgroup L0).equivMapOfInjective L0.subtype L0.subtype_injective).toEquiv.symm
  have hP4 : Nat.card S' ≤ 4 := by
    rw [hS'card]
    obtain ⟨m, hm⟩ := P.isPGroup.exists_card_eq
    have hdvd : Nat.card (P : Subgroup L0) ∣ Nat.card L0 := Subgroup.card_subgroup_dvd_card _
    rw [hm] at hdvd ⊢
    have : m ≤ 2 := by
      by_contra hc
      exact h8L ((pow_dvd_pow 2 (show 3 ≤ m by omega)).trans hdvd)
    calc 2 ^ m ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) this
      _ = 4 := by norm_num
  have hP2 : 2 ∣ Nat.card S' := by
    rw [hS'card]
    simpa using P.pow_dvd_card_of_pow_dvd_card (n := 1) (by simpa using dvd_trans (by norm_num) h4L)
  obtain ⟨t0, ht0⟩ := exists_prime_orderOf_dvd_card' (G := S') 2 hP2
  have ht0' : orderOf (t0 : G) = 2 := by rw [← ht0]; exact Subgroup.orderOf_coe t0
  have hnorm : ∀ i : ℤ, ∀ t ∈ S', x ^ i * t * (x ^ i)⁻¹ ∈ S' := by
    rintro i _ ⟨n, hn, rfl⟩
    exact hP i n hn
  have hcomm := commute_of_normalizes_small hq hx S' hnorm (by omega) t0.2
  have hodd : Odd (orderOf x) := by rw [hx]; exact hq.odd_of_ne_two (by omega)
  exact hxne (eq_one_of_commute_of_coprime (hcent _ ht0') hcomm hodd)

theorem false_of_klein_sylow
    (hcent : ∀ s : G, orderOf s = 2 → Nat.card (centralizer {s}) ∣ 4)
    (T : Sylow 2 G) (h4 : Nat.card T = 4) (hnc : ¬ IsCyclic T)
    {x : G} {q : ℕ} (hq : q.Prime) (hq7 : 7 ≤ q) (hx : orderOf x = q) : False := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : IsKleinFour T := isKleinFour_of_card (T : Subgroup G) h4 hnc
  have hD := hasDihedralSylowTwo_of_klein T
  have hX := pPrimeCore_eq_bot_of_klein hcent (T : Subgroup G)
  have h8 : ¬ 8 ∣ Nat.card G := by
    intro h
    have := T.pow_dvd_card_of_pow_dvd_card (n := 3) (by simpa using h)
    rw [h4] at this; norm_num at this
  have h4G : 4 ∣ Nat.card G := h4 ▸ Subgroup.card_subgroup_dvd_card _
  have hxne : x ≠ 1 := by rintro rfl; rw [orderOf_one] at hx; exact hq.ne_one hx.symm
  let e : G ⧸ CFSG.pPrimeCore 2 G ≃* G :=
    (QuotientGroup.quotientMulEquivOfEq hX).trans QuotientGroup.quotientBot
  rcases gorensteinWalter G hD with ⟨_, h2⟩ | ⟨_, ⟨e7⟩⟩ | ⟨_, K, hK, L, hLn, hLi, hmodel⟩
  · -- `G` is a 2-group
    have hG : IsPGroup 2 G := h2.of_equiv e
    obtain ⟨n, hn⟩ := hG x
    have : q ∣ 2 ^ n := hx ▸ orderOf_dvd_of_pow_eq_one hn
    have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow this)
    omega
  · -- `G ≅ A₇`
    have hc : Nat.card G = 2520 := by
      rw [Nat.card_congr (e.symm.trans e7).toEquiv, Nat.card_eq_fintype_card,
        card_alternatingGroup, Fintype.card_fin]
      decide
    exact h8 (hc ▸ by norm_num)
  · -- a normal subgroup `L₀` of odd index, `≅ PSL₂(K)` or `PGL₂(K)`
    set L0 : Subgroup G := L.map e.toMonoidHom with hL0
    haveI hL0n : L0.Normal := hLn.map e.toMonoidHom e.surjective
    have hL0i : Odd L0.index := by
      rw [hL0, Subgroup.index_map_of_bijective e.bijective]; exact hLi
    let eL : L ≃* L0 := L.equivMapOfInjective e.toMonoidHom e.injective
    have hmul := L0.card_mul_index
    have h4L : 4 ∣ Nat.card L0 := by
      have hcop : Nat.Coprime 4 L0.index :=
        Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr hL0i) |>.symm.symm
      exact hcop.dvd_of_dvd_mul_right (hmul ▸ h4G)
    have h8L : ¬ 8 ∣ Nat.card L0 := fun h => h8 (h.trans (Subgroup.card_subgroup_dvd_card _))
    rcases hmodel with ⟨⟨e2⟩⟩ | ⟨⟨e2⟩⟩
    swap
    · -- `PGL₂(K)`
      have := eight_dvd_card_pgl2 K hK
      rw [← Nat.card_congr (eL.symm.trans e2).toEquiv] at this
      exact h8L this
    · exact false_of_psl2 hcent hq hq7 hx L0 h4L h8L K hK (eL.symm.trans e2)

end CFSG.LeanEval.Ore.M.BigPair
