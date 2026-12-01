module

public import LeanEval.Ore.Sporadic.MLoc.BigPair.G19Fix
public import Mathlib.GroupTheory.Transfer
public import CFSG.ClassicalInvolution.Q3.Q3ZBOdd

/-!
# GW-light, cyclic case

`G` finite, every involution has `|C(s)| ∣ 4`, conjugate involutions have product of order `≤ 6`
(the 2A transposition bound).  If a Sylow 2-subgroup is cyclic (and nontrivial), `G` has no element
of prime order `q ≥ 7`: Burnside gives a normal 2-complement `N ∋ x`, an involution
`s` normalises a Sylow `q`-subgroup `R` of `N` (odd count), acts on it without fixed points, hence
inverts it, and `s · s^r = r^{-2}` has order `q`.
-/

public section

namespace CFSG.LeanEval.Ore.M.BigPair

open Subgroup

variable {G : Type*} [Group G] [Finite G]

/-- an element of `C(s)` of order coprime to `|C(s)|`-bound `4` is trivial -/
theorem eq_one_of_commute_of_coprime {s v : G} (hcent : Nat.card (centralizer {s}) ∣ 4)
    (hv : v * s = s * v) (hodd : Odd (orderOf v)) : v = 1 := by
  have hmem : v ∈ centralizer ({s} : Set G) := by
    rw [mem_centralizer_singleton_iff]; exact hv
  have h1 : orderOf v ∣ 4 := by
    have := Subgroup.orderOf_dvd_natCard (centralizer ({s} : Set G)) hmem
    exact this.trans hcent
  have h2 : orderOf v ∣ 1 := by
    have hc : Nat.Coprime (orderOf v) 4 := by
      have : Nat.Coprime (orderOf v) 2 := hodd.coprime_two_right
      simpa using this.pow_right 2
    exact (Nat.Coprime.eq_one_of_dvd hc h1) ▸ dvd_rfl
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h2)

/-- an involution `s` with `|C(s)| ∣ 4` normalising a subgroup `S` of odd order inverts `S` -/
theorem inverts_of_normalizes {s : G} (hs : orderOf s = 2)
    (hcent : Nat.card (centralizer {s}) ∣ 4) (S : Subgroup G) (hSodd : Odd (Nat.card S))
    (hSs : ∀ v ∈ S, s * v * s⁻¹ ∈ S) : ∀ v ∈ S, s * v * s⁻¹ = v⁻¹ := by
  have hss : s * s = 1 := by rw [← sq, ← hs, pow_orderOf_eq_one]
  have hsinv : s⁻¹ = s := inv_eq_of_mul_eq_one_right hss
  have hkey : ∀ v : G, s * (s * v * s⁻¹) * s⁻¹ = v := by
    intro v
    rw [hsinv]
    calc s * (s * v * s) * s = (s * s) * v * (s * s) := by group
      _ = v := by rw [hss]; group
  have hfpf : ∀ v ∈ S, s * v * s⁻¹ = v → v = 1 := by
    intro v hv hfix
    have hodd : Odd (orderOf v) := by
      have h := Subgroup.orderOf_dvd_natCard S hv
      exact Odd.of_dvd_nat hSodd h
    refine eq_one_of_commute_of_coprime hcent ?_ hodd
    calc v * s = s * v * s⁻¹ * s := by rw [hfix]
      _ = s * v := by group
  let φ : S ≃* S :=
    { toFun := fun v => ⟨s * v * s⁻¹, hSs v v.2⟩
      invFun := fun v => ⟨s * v * s⁻¹, hSs v v.2⟩
      left_inv := fun v => Subtype.ext (hkey v)
      right_inv := fun v => Subtype.ext (hkey v)
      map_mul' := fun a b => by ext; simp only [Subgroup.coe_mul]; group }
  have hinv := CFSG.ClassicalInvolution.Q3.Q3ZB.fpf_inverts φ
    (fun v => Subtype.ext (hkey v))
    (fun v hv => Subtype.ext (hfpf v v.2 (congrArg Subtype.val hv)))
  intro v hv
  have := congrArg Subtype.val (hinv ⟨v, hv⟩)
  simpa [φ] using this

theorem false_of_cyclic_sylow
    (hcent : ∀ s : G, orderOf s = 2 → Nat.card (centralizer {s}) ∣ 4)
    (h2A : ∀ s t : G, orderOf s = 2 → IsConj s t → orderOf (s * t) ≤ 6)
    (T : Sylow 2 G) (hT : IsCyclic T) (h2 : 2 ∣ Nat.card G)
    {x : G} {q : ℕ} (hq : q.Prime) (hq7 : 7 ≤ q)
    (hx : orderOf x = q) : False := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact q.Prime := ⟨hq⟩
  have hmin : (Nat.card G).minFac = 2 := (Nat.minFac_eq_two_iff _).2 h2
  have hNC := IsCyclic.normalizer_le_centralizer hmin hT
  set N := (MonoidHom.transferSylow T hNC).ker with hNdef
  have hcomp : IsComplement' N T := MonoidHom.ker_transferSylow_isComplement' T hNC
  have hNn : N.Normal := MonoidHom.normal_ker _
  have hNodd : ¬ 2 ∣ Nat.card N := by
    rw [← hcomp.index_eq_card]; exact T.not_dvd_index
  -- x ∈ N
  obtain ⟨k, hk⟩ := T.isPGroup.exists_card_eq
  have hxN : x ∈ N := by
    have hq2' : q ≠ 2 := by omega
    have h1 : orderOf (QuotientGroup.mk x : G ⧸ N) ∣ q := hx ▸ orderOf_map_dvd (QuotientGroup.mk' N) x
    have h2' : orderOf (QuotientGroup.mk x : G ⧸ N) ∣ 2 ^ k := by
      rw [← hk, ← hcomp.symm.index_eq_card, Subgroup.index]
      exact orderOf_dvd_natCard _
    have hcop : Nat.Coprime q (2 ^ k) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes hq Nat.prime_two).2 hq2')
    have : orderOf (QuotientGroup.mk x : G ⧸ N) = 1 :=
      Nat.eq_one_of_dvd_coprimes hcop h1 h2'
    exact (QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp this)
  -- an involution of `T`
  have hT2 : 2 ∣ Nat.card T := by
    have := hcomp.card_mul
    rw [← this] at h2
    exact (Nat.Prime.dvd_mul Nat.prime_two).mp h2 |>.resolve_left hNodd
  obtain ⟨s0, hs0⟩ := exists_prime_orderOf_dvd_card' (G := T) 2 hT2
  set s : G := (s0 : G)
  have hs : orderOf s = 2 := by rw [← hs0]; exact Subgroup.orderOf_coe s0
  have hss : s * s = 1 := by rw [← sq, ← hs, pow_orderOf_eq_one]
  have hsinv : s⁻¹ = s := inv_eq_of_mul_eq_one_right hss
  -- a Sylow `q`-subgroup of `N` normalised by `s`
  have hcountN : ¬ 2 ∣ Nat.card (Sylow q N) := by
    intro hd
    obtain ⟨R0⟩ : Nonempty (Sylow q N) := inferInstance
    exact hNodd (hd.trans ((Sylow.card_dvd_index R0).trans (Subgroup.index_dvd_card _)))
  obtain ⟨R, hR⟩ := exists_fixed_sylow N (p := q) (r := 2) (k := 1) (g := s) (by simpa using hs)
    hcountN
  set R' : Subgroup G := (R : Subgroup N).map N.subtype with hR'def
  have hRs : ∀ v ∈ R', s * v * s⁻¹ ∈ R' := by
    rintro _ ⟨n, hn, rfl⟩
    simpa using hR 1 n hn
  -- `|R'| = q`
  have hqN : q ∣ Nat.card N := by
    have := Subgroup.orderOf_dvd_natCard N hxN
    rwa [hx] at this
  have e : Nat.card R' = Nat.card (R : Subgroup N) :=
    Nat.card_congr ((R : Subgroup N).equivMapOfInjective N.subtype N.subtype_injective).toEquiv.symm
  obtain ⟨m, hm⟩ := R.isPGroup.exists_card_eq
  have hqR : q ∣ Nat.card R' := by
    rw [e]; simpa using R.pow_dvd_card_of_pow_dvd_card (n := 1) (by simpa using hqN)
  -- `s` acts on `R'` without fixed points, hence inverts it
  have hRodd : Odd (Nat.card R') := by rw [e, hm]; exact (hq.odd_of_ne_two (by omega)).pow
  have hinvR := inverts_of_normalizes hs (hcent s hs) R' hRodd hRs
  -- an element `r ∈ R'` of order `q`, and the product `s · r s r⁻¹ = r⁻²`
  obtain ⟨r0, hr0⟩ := exists_prime_orderOf_dvd_card' (G := R') q hqR
  set r : G := (r0 : G)
  have hr : orderOf r = q := by rw [← hr0]; exact Subgroup.orderOf_coe r0
  have hsr : s * r * s⁻¹ = r⁻¹ := hinvR r r0.2
  have hconj : IsConj s (r * s * r⁻¹) := isConj_iff.mpr ⟨r, rfl⟩
  have hprod : s * (r * s * r⁻¹) = (r ^ 2)⁻¹ := by
    calc s * (r * s * r⁻¹) = (s * r * s⁻¹) * r⁻¹ := by rw [hsinv]; group
      _ = (r ^ 2)⁻¹ := by rw [hsr]; group
  have hord : orderOf (s * (r * s * r⁻¹)) = q := by
    have hcop2 : Nat.Coprime (orderOf r) 2 := by
      rw [hr]; exact (Nat.coprime_primes hq Nat.prime_two).2 (by omega)
    rw [hprod, orderOf_inv, hcop2.orderOf_pow, hr]
  have := h2A s _ hs hconj
  omega

end CFSG.LeanEval.Ore.M.BigPair
