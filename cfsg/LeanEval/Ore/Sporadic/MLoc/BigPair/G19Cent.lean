module

public import LeanEval.Ore.Sporadic.MLoc.BigPair.G19Main

/-!
# GW-light in an ambient group: no prime `≥ 7` in `C(y)`

`y` of odd prime order `p`, `p² ∤ |M|`.  `K = C(y)` has the central Sylow `<y>`, so (Burnside)
`K = <y> × L`; `L` contains every element of order prime to `p`, and for an involution `s ∈ L`,
`|C_L(s)| · p ∣ |C(s) ∩ C(y)|`.  Apply `no_large_prime_of_small_cent` to `L`.
-/

public section

namespace CFSG.LeanEval.Ore.M.BigPair

open Subgroup

theorem no_large_prime_in_centralizer {M : Type} [Group M] [Finite M] {y : M} {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hy : orderOf y = p) (hpp : ¬ p ^ 2 ∣ Nat.card M)
    (hcent : ∀ s : M, orderOf s = 2 → s * y = y * s →
      Nat.card (centralizer {s} ⊓ centralizer {y} : Subgroup M) ≤ 4 * p)
    (h2A : ∀ s t : M, orderOf s = 2 → s * y = y * s → IsConj s t → orderOf (s * t) ≤ 6)
    (hinv : ∃ s : M, orderOf s = 2 ∧ s * y = y * s)
    {x : M} (hxy : x * y = y * x) {q : ℕ} (hq : q.Prime) (hq7 : 7 ≤ q) (hqp : q ≠ p)
    (hx : orderOf x = q) : False := by
  haveI : Fact p.Prime := ⟨hp⟩
  set K : Subgroup M := centralizer {y} with hK
  have hyK : y ∈ K := by rw [mem_centralizer_singleton_iff]
  set y' : K := ⟨y, hyK⟩
  have hy'c : ∀ g : K, g * y' = y' * g := by
    intro g; apply Subtype.ext
    have := mem_centralizer_singleton_iff.mp g.2
    simpa using this
  have hy'ord : orderOf y' = p := by rw [← hy, ← Subgroup.orderOf_coe]
  -- `<y'>` is a Sylow `p`-subgroup of `K`
  have hpK : p ∣ Nat.card K := hy'ord ▸ orderOf_dvd_natCard y'
  have hKM : Nat.card K ∣ Nat.card M := Subgroup.card_subgroup_dvd_card K
  have hfac : (Nat.card K).factorization p = 1 := by
    have h1 : 1 ≤ (Nat.card K).factorization p :=
      (hp.dvd_iff_one_le_factorization Nat.card_pos.ne').mp hpK
    have h2 : (Nat.card K).factorization p < 2 := by
      by_contra hc
      exact hpp ((pow_dvd_pow p (by omega)).trans
        ((Nat.ordProj_dvd _ p).trans hKM) |> fun h => by
          exact (pow_dvd_pow p (by omega)).trans ((Nat.ordProj_dvd _ p).trans hKM))
    omega
  let P : Sylow p K := Sylow.ofCard (zpowers y') (by rw [Nat.card_zpowers, hy'ord, hfac, pow_one])
  have hPc : ∀ g : K, g ∈ centralizer (P : Set K) := by
    intro g
    rw [mem_centralizer_iff]
    intro h hh
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hh
    exact ((Commute.zpow_left (hy'c g).symm i)).eq
  have hNC : normalizer (P : Subgroup K) ≤ centralizer (P : Set K) := fun g _ => hPc g
  set L := (MonoidHom.transferSylow P hNC).ker
  have hcomp : IsComplement' L P := MonoidHom.ker_transferSylow_isComplement' P hNC
  have hLp : ¬ p ∣ Nat.card L := by rw [← hcomp.index_eq_card]; exact P.not_dvd_index
  have hPcard : Nat.card (P : Subgroup K) = p := by
    change Nat.card (zpowers y') = p; rw [Nat.card_zpowers, hy'ord]
  have hidx : L.index = p := by rw [hcomp.symm.index_eq_card, hPcard]
  -- elements of `K` of order prime to `p` lie in `L`
  have hmemL : ∀ g : K, ¬ p ∣ orderOf g → g ∈ L := by
    intro g hg
    have h1 : orderOf (QuotientGroup.mk g : K ⧸ L) ∣ orderOf g :=
      orderOf_map_dvd (QuotientGroup.mk' L) g
    have h2 : orderOf (QuotientGroup.mk g : K ⧸ L) ∣ p := by
      have := orderOf_dvd_natCard (QuotientGroup.mk g : K ⧸ L)
      rwa [← Subgroup.index, hidx] at this
    rcases (Nat.dvd_prime hp).mp h2 with h | h
    · exact (QuotientGroup.eq_one_iff g).mp (orderOf_eq_one_iff.mp h)
    · exact absurd (h ▸ h1) hg
  -- transfer the hypotheses to `L`
  have hord : ∀ l : L, orderOf ((l : K) : M) = orderOf l := fun l => by
    rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe]
  have hLcent : ∀ s : L, orderOf s = 2 → Nat.card (centralizer {s}) ∣ 4 := by
    intro s hs
    set H : Subgroup M := ((centralizer {s}).map L.subtype).map K.subtype
    have hHcard : Nat.card H = Nat.card (centralizer {s} : Subgroup L) := by
      rw [Subgroup.card_map_of_injective K.subtype_injective,
        Subgroup.card_map_of_injective L.subtype_injective]
    set D : Subgroup M := centralizer {((s : K) : M)} ⊓ centralizer {y}
    have hHD : H ≤ D := by
      rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      refine Subgroup.mem_inf.mpr ⟨?_, (c : K).2⟩
      rw [SetLike.mem_coe, mem_centralizer_singleton_iff] at hc
      rw [mem_centralizer_singleton_iff]
      have := congrArg (fun z : L => ((z : K) : M)) hc
      simpa using this
    have hyD : y ∈ D := Subgroup.mem_inf.mpr ⟨by
      rw [mem_centralizer_singleton_iff]
      exact (mem_centralizer_singleton_iff.mp (s : K).2).symm, by
      rw [mem_centralizer_singleton_iff]⟩
    have hpD : p ∣ Nat.card D := hy ▸ Subgroup.orderOf_dvd_natCard D hyD
    have hcop : Nat.Coprime (Nat.card H) p := by
      rw [hHcard]
      exact (Nat.Coprime.symm ((hp.coprime_iff_not_dvd).2
        (fun h => hLp (h.trans (Subgroup.card_subgroup_dvd_card _)))))
    have hmul : Nat.card H * p ∣ Nat.card D :=
      hcop.mul_dvd_of_dvd_of_dvd (Subgroup.card_dvd_of_le hHD) hpD
    have hDle := hcent _ (by rw [hord, hs]) (mem_centralizer_singleton_iff.mp (s : K).2)
    have hle : Nat.card H ≤ 4 := by
      have := (Nat.le_of_dvd Nat.card_pos hmul).trans hDle
      have hp0 : 0 < p := hp.pos
      nlinarith
    have hev : 2 ∣ Nat.card (centralizer {s} : Subgroup L) :=
      hs ▸ Subgroup.orderOf_dvd_natCard _ (mem_centralizer_singleton_iff.mpr rfl)
    rw [← hHcard] at hev ⊢
    have h0 : 0 < Nat.card H := Nat.card_pos
    interval_cases h : Nat.card H <;> omega
  have hL2A : ∀ s t : L, orderOf s = 2 → IsConj s t → orderOf (s * t) ≤ 6 := by
    intro s t hs hst
    have hst' : IsConj ((s : K) : M) ((t : K) : M) := by
      obtain ⟨c, hc⟩ := isConj_iff.mp hst
      refine isConj_iff.mpr ⟨((c : K) : M), ?_⟩
      rw [← hc]; simp
    have := h2A _ _ (by rw [hord, hs]) (mem_centralizer_singleton_iff.mp (s : K).2) hst'
    have e : ((s : K) : M) * ((t : K) : M) = (((s * t : L) : K) : M) := rfl
    rwa [e, hord] at this
  obtain ⟨s0, hs0, hs0y⟩ := hinv
  have hs0K : s0 ∈ K := by rw [mem_centralizer_singleton_iff]; exact hs0y
  have hs0L : (⟨s0, hs0K⟩ : K) ∈ L := hmemL _ (by
    rw [← Subgroup.orderOf_coe]; change ¬ p ∣ orderOf s0; rw [hs0]
    exact fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  have hL2 : 2 ∣ Nat.card L := by
    have := Subgroup.orderOf_dvd_natCard L hs0L
    rwa [← Subgroup.orderOf_coe, show ((⟨s0, hs0K⟩ : K) : M) = s0 from rfl, hs0] at this
  have hxK : x ∈ K := by rw [mem_centralizer_singleton_iff]; exact hxy
  have hxL : (⟨x, hxK⟩ : K) ∈ L := hmemL _ (by
    rw [← Subgroup.orderOf_coe]; change ¬ p ∣ orderOf x; rw [hx]
    exact fun h => hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp h).symm)
  refine no_large_prime_of_small_cent hLcent hL2A hL2 (x := ⟨_, hxL⟩) hq hq7 ?_
  rw [← hord]; exact hx

end CFSG.LeanEval.Ore.M.BigPair
