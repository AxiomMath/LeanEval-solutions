module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.GroupAction.SubMulAction

/-!
# A TI-Sylow argument (abstract)

`K` finite, `Q` a Sylow `p`-subgroup of order `p³`, `z ∈ Q` central in `K` of order `p`, and every
`q ∈ Q ∖ ⟨z⟩` has `|C_K(q)| ∣ p²`.  Then
1. distinct Sylow `p`-subgroups meet in `⟨z⟩` (`sylow_inf_card`);
2. `n_p(K) ≡ 1 (mod p²)` (`card_sylow_modEq`);
3. if moreover `Q ⊴ K`, then `|K| ∣ p² (p³ - p)` (`card_dvd_of_normal`).
-/

public section

namespace CFSG.LeanEval.Ore.J4D.C11A

open Subgroup

variable {K : Type*} [Group K] [Finite K]

/-- orbits of size divisible by `m` -/
theorem dvd_card_of_orbits {H Y : Type*} [Group H] [MulAction H Y] [Finite Y] {m : ℕ}
    (h : ∀ y : Y, m ∣ Nat.card (MulAction.orbit H y)) : m ∣ Nat.card Y := by
  classical
  haveI : Fintype Y := Fintype.ofFinite Y
  rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits H Y)]
  haveI : Fintype (MulAction.orbitRel.Quotient H Y) := Fintype.ofFinite _
  rw [Nat.card_sigma]
  exact Finset.dvd_sum fun ω _ => h _

/-- conjugation orbit bound -/
theorem card_le_mul_of_conj (N : Subgroup K) (x : K) (S : Set K)
    (hS : ∀ g ∈ N, g * x * g⁻¹ ∈ S) :
    Nat.card N ≤ S.ncard * Nat.card (centralizer ({x} : Set K)) := by
  classical
  letI : MulAction N K := MulAction.compHom K ((MulAut.conj).comp N.subtype)
  have hsmul : ∀ (g : N) (k : K), g • k = (g : K) * k * (g : K)⁻¹ := fun g k => rfl
  have h1 : Nat.card (MulAction.stabilizer N x) * Nat.card (MulAction.orbit N x) = Nat.card N := by
    rw [Nat.card_coe_set_eq, ← MulAction.index_stabilizer]
    exact (MulAction.stabilizer N x).card_mul_index
  have ho : Nat.card (MulAction.orbit N x) ≤ S.ncard := by
    rw [Nat.card_coe_set_eq]
    apply Set.ncard_le_ncard _ (Set.toFinite S)
    rintro _ ⟨g, rfl⟩
    show g • x ∈ S
    rw [hsmul]; exact hS g g.2
  have hs : Nat.card (MulAction.stabilizer N x) ≤ Nat.card (centralizer ({x} : Set K)) := by
    rw [← Subgroup.card_map_of_injective (f := N.subtype) N.subtype_injective]
    apply Subgroup.card_le_of_le
    rintro _ ⟨g, hg, rfl⟩
    rw [mem_centralizer_singleton_iff]
    have hg' : g • x = x := hg
    rw [hsmul] at hg'
    simp only [Subgroup.coe_subtype]
    calc (g : K) * x = (g : K) * x * (g : K)⁻¹ * (g : K) := by group
      _ = x * (g : K) := by rw [hg']
  rw [← h1, mul_comm]
  exact Nat.mul_le_mul ho hs

variable {p : ℕ} [hp : Fact p.Prime]

theorem zpowers_normal {z : K} (hzc : z ∈ center K) : (zpowers z).Normal :=
  normal_of_le_center (zpowers_le.2 hzc)

theorem card_sylow_eq {Q P : Sylow p K} : Nat.card (P : Subgroup K) = Nat.card (Q : Subgroup K) := by
  rw [Sylow.card_eq_multiplicity, Sylow.card_eq_multiplicity]

/-- a subgroup of index `p` of a group of order `p³` is normal -/
theorem le_normalizer_of_card {Q D : Subgroup K} (hDQ : D ≤ Q) (hQ : Nat.card Q = p ^ 3)
    (hD : Nat.card D = p ^ 2) : Q ≤ normalizer (D : Set K) := by
  have hc : Nat.card (D.subgroupOf Q) = p ^ 2 := by
    rw [← hD]; exact Nat.card_congr (subgroupOfEquivOfLe hDQ).toEquiv
  have hidx : (D.subgroupOf Q).index = p := by
    have := (D.subgroupOf Q).card_mul_index
    rw [hc, hQ] at this
    have hp0 : 0 < p ^ 2 := pow_pos hp.out.pos 2
    rw [show p ^ 3 = p ^ 2 * p by ring] at this
    exact Nat.eq_of_mul_eq_mul_left hp0 this
  have hmin : (Nat.card Q).minFac = p := by
    rw [hQ, Nat.Prime.pow_minFac hp.out (by norm_num)]
  haveI : (D.subgroupOf Q).Normal := normal_of_index_eq_minFac_card (by rw [hidx, hmin])
  exact le_normalizer_of_normal_subgroupOf hDQ

/-- the hypotheses -/
structure Hyp (p : ℕ) (Q : Sylow p K) (z : K) : Prop where
  card : Nat.card (Q : Subgroup K) = p ^ 3
  zQ : z ∈ (Q : Subgroup K)
  zc : z ∈ center K
  zo : orderOf z = p
  cent : ∀ q ∈ (Q : Subgroup K), q ∉ zpowers z → Nat.card (centralizer ({q} : Set K)) ∣ p ^ 2

namespace Hyp

variable {Q : Sylow p K} {z : K} (H : Hyp p Q z)
include H

theorem card_Z : Nat.card (zpowers z) = p := by rw [Nat.card_zpowers, H.zo]

theorem Z_le (P : Sylow p K) : zpowers z ≤ (P : Subgroup K) := by
  haveI := zpowers_normal H.zc
  exact IsPGroup.le_sylow_of_normal (IsPGroup.of_card (n := 1) (by rw [H.card_Z, pow_one])) P

theorem card_P (P : Sylow p K) : Nat.card (P : Subgroup K) = p ^ 3 := by
  rw [card_sylow_eq (Q := Q), H.card]

theorem one_lt_p : 1 < p := hp.out.one_lt

/-- the TI property -/
theorem inf_card {P : Sylow p K} (hne : P ≠ Q) :
    Nat.card ((Q : Subgroup K) ⊓ P : Subgroup K) = p := by
  classical
  set D : Subgroup K := (Q : Subgroup K) ⊓ P with hDdef
  have hDQ : D ≤ Q := inf_le_left
  have hDP : D ≤ P := inf_le_right
  have hZD : zpowers z ≤ D := le_inf (H.Z_le Q) (H.Z_le P)
  obtain ⟨k, hk, hDk⟩ := (Nat.dvd_prime_pow hp.out).1 (H.card ▸ Subgroup.card_dvd_of_le hDQ)
  have hpD : p ∣ Nat.card D := H.card_Z ▸ Subgroup.card_dvd_of_le hZD
  have hp1 := H.one_lt_p
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · rw [hDk, pow_zero] at hpD; exact absurd (Nat.le_of_dvd one_pos hpD) (by omega)
  · rw [hDk, pow_one]
  · exfalso
    have hQN := le_normalizer_of_card hDQ H.card hDk
    have hPN := le_normalizer_of_card hDP (H.card_P P) hDk
    set N := normalizer (D : Set K)
    -- lower bound from Sylow theory inside `N`
    have hlow : (p + 1) * p ^ 3 ≤ Nat.card N := by
      let Q' := Q.subtype hQN
      let P' := P.subtype hPN
      have hne' : Q' ≠ P' := by
        intro e
        apply hne
        have e2 := congrArg (fun S : Sylow p N => ((S : Subgroup N).map N.subtype)) e
        simp only [Q', P', Sylow.coe_subtype, subgroupOf_map_subtype] at e2
        exact Sylow.ext (by rw [inf_of_le_left hPN, inf_of_le_left hQN] at e2; exact e2.symm)
      have h2 : 2 ≤ Nat.card (Sylow p N) := by
        have : Nontrivial (Sylow p N) := ⟨⟨Q', P', hne'⟩⟩
        exact Finite.one_lt_card
      have hmod := card_sylow_modEq_one p N
      have hc : p + 1 ≤ Nat.card (Sylow p N) := by
        by_contra hlt
        push Not at hlt
        have hc1 : Nat.card (Sylow p N) % p = 1 % p := hmod
        rw [Nat.one_mod_eq_one.2 (by omega)] at hc1
        rcases Nat.lt_or_ge (Nat.card (Sylow p N)) p with h | h
        · rw [Nat.mod_eq_of_lt h] at hc1; omega
        · have he : Nat.card (Sylow p N) = p := by omega
          rw [he, Nat.mod_self] at hc1; omega
      rw [Sylow.card_eq_index_normalizer Q'] at hc
      have hidx := (normalizer (Q' : Set N)).card_mul_index
      have hQ'card : Nat.card (Q' : Subgroup N) = p ^ 3 := by
        rw [Sylow.coe_subtype, ← H.card]
        exact Nat.card_congr (subgroupOfEquivOfLe hQN).toEquiv
      have hle : p ^ 3 ≤ Nat.card (normalizer (Q' : Set N)) := by
        rw [← hQ'card]; exact Subgroup.card_le_of_le le_normalizer
      calc (p + 1) * p ^ 3 ≤ (normalizer (Q' : Set N)).index * Nat.card (normalizer (Q' : Set N)) :=
            Nat.mul_le_mul hc hle
        _ = Nat.card N := by rw [mul_comm]; exact hidx
    -- upper bound from the conjugation orbit of `x ∈ D ∖ Z`
    obtain ⟨x, hxD, hxZ⟩ : ∃ x ∈ D, x ∉ zpowers z := by
      by_contra h
      push Not at h
      have := Subgroup.card_le_of_le (show D ≤ zpowers z from h)
      rw [hDk, H.card_Z] at this
      exact absurd this (by nlinarith)
    haveI := zpowers_normal H.zc
    have hS : ∀ g ∈ N, g * x * g⁻¹ ∈ ((D : Set K) \ (zpowers z : Set K)) := by
      intro g hg
      refine ⟨(mem_normalizer_iff.1 hg x).1 hxD, fun h => hxZ ?_⟩
      have := (inferInstance : (zpowers z).Normal).conj_mem _ h g⁻¹
      simpa [mul_assoc] using this
    have hup := card_le_mul_of_conj N x _ hS
    have hncard : ((D : Set K) \ (zpowers z : Set K)).ncard = p ^ 2 - p := by
      rw [Set.ncard_diff (show (zpowers z : Set K) ⊆ D from hZD), ← Nat.card_coe_set_eq,
        ← Nat.card_coe_set_eq]
      change Nat.card D - Nat.card (zpowers z) = _
      rw [hDk, H.card_Z]
    have hcx := Nat.le_of_dvd (pow_pos hp.out.pos 2) (H.cent x (hDQ hxD) hxZ)
    rw [hncard] at hup
    have h3 : (p ^ 2 - p) * Nat.card (centralizer ({x} : Set K)) ≤ p ^ 2 * p ^ 2 :=
      Nat.mul_le_mul (Nat.sub_le _ _) hcx
    have : (p + 1) * p ^ 3 ≤ p ^ 2 * p ^ 2 := le_trans hlow (le_trans hup h3)
    have hp3 : 0 < p ^ 3 := pow_pos hp.out.pos 3
    nlinarith
  · exfalso
    have heq : D = Q := Subgroup.eq_of_le_of_card_ge hDQ (by rw [hDk, H.card])
    apply hne
    have hQP : (Q : Subgroup K) ≤ P := heq ▸ hDP
    exact Sylow.ext (Q.maximal_isPGroup.eq_of_ge P.isPGroup hQP)

end Hyp

theorem inf_normalizer_eq (Q P : Sylow p K) :
    (Q : Subgroup K) ⊓ normalizer (P : Set K) = (Q : Subgroup K) ⊓ P := by
  apply le_antisymm
  · have hpg : IsPGroup p ((Q : Subgroup K) ⊓ normalizer (P : Set K) : Subgroup K) :=
      Q.isPGroup'.to_le inf_le_left
    have h := IsPGroup.to_sup_of_normal_right' hpg P.isPGroup' inf_le_right
    have hmax := (P.maximal_isPGroup.eq_of_le h le_sup_right).symm
    exact le_inf inf_le_left (hmax ▸ le_sup_left)
  · exact inf_le_inf_left _ le_normalizer

namespace Hyp

variable {Q : Sylow p K} {z : K} (H : Hyp p Q z)
include H

theorem card_sylow_modEq : Nat.card (Sylow p K) ≡ 1 [MOD p ^ 2] := by
  classical
  have hQQ : ∀ g : (Q : Subgroup K), g • Q = Q := fun g =>
    (Sylow.smul_eq_iff_mem_normalizer).2 (le_normalizer g.2)
  let Y : SubMulAction (Q : Subgroup K) (Sylow p K) :=
    { carrier := {P | P ≠ Q}
      smul_mem' := by
        intro g P hP e
        apply hP
        have : g⁻¹ • (g • P) = g⁻¹ • Q := by
          change g⁻¹ • (g • P) = g⁻¹ • Q
          rw [show g • P = Q from e]
        rw [inv_smul_smul, hQQ] at this
        exact this }
  have horb : ∀ y : Y, p ^ 2 ∣ Nat.card (MulAction.orbit (Q : Subgroup K) y) := by
    intro y
    rw [Nat.card_coe_set_eq, ← MulAction.index_stabilizer, SubMulAction.stabilizer_of_subMul]
    have hst : Nat.card (MulAction.stabilizer (Q : Subgroup K) (y : Sylow p K)) = p := by
      refine (?_ : _ = Nat.card ((Q : Subgroup K) ⊓ (y : Sylow p K) : Subgroup K)).trans
        (H.inf_card y.2)
      rw [← inf_normalizer_eq]
      rw [← Subgroup.card_map_of_injective (f := (Q : Subgroup K).subtype)
        (Q : Subgroup K).subtype_injective]
      have e : (MulAction.stabilizer (Q : Subgroup K) (y : Sylow p K)).map (Q : Subgroup K).subtype
          = (Q : Subgroup K) ⊓ normalizer ((y : Sylow p K) : Set K) := by
        ext g
        simp only [mem_map, MulAction.mem_stabilizer_iff, mem_inf, Subgroup.coe_subtype]
        constructor
        · rintro ⟨h, hh, rfl⟩
          exact ⟨h.2, (Sylow.smul_eq_iff_mem_normalizer).1 hh⟩
        · rintro ⟨hg, hgn⟩
          exact ⟨⟨g, hg⟩, (Sylow.smul_eq_iff_mem_normalizer).2 hgn, rfl⟩
      rw [e]
    have hm := (MulAction.stabilizer (Q : Subgroup K) (y : Sylow p K)).card_mul_index
    rw [hst, H.card] at hm
    refine ⟨1, ?_⟩
    have hp0 : 0 < p := hp.out.pos
    rw [show p ^ 3 = p * p ^ 2 by ring] at hm
    rw [mul_one]
    exact (Nat.eq_of_mul_eq_mul_left hp0 hm)
  have hY := dvd_card_of_orbits horb
  have hcard : Nat.card (Sylow p K) = Nat.card Y + 1 := by
    have : Nat.card Y = Nat.card {P : Sylow p K // P ≠ Q} := rfl
    rw [this, ← Nat.card_congr (Equiv.optionSubtypeNe Q)]
    haveI : Fintype {P : Sylow p K // P ≠ Q} := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]
  obtain ⟨c, hc⟩ := hY
  rw [hcard, hc]
  simp [Nat.ModEq, Nat.add_mod]

theorem normal_of_dvd (hn : ∀ d, d ∣ Nat.card K → d % p ^ 2 = 1 → d = 1) :
    (Q : Subgroup K).Normal := by
  have hmod := H.card_sylow_modEq
  have hdvd : Nat.card (Sylow p K) ∣ Nat.card K := by
    rw [Sylow.card_eq_index_normalizer Q]; exact Subgroup.index_dvd_card _
  have hp2 : 1 < p ^ 2 := Nat.one_lt_pow (by norm_num) H.one_lt_p
  have h1 : Nat.card (Sylow p K) = 1 :=
    hn _ hdvd (by rw [hmod, Nat.one_mod_eq_one.2 (by omega)])
  haveI : Subsingleton (Sylow p K) := (Nat.card_eq_one_iff_unique.1 h1).1
  exact Sylow.normal_of_subsingleton Q

theorem card_dvd_of_normal (hN : (Q : Subgroup K).Normal) :
    Nat.card K ∣ p ^ 2 * (p ^ 3 - p) := by
  classical
  haveI := zpowers_normal H.zc
  let S : SubMulAction (ConjAct K) K :=
    { carrier := (Q : Set K) \ (zpowers z : Set K)
      smul_mem' := by
        intro g x ⟨hxQ, hxZ⟩
        rw [ConjAct.smul_def]
        refine ⟨hN.conj_mem x hxQ _, fun h => hxZ ?_⟩
        have := (inferInstance : (zpowers z).Normal).conj_mem _ h (ConjAct.ofConjAct g)⁻¹
        simpa [mul_assoc] using this }
  have hQK : p ^ 2 ∣ Nat.card K := by
    have := Subgroup.card_dvd_of_le (le_top : (Q : Subgroup K) ≤ ⊤)
    rw [H.card, Subgroup.card_top] at this
    exact (pow_dvd_pow p (by norm_num)).trans this
  obtain ⟨m, hm⟩ := hQK
  have horb : ∀ y : S, m ∣ Nat.card (MulAction.orbit (ConjAct K) y) := by
    intro y
    have h1 := (MulAction.stabilizer (ConjAct K) y).card_mul_index
    rw [MulAction.index_stabilizer, ← Nat.card_coe_set_eq] at h1
    have hcK : Nat.card (ConjAct K) = Nat.card K := rfl
    have hst : Nat.card (MulAction.stabilizer (ConjAct K) y) =
        Nat.card (centralizer ({(y : K)} : Set K)) := by
      rw [SubMulAction.stabilizer_of_subMul, ConjAct.stabilizer_eq_centralizer]
      rfl
    obtain ⟨d, hd⟩ := H.cent y y.2.1 y.2.2
    rw [hst, hcK, hm] at h1
    have hc0 : 0 < Nat.card (centralizer ({(y : K)} : Set K)) := Nat.card_pos
    refine ⟨d, ?_⟩
    have : Nat.card (centralizer ({(y : K)} : Set K)) * Nat.card (MulAction.orbit (ConjAct K) y) =
        Nat.card (centralizer ({(y : K)} : Set K)) * (m * d) := by
      rw [h1, hd]; ring
    exact Nat.eq_of_mul_eq_mul_left hc0 this
  have hS := dvd_card_of_orbits horb
  have hcard : Nat.card S = p ^ 3 - p := by
    change Nat.card ↥((Q : Set K) \ (zpowers z : Set K)) = _
    rw [Nat.card_coe_set_eq, Set.ncard_diff (show (zpowers z : Set K) ⊆ Q from H.Z_le Q),
      ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    change Nat.card (Q : Subgroup K) - Nat.card (zpowers z) = _
    rw [H.card, H.card_Z]
  rw [hcard] at hS
  rw [hm]
  exact Nat.mul_dvd_mul_left _ hS

end Hyp

end CFSG.LeanEval.Ore.J4D.C11A
