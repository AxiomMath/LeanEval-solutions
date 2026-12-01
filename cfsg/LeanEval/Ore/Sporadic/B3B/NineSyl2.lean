module

public import LeanEval.Ore.Sporadic.B3B.NineSyl3Lemmas
public import LeanEval.Ore.Sporadic.B3B.NineSyl
public import LeanEval.Ore.Sporadic.B3B.NineFac

/-!
# 9-layer: Sylow 2-subgroups of the centralizers `C_S(s_k)`
-/

public section

namespace CFSG.LeanEval.Ore.B3B

/-- generic: a subgroup `Q` of the centraliser of `s` of order `2^a`, where `|C_S(s)| = 2^a 3^b` -/
theorem syl2_generic (s : S) (Q : Subgroup S) (a b : ℕ)
    (hC : Nat.card (Subgroup.centralizer ({s} : Set S)) = 2 ^ a * 3 ^ b)
    (hQC : Q ≤ Subgroup.centralizer ({s} : Set S)) (hQ : Nat.card Q = 2 ^ a) :
    ∀ B : S, B * s = s * B → Nat.Coprime (orderOf B) 3 →
      ∃ c : S, c * s = s * c ∧ c * B * c⁻¹ ∈ Q := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro B hB hcop
  have hBC : B ∈ Subgroup.centralizer ({s} : Set S) := by
    rw [Subgroup.mem_centralizer_iff]; intro h hh; rw [Set.mem_singleton_iff] at hh; subst hh; exact hB.symm
  have hP : Nat.card Q = 2 ^ (Nat.card (Subgroup.centralizer ({s} : Set S))).factorization 2 := by
    rw [hC, factorization_pow_mul 2 Nat.prime_two a (3 ^ b) (by
      intro h; have := (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h); omega) (by positivity), hQ]
  have hdvd : orderOf B ∣ 2 ^ a * 3 ^ b := by
    rw [← hC]
    have := orderOf_dvd_natCard (⟨B, hBC⟩ : Subgroup.centralizer ({s} : Set S))
    rwa [Subgroup.orderOf_mk] at this
  have hd2 : orderOf B ∣ 2 ^ a :=
    (Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.pow_right b hcop) hdvd)
  obtain ⟨n, -, hn⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd2
  obtain ⟨g, hgC, hgB⟩ := conj_into_sylow_sub 2 _ Q hQC hP B hBC ⟨n, hn⟩
  refine ⟨g, ?_, hgB⟩
  rw [Subgroup.mem_centralizer_iff] at hgC
  exact (hgC s (Set.mem_singleton s)).symm

/-- the generators commute with `s` -/
@[expose] def commOk (sD : Dg) (gp : List (Dg × S)) : Bool :=
  gp.all fun p => mulD p.1 (packRows sD) == mulD sD (packRows p.1)

theorem commOk_sound {s : S} {sD : Dg} (hs : RepS sD s) {gp : List (Dg × S)}
    (hg : ∀ p ∈ gp, RepS p.1 p.2) (h : commOk sD gp = true) : ∀ p ∈ gp, p.2 * s = s * p.2 := by
  intro p hp
  have := (List.all_eq_true.1 h) p hp
  simp only [beq_iff_eq] at this
  exact RepS_unique (RepS_mul (hg p hp) hs) (this ▸ RepS_mul hs (hg p hp))

theorem closure_le_centralizer {s : S} {sD : Dg} (hs : RepS sD s) {gp : List (Dg × S)}
    (hg : ∀ p ∈ gp, RepS p.1 p.2) (h : commOk sD gp = true) :
    Subgroup.closure {g : S | ∃ p ∈ gp, p.2 = g} ≤ Subgroup.centralizer ({s} : Set S) := by
  rw [Subgroup.closure_le]
  rintro g ⟨p, hp, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
  intro h' hh
  rw [Set.mem_singleton_iff] at hh; subst hh
  exact (commOk_sound hs hg h p hp).symm

end CFSG.LeanEval.Ore.B3B
