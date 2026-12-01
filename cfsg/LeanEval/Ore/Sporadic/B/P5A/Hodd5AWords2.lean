module

public import LeanEval.Ore.Sporadic.B.P5A.HS2Bridge
public import LeanEval.Ore.Sporadic.B.P5A.NormWit

/-!
# P5A: `hodd5A` with free witness reps and outer-only witnesses

* The B-representatives are `(evalW hsAFive hsBFive q0B (v k)) ^ liftExp k` for arbitrary words
  `v k` whose `hs100R`-image is *conjugate* to the certified class representative `rW k`.
* Witnesses are only needed for `t^a·rep_i^n` outside `⟨t⟩E` and with no power conjugate to the
  2B involution `zB`; the latter fall to the named input `h2B` (`BD.two_B_root`), the inner ones to
  `P5A_inner`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.P5A

open CFSG.Blueprint CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.RankThree.Native
  CFSG.HardMathSupport.Dickson.I271

/-- Generic assembly with outer-only witnesses and a 2B-root input. -/
theorem hodd_generic2 {G : Type*} [Group G] [Finite G] (t : G) (E : Subgroup G) {ι : Type*}
    (reps : ι → G)
    (hinner : ∀ (i : ℕ) (k : G), k ∈ E → t ^ i * k ∈ commutatorSet G)
    (hdecomp : ∀ g ∈ Subgroup.zpowers t ⊔ E, ∃ (i : ℕ) (k : G), k ∈ E ∧ g = t ^ i * k)
    (hcover : ∀ g ∈ Subgroup.centralizer ({t} : Set G), g ∉ Subgroup.zpowers t ⊔ E →
      t ∈ Subgroup.zpowers g → ¬ 3 ∣ orderOf g →
      ∃ (i : ι) (c : G) (a n : ℕ), c ∈ Subgroup.centralizer ({t} : Set G) ∧
        c * g * c⁻¹ = t ^ a * reps i ^ n)
    (zB : G) (h2B : ∀ g : G, (∃ k : ℕ, IsConj (g ^ k) zB) → g ∈ commutatorSet G)
    (hwit : ∀ (i : ι) (a n : ℕ), t ∈ Subgroup.zpowers (t ^ a * reps i ^ n) →
      ¬ 3 ∣ orderOf (t ^ a * reps i ^ n) → t ^ a * reps i ^ n ∉ Subgroup.zpowers t ⊔ E →
      (¬ ∃ k : ℕ, IsConj ((t ^ a * reps i ^ n) ^ k) zB) →
        t ^ a * reps i ^ n ∈ commutatorSet G) :
    ∀ g ∈ Subgroup.centralizer ({t} : Set G), t ∈ Subgroup.zpowers g → ¬ 3 ∣ orderOf g →
      g ∈ commutatorSet G := by
  refine hodd_generic t E reps hinner hdecomp hcover ?_
  intro i a n ht h3
  by_cases hK : t ^ a * reps i ^ n ∈ Subgroup.zpowers t ⊔ E
  · obtain ⟨j, k, hk, hjk⟩ := hdecomp _ hK
    rw [hjk]; exact hinner j k hk
  · by_cases hb : ∃ k : ℕ, IsConj ((t ^ a * reps i ^ n) ^ k) zB
    · exact h2B _ hb
    · exact hwit i a n ht h3 hK hb

/-- `H_P5A_outer_wit2`: witnesses for outer, non-2B-rooted elements `t^a · rep_i^n`. -/
@[expose] def H_P5A_outer_wit2 (reps : Fin 8 → NativeSporadic.B) (zB : NativeSporadic.B) : Prop :=
  ∀ (i : Fin 8) (a n : ℕ), sFiveA ∈ Subgroup.zpowers (sFiveA ^ a * reps i ^ n) →
    ¬ 3 ∣ orderOf (sFiveA ^ a * reps i ^ n) → sFiveA ^ a * reps i ^ n ∉ KFiveA →
    (¬ ∃ k : ℕ, IsConj ((sFiveA ^ a * reps i ^ n) ^ k) zB) →
      sFiveA ^ a * reps i ^ n ∈ commutatorSet NativeSporadic.B

theorem hodd5A_of_cover (reps : Fin 8 → NativeSporadic.B) (hcov : HS2Cover reps)
    (zB : NativeSporadic.B) (h2B : ∀ g : NativeSporadic.B, (∃ k : ℕ, IsConj (g ^ k) zB) →
      g ∈ commutatorSet NativeSporadic.B) (hwit : HS2Cover reps → H_P5A_outer_wit2 reps zB) :
    ∀ g ∈ Subgroup.centralizer ({sFiveA} : Set NativeSporadic.B), sFiveA ∈ Subgroup.zpowers g →
      ¬ 3 ∣ orderOf g → g ∈ commutatorSet NativeSporadic.B := by
  haveI : Finite NativeSporadic.B :=
    Nat.finite_of_card_ne_zero (by rw [CFSG.RankThree.OddKernel.card_B_eq]; norm_num)
  obtain ⟨n, m, h1, h2, h3⟩ := H_P5A_norm_wit_holds
  exact hodd_generic2 (G := NativeSporadic.B) sFiveA EFiveA reps
    (fun i k hk => P5A_inner n m h1 h2 h3 i k hk) (fun g hg => KFiveA_decomp hg) hcov.cover
    zB h2B (hwit hcov)

theorem HS2Cover_of_words2 (a0 b0 u1 : hs100R)
    (hrel : RelOK (a0 : Equiv.Perm (Fin 100)) (b0 : Equiv.Perm (Fin 100)))
    (ha1 : (a0 : Equiv.Perm (Fin 100)) ≠ 1) (ha : (a0 : Equiv.Perm (Fin 100)) ∈ hs100P)
    (hb : (b0 : Equiv.Perm (Fin 100)) ∈ hs100P) (w1 w2 : List Letter)
    (hB1 : q0B * hsAFive * q0B⁻¹ = evalW hsAFive hsBFive 1 w1)
    (hB2 : q0B * hsBFive * q0B⁻¹ = evalW hsAFive hsBFive 1 w2)
    (hR1 : u1 * a0 * u1⁻¹ = evalW a0 b0 1 w1) (hR2 : u1 * b0 * u1⁻¹ = evalW a0 b0 1 w2)
    (rW : Fin 8 → hs100R) (hrW : HS2Cert rW) (v : Fin 8 → List Letter)
    (hconj : ∀ k, ∃ d : hs100R, d * evalW a0 b0 u1 (v k) * d⁻¹ = rW k) :
    HS2Cover (fun k => (evalW hsAFive hsBFive q0B (v k)) ^ liftExp k) :=
  HS2Cover_of_words a0 b0 u1 hrel ha1 ha hb w1 w2 hB1 hB2 hR1 hR2 v
    (HS2Cert.of_conj rW _ hrW hconj)

theorem hodd5A_of_words2 (a0 b0 u1 : hs100R)
    (hrel : RelOK (a0 : Equiv.Perm (Fin 100)) (b0 : Equiv.Perm (Fin 100)))
    (ha1 : (a0 : Equiv.Perm (Fin 100)) ≠ 1) (ha : (a0 : Equiv.Perm (Fin 100)) ∈ hs100P)
    (hb : (b0 : Equiv.Perm (Fin 100)) ∈ hs100P) (w1 w2 : List Letter)
    (hB1 : q0B * hsAFive * q0B⁻¹ = evalW hsAFive hsBFive 1 w1)
    (hB2 : q0B * hsBFive * q0B⁻¹ = evalW hsAFive hsBFive 1 w2)
    (hR1 : u1 * a0 * u1⁻¹ = evalW a0 b0 1 w1) (hR2 : u1 * b0 * u1⁻¹ = evalW a0 b0 1 w2)
    (rW : Fin 8 → hs100R) (hrW : HS2Cert rW) (v : Fin 8 → List Letter)
    (hconj : ∀ k, ∃ d : hs100R, d * evalW a0 b0 u1 (v k) * d⁻¹ = rW k)
    (zB : NativeSporadic.B) (h2B : ∀ g : NativeSporadic.B, (∃ k : ℕ, IsConj (g ^ k) zB) →
      g ∈ commutatorSet NativeSporadic.B)
    (hwit : HS2Cover (fun k => (evalW hsAFive hsBFive q0B (v k)) ^ liftExp k) →
      H_P5A_outer_wit2 (fun k => (evalW hsAFive hsBFive q0B (v k)) ^ liftExp k) zB) :
    ∀ g ∈ Subgroup.centralizer ({sFiveA} : Set NativeSporadic.B), sFiveA ∈ Subgroup.zpowers g →
      ¬ 3 ∣ orderOf g → g ∈ commutatorSet NativeSporadic.B :=
  hodd5A_of_cover _ (HS2Cover_of_words2 a0 b0 u1 hrel ha1 ha hb w1 w2 hB1 hB2 hR1 hR2 rW hrW v
    hconj) zB h2B hwit

end CFSG.LeanEval.Ore.P5A
