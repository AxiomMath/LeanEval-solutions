module

public import LeanEval.Ore.Sporadic.B3B.H5Nine2
public import LeanEval.Ore.Sporadic.B3B.NineFinal

/-!
# H5a: `hbody_of_data` — the body of the `3B` row over a generic group
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix

variable {G : Type*} [Group G] [Finite G]

/-- all the concrete data (H4) -/
structure H5Data (G : Type*) [Group G] [Finite G] where
  D : ConjData G
  hC : Nat.card (Subgroup.centralizer ({D.t} : Set G)) ≤ 65303470080
  E : E1Data D
  Cu : CubeData D
  S9 : S9Data D
  W3 : W3Data D
  W9 : W9Data D

namespace Setup

variable {D : ConjData G} (hD : Setup D)

include hD

theorem kappa_zero_false (hS : Nat.card S = 3317760) (C : CubeData D) {g : G} (hg : g ∈ D.Act)
    (ht : D.t ∈ Subgroup.zpowers g) {k : ℕ} (hk : ¬ 3 ∣ k) (hm : orderOf (D.psi g) = 3 ^ 1 * k)
    (hkap : kappa ((D.psi g) ^ (k * k)) = 0) : False := by
  have hh3 : g ^ (k * k) ∈ D.Act := D.Act.pow_mem hg _
  have hT : (D.psi (g ^ (k * k))) ^ 3 = 1 := by
    rw [D.psi_pow hg, ← pow_mul, show k * k * 3 = (3 ^ 1 * k) * k by ring, pow_mul, ← hm,
      pow_orderOf_eq_one, one_pow]
  have := hD.real_cube hS C hh3 hT
  rw [D.psi_pow hg, hkap] at this
  simp only [ZMod.val_zero, pow_zero] at this
  have h1 : (g ^ (k * k)) ^ (3 ^ 1) = 1 := by simpa using this
  exact hD.principle hg ht (hD.pow_m_eq_one hg hk hm h1)

theorem hbody_core (hS : Nat.card S = 3317760) (E : E1Data D) (C : CubeData D) (S9 : S9Data D)
    (W3 : W3Data D) (W9 : W9Data D) (tp : ThreePrimeLayer) (SF : SFacts) {g : G} (hg : g ∈ D.Act)
    (ht : D.t ∈ Subgroup.zpowers g) (h3 : ¬ ∃ k, orderOf g = 3 ^ k) : g ∈ commutatorSet G := by
  have hm0 : orderOf (D.psi g) ≠ 0 := (orderOf_pos _).ne'
  obtain ⟨a, k, hk, hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 3 (by norm_num)
  have hk3 : Nat.Coprime 3 k := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hk
  have hprin := hD.principle hg ht
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · -- `3'`-type
    refine hD.L4_threePrime E W3 tp hg ht h3 ?_
    rw [hm]; simpa using hk3.symm
  by_cases hk1 : k = 1
  · -- model `3`-element: `g` is a `3`-element
    subst hk1
    exfalso; apply h3
    have hd : orderOf g ∣ 3 ^ (a + 1) := by
      have := hD.orderOf_dvd_three_mul hg
      rw [hm] at this
      simpa [pow_succ, mul_comm] using this
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hd
    exact ⟨i, hi⟩
  have hk1' : 1 < k := by
    rcases Nat.lt_or_ge 1 k with h | h
    · exact h
    · exfalso
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | h
      · exact hk (dvd_zero 3)
      · exact hk1 h
  by_cases ha1 : a = 1
  · subst ha1
    have hX : orderOf (D.psi g) = 3 * k := by simpa using hm
    have he3 : (k * k) % 3 = 1 := by
      have : k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases this with h | h <;> simp [Nat.mul_mod, h]
    rcases nine_layer hS (D.psi g) k (k * k) hX hk3.symm hk1' he3 (Dvd.intro _ rfl) with
      hcov | hkap | ⟨m', hm'⟩ | ⟨m', hm'⟩
    · exact hD.L3 E hg hcov
    · exact (hD.kappa_zero_false hS C hg ht hk hm hkap).elim
    · exact hD.L4_W W9 hg hm'
    · exact hD.L4_Winv W9 hg hm'
  · exfalso
    have ha2 : 2 ≤ a := by omega
    have h9 := hD.big_h3 SF S9 hg ha2 hk hk1' hm
    have h1 : (g ^ (k * k)) ^ (3 ^ a) = 1 := by
      obtain ⟨c, hc⟩ : 9 ∣ 3 ^ a := by
        have : 3 ^ a = 3 ^ (a - 2) * 9 := by
          rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_add]; congr 1; omega
        exact ⟨3 ^ (a - 2), by rw [this]; ring⟩
      rw [hc, pow_mul, h9, one_pow]
    exact hprin (hD.pow_m_eq_one hg hk hm h1)

end Setup

/-- **`hbody_of_data`** (without the `Adm` packaging) -/
theorem hbody_of_data (H : H5Data G) (hSge : 3317760 ≤ Nat.card S) (tp : ThreePrimeLayer) (SF : SFacts) :
    ∀ g ∈ Subgroup.centralizer ({H.D.t} : Set G), H.D.t ∈ Subgroup.zpowers g →
      (¬ ∃ k, orderOf g = 3 ^ k) → g ∈ commutatorSet G := by
  obtain ⟨hD, hS⟩ := Setup.mk' H.D H.hC hSge
  intro g hg ht h3
  exact hD.hbody_core hS H.E H.Cu H.S9 H.W3 H.W9 tp SF (hD.mem_C.2 hg) ht h3

end CFSG.LeanEval.Ore.B3B
