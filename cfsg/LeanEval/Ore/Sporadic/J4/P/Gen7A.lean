module

public import LeanEval.Ore.Sporadic.J4.P.GenD8
public import LeanEval.Ore.Sporadic.Criteria

/-!
# Generic `p = 7`: the commutator property of `t^a h`, `h` in a dihedral group of order 8
-/

public section

namespace CFSG.LeanEval.Ore.J4P

open Subgroup CFSG.LeanEval.Ore

variable {G : Type*} [Group G] [Finite G] {t n r s : G}

theorem tpow_mem_of_conj {a : ℕ} (hn : n * t * n⁻¹ = t ^ 2) :
    t ^ a ∈ commutatorSet G := by
  refine mem_commutatorSet_of_conj_sq' n ?_ (orderOf_pos _)
  have h1 : n * t ^ a * n⁻¹ = (n * t * n⁻¹) ^ a := conj_pow.symm
  rw [h1, hn, ← pow_mul, ← pow_mul, mul_comm]

theorem inv_tpow {a b : ℕ} (ht7 : t ^ 7 = 1) (hab : a + b = 7) : (t ^ b)⁻¹ = t ^ a := by
  have : t ^ b * t ^ a = 1 := by rw [← pow_add, add_comm, hab]; exact ht7
  exact inv_eq_of_mul_eq_one_right this

theorem inv_tq {q q' : G} {a b : ℕ} (hq : Commute q (t ^ a)) (hqq : q * q' = 1)
    (hab : t ^ b * t ^ a = 1) : (t ^ b * q)⁻¹ = t ^ a * q' := by
  apply inv_eq_of_mul_eq_one_right
  rw [hq.mul_mul_mul_comm, hab, one_mul, hqq]

section class_lemma
variable (ht7 : t ^ 7 = 1) (hrt : t * r = r * t) (hst : t * s = s * t)
  (hr4 : r ^ 4 = 1) (hr2 : r ^ 2 ≠ 1) (hs : s * s = 1) (hsr : s * r = r ^ 3 * s)

/-- from the witnesses for `b ∈ {1,2,3}` to the exponent `a = 7 - b` -/
theorem class_inv {a b : ℕ} (hab : a + b = 7) (ht7 : t ^ 7 = 1)
    (hrt : t * r = r * t) (hst : t * s = s * t)
    (hr4 : r ^ 4 = 1) (hs : s * s = 1) (hsr : s * r = r ^ 3 * s)
    (h2 : t ^ b * (r * r) ∈ commutatorSet G) (h1 : t ^ b * r ∈ commutatorSet G)
    (h3 : t ^ b * s ∈ commutatorSet G) (h4 : t ^ b * (s * r) ∈ commutatorSet G) :
    t ^ a * (r * r) ∈ commutatorSet G ∧ t ^ a * r ∈ commutatorSet G ∧
      t ^ a * s ∈ commutatorSet G ∧ t ^ a * (s * r) ∈ commutatorSet G := by
  have hba : t ^ b * t ^ a = 1 := by rw [← pow_add, add_comm, hab]; exact ht7
  have cr : Commute r (t ^ a) := ((Commute.pow_left (show Commute t r from hrt) a).symm)
  have cs' : Commute s (t ^ a) := ((Commute.pow_left (show Commute t s from hst) a).symm)
  have crr : Commute (r * r) (t ^ a) := cr.mul_left cr
  have csr : Commute (s * r) (t ^ a) := cs'.mul_left cr
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : (t ^ b * (r * r))⁻¹ = t ^ a * (r * r) :=
      inv_tq crr (by calc r * r * (r * r) = r ^ 4 := by simp [pow_succ, mul_assoc]
                        _ = 1 := hr4) hba
    rw [← e]; exact inv_mem_commutatorSet h2
  · -- `t^a r = (t^b r^3)⁻¹`, and `t^b r^3 = s (t^b r) s⁻¹`
    have hr3 : t ^ b * r ^ 3 ∈ commutatorSet G := by
      have := conj_mem_commutatorSet h1 s
      have e : s * (t ^ b * r) * s⁻¹ = t ^ b * r ^ 3 := by
        have hsb : s * t ^ b = t ^ b * s := ((Commute.pow_left (show Commute t s from hst) b).symm).eq
        calc s * (t ^ b * r) * s⁻¹ = (s * t ^ b) * r * s⁻¹ := by group
          _ = t ^ b * (s * r * s⁻¹) := by rw [hsb]; group
          _ = t ^ b * r ^ 3 := by rw [hsr]; group
      rwa [e] at this
    have e : (t ^ b * r ^ 3)⁻¹ = t ^ a * r :=
      inv_tq (show Commute (r ^ 3) (t ^ a) from cr.pow_left 3)
        (by calc r ^ 3 * r = r ^ 4 := by group
              _ = 1 := hr4) hba
    rw [← e]; exact inv_mem_commutatorSet hr3
  · have e : (t ^ b * s)⁻¹ = t ^ a * s := inv_tq cs' hs hba
    rw [← e]; exact inv_mem_commutatorSet h3
  · have hq : (s * r) * (s * r) = 1 := by
      calc s * r * (s * r) = (s * r) * s * r := by group
        _ = (r ^ 3 * s) * s * r := by rw [hsr]
        _ = r ^ 3 * (s * s) * r := by group
        _ = r ^ 4 := by rw [hs]; group
        _ = 1 := hr4
    have e : (t ^ b * (s * r))⁻¹ = t ^ a * (s * r) := inv_tq csr hq hba
    rw [← e]; exact inv_mem_commutatorSet h4

end class_lemma

end CFSG.LeanEval.Ore.J4P
