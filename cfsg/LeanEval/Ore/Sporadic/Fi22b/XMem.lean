module

public import LeanEval.Ore.Sporadic.Fi22b.ClassWordsX
public import CFSG.Monster.B.Fischer.Fi22Model

/-!
# Fi22:2: a word with an odd number of `fi22U` letters is an outer element of `fi22R`
-/

public section

namespace CFSG.LeanEval.Ore.Fi22S

open CFSG.Monster.B.Fischer

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem xlt_mem_R (k : ℕ) : xlt k ∈ fi22R := by
  unfold xlt
  split
  · exact fi22U_mem_R
  · exact fi22P_le_R (lt_mem _)

theorem foldl_mem_R (W : List ℕ) : ∀ a : P, a ∈ fi22R → W.foldl (fun acc k => acc * xlt k) a ∈ fi22R := by
  induction W with
  | nil => intro a ha; exact ha
  | cons k W ih => intro a ha; exact ih _ (fi22R.mul_mem ha (xlt_mem_R k))

theorem repXP_mem_R (W : List ℕ) : repXP W ∈ fi22R :=
  foldl_mem_R W 1 fi22R.one_mem

theorem mul_U_mem_P_iff {a : P} (ha : a ∈ fi22R) : a * fi22U ∈ fi22P ↔ a ∉ fi22P := by
  constructor
  · intro h haP
    apply fi22U_not_mem
    have : a⁻¹ * (a * fi22U) ∈ fi22P := fi22P.mul_mem (fi22P.inv_mem haP) h
    simpa using this
  · intro h
    have h1 : fi22U * a ∈ fi22P := by
      rcases (mem_fi22R_iff a).1 ha with h2 | h2
      · exact absurd h2 h
      · exact h2
    have h2 := fi22U_conj_mem h1
    have e : fi22U * (fi22U * a) * fi22U⁻¹ = a * fi22U := by
      rw [fi22U_inv, ← mul_assoc, fi22U_mul_self, one_mul]
    rwa [e] at h2

theorem mul_lt_mem_P_iff {a : P} (k : ℕ) : a * lt k ∈ fi22P ↔ a ∈ fi22P := by
  constructor
  · intro h
    have := fi22P.mul_mem h (fi22P.inv_mem (lt_mem k))
    simpa using this
  · intro h; exact fi22P.mul_mem h (lt_mem k)

theorem foldl_mem_P_iff (W : List ℕ) : ∀ a : P, a ∈ fi22R →
    (W.foldl (fun acc k => acc * xlt k) a ∈ fi22P ↔ (a ∈ fi22P ↔ Even (W.count 0))) := by
  induction W with
  | nil => intro a ha; simp
  | cons k W ih =>
    intro a ha
    simp only [List.foldl_cons]
    rw [ih _ (fi22R.mul_mem ha (xlt_mem_R k))]
    by_cases hk : k = 0
    · subst hk
      have e : xlt 0 = fi22U := by simp [xlt]
      rw [e, mul_U_mem_P_iff ha, List.count_cons_self]
      rw [Nat.even_add_one]
      by_cases h1 : a ∈ fi22P <;> by_cases h2 : Even (List.count 0 W) <;> simp [h1, h2]
    · have e : xlt k = lt (k - 1) := by simp [xlt, hk]
      rw [e, mul_lt_mem_P_iff]
      have : (k == 0) = false := by simp [hk]
      rw [List.count_cons, this]
      simp

theorem repXP_not_mem_P (W : List ℕ) (h : Odd (W.count 0)) : repXP W ∉ fi22P := by
  intro hP
  have := (foldl_mem_P_iff W 1 fi22R.one_mem).1 hP
  have h1 : (1 : P) ∈ fi22P := fi22P.one_mem
  have := this.1 h1
  exact (Nat.not_even_iff_odd.2 h) this

end CFSG.LeanEval.Ore.Fi22S
