module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Eigenvalue pattern `(a, λ, …, λ)` for the repeated-eigenvalue glue
-/

public section

namespace CFSG.LeanEval.Ore

variable {K : Type} [Field K] [Finite K]

theorem pattern_of_exps (n e f : ℕ) (he0 : 0 < e) (heN : e < Nat.card K - 1) (hf0 : 0 < f)
    (hfN : 2 * f < Nat.card K - 1) (hefN : e + f < Nat.card K - 1) (hef : e ≠ f)
    (hsq : Even (e + f * (n - 1))) :
    ∃ a lam : K, a ≠ 0 ∧ lam ≠ 0 ∧ a ≠ lam ∧ a ≠ 1 ∧ lam ≠ 1 ∧ lam * lam ≠ 1 ∧ a * lam ≠ 1 ∧
      IsSquare (a * lam ^ (n - 1)) := by
  classical
  haveI := Fintype.ofFinite K
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hN : orderOf g = Nat.card K - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units]
  have hnot : ∀ m : ℕ, 0 < m → m < Nat.card K - 1 → g ^ m ≠ 1 := fun m hm hlt h =>
    absurd (Nat.le_of_dvd hm (orderOf_dvd_of_pow_eq_one h)) (by omega)
  refine ⟨((g ^ e : Kˣ) : K), ((g ^ f : Kˣ) : K), Units.ne_zero _, Units.ne_zero _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h' : g ^ e = g ^ f := Units.ext h
    exact hef (pow_injOn_Iio_orderOf (x := g) (by rw [Set.mem_Iio, hN]; omega) (by rw [Set.mem_Iio, hN]; omega) h')
  · intro h
    exact hnot e he0 heN (Units.ext (by simpa using h))
  · intro h
    exact hnot f hf0 (by omega) (Units.ext (by simpa using h))
  · intro h
    have : g ^ (f + f) = 1 := by rw [pow_add]; exact Units.ext (by simpa using h)
    exact hnot (f + f) (by omega) (by omega) this
  · intro h
    have : g ^ (e + f) = 1 := by rw [pow_add]; exact Units.ext (by simpa using h)
    exact hnot (e + f) (by omega) hefN this
  · obtain ⟨m, hm⟩ := hsq
    refine ⟨((g ^ m : Kˣ) : K), ?_⟩
    have : ((g ^ e : Kˣ) : K) * ((g ^ f : Kˣ) : K) ^ (n - 1) = ((g ^ (e + f * (n - 1)) : Kˣ) : K) := by
      simp [pow_add, pow_mul]
    rw [this, hm, pow_add]
    simp

theorem exists_pattern (n : ℕ) (hn : 3 ≤ n) (hq : (Odd n ∧ 5 ≤ Nat.card K) ∨ 7 ≤ Nat.card K) :
    ∃ a lam : K, a ≠ 0 ∧ lam ≠ 0 ∧ a ≠ lam ∧ a ≠ 1 ∧ lam ≠ 1 ∧ lam * lam ≠ 1 ∧ a * lam ≠ 1 ∧
      IsSquare (a * lam ^ (n - 1)) := by
  rcases Nat.even_or_odd n with he | ho
  · have hq7 : 7 ≤ Nat.card K := by
      rcases hq with ⟨h1, _⟩ | h
      · exact absurd he (Nat.not_even_iff_odd.2 h1)
      · exact h
    refine pattern_of_exps n 3 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    obtain ⟨m, hm⟩ := he
    exact ⟨m + 1, by omega⟩
  · have hq5 : 5 ≤ Nat.card K := by
      rcases hq with ⟨_, h1⟩ | h
      · exact h1
      · omega
    refine pattern_of_exps n 2 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    obtain ⟨m, hm⟩ := ho
    exact ⟨m + 1, by omega⟩

end CFSG.LeanEval.Ore
