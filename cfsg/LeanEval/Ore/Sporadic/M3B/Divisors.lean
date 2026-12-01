module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.NormNum.Prime

public section

namespace CFSG.LeanEval.Ore.M3B

/-- `|M| / (3^13 · 2 · |Suz|)`. -/
@[expose] def N0 : ℕ := 2 ^ 32 * 5 ^ 7 * 7 ^ 5 * 11 * 13 ^ 2 * 17 * 19 * 23 * 29 * 31 * 41 * 47 * 59 * 71

/-- the defining value of `N0` (usable outside this module) -/
theorem N0_eq : N0 = 2 ^ 32 * 5 ^ 7 * 7 ^ 5 * 11 * 13 ^ 2 * 17 * 19 * 23 * 29 * 31 * 41 * 47 * 59 * 71 := rfl

/-- All divisors of the product of a list, as a (redundant) list. -/
def divList : List ℕ → List ℕ
  | [] => [1]
  | p :: L => divList L ++ (divList L).map (p * ·)

theorem mem_divList (L : List ℕ) (hL : ∀ p ∈ L, p.Prime) :
    ∀ d, d ∣ L.prod → d ∈ divList L := by
  induction L with
  | nil => intro d hd; simpa [divList] using hd
  | cons p L ih =>
    intro d hd
    have hp : p.Prime := hL p (by simp)
    have hL' : ∀ q ∈ L, q.Prime := fun q hq => hL q (by simp [hq])
    rw [List.prod_cons] at hd
    by_cases h : p ∣ d
    · obtain ⟨e, rfl⟩ := h
      have : e ∣ L.prod := Nat.dvd_of_mul_dvd_mul_left hp.pos hd
      simp only [divList, List.mem_append, List.mem_map]
      exact Or.inr ⟨e, ih hL' e this, rfl⟩
    · have hc : p.Coprime d := (Nat.Prime.coprime_iff_not_dvd hp).2 h
      simp only [divList, List.mem_append]
      exact Or.inl (ih hL' d (hc.symm.dvd_of_dvd_mul_left hd))

theorem divList_append (A B : List ℕ) :
    ∀ d ∈ divList (A ++ B), ∃ a ∈ divList A, ∃ b ∈ divList B, d = a * b := by
  induction A with
  | nil => intro d hd; exact ⟨1, by simp [divList], d, hd, by simp⟩
  | cons p A ih =>
    intro d hd
    simp only [List.cons_append, divList, List.mem_append, List.mem_map] at hd
    rcases hd with hd | ⟨e, he, rfl⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := ih d hd
      exact ⟨a, by simp [divList, ha], b, hb, rfl⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := ih e he
      exact ⟨p * a, by simp only [divList, List.mem_append, List.mem_map]; exact Or.inr ⟨a, ha, rfl⟩,
        b, hb, (Nat.mul_assoc p a b).symm⟩

/-- The primes of `N0` coprime to `28160 = 2^9·5·11`, with multiplicity, in two halves. -/
def listA : List ℕ := [7, 7, 7, 7, 7, 13, 13]
def listB : List ℕ := [17, 19, 23, 29, 31, 41, 47, 59, 71]
def smallList : List ℕ := listA ++ listB

theorem smallList_check : ∀ d ∈ divList smallList, d % 28160 = 1 → d = 1 := by
  intro d hd
  obtain ⟨a, ha, b, hb, rfl⟩ := divList_append _ _ d hd
  have : ∀ a ∈ divList listA, ∀ b ∈ divList listB, a * b % 28160 = 1 → a * b = 1 := by
    decide +kernel
  exact fun h => this a ha b hb h

theorem no_divisor : ∀ d, d ∣ N0 → d % 28160 = 1 → d = 1 := by
  intro d hd h
  have h2 : ¬ 2 ∣ d := by omega
  have h5 : ¬ 5 ∣ d := by omega
  have h11 : ¬ 11 ∣ d := by omega
  have c2 : Nat.Coprime d (2 ^ 32) :=
    Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h2).symm
  have c5 : Nat.Coprime d (5 ^ 7) :=
    Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h5).symm
  have c11 : Nat.Coprime d 11 :=
    ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h11).symm
  have e : N0 = 2 ^ 32 * (5 ^ 7 * (11 * smallList.prod)) := by
    simp only [N0, smallList, listA, listB, List.prod_append, List.prod_cons, List.prod_nil]; norm_num
  rw [e] at hd
  have hd := c2.dvd_of_dvd_mul_left hd
  have hd := c5.dvd_of_dvd_mul_left hd
  have hd := c11.dvd_of_dvd_mul_left hd
  refine smallList_check d (mem_divList smallList ?_ d hd) h
  intro p hp
  simp only [smallList, listA, listB, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

end CFSG.LeanEval.Ore.M3B
