module

public import LeanEval.Ore.Lie.GLCore.Split2Hyper

/-!
# split_two (regime A): choosing `W' = ⟨x₂, x₃⟩ ⊂ ker (A-1)` with small intersection with `range (A-1)`
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Module

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem exists_mem_not_mem_of_finrank_lt (P Q : Submodule K V) (h : finrank K Q < finrank K P) :
    ∃ x ∈ P, x ∉ Q := by
  by_contra hcon
  push Not at hcon
  exact absurd (Submodule.finrank_mono (fun x hx => hcon x hx)) (by omega)

theorem s2_finrank_span_pair_le (a b : V) :
    finrank K ↥(Submodule.span K {a} ⊔ Submodule.span K {b}) ≤ 2 := by
  have h := s2_finrank_sup_le' (Submodule.span K {a}) (Submodule.span K {b})
  have h1 : finrank K (Submodule.span K {a}) ≤ 1 := by
    have := finrank_span_le_card (R := K) ({a} : Set V); simpa using this
  have h2 : finrank K (Submodule.span K {b}) ≤ 1 := by
    have := finrank_span_le_card (R := K) ({b} : Set V); simpa using this
  omega

theorem exists_Wprime [Finite K] (hK : Nat.card K = 2) (Kr Rt : Submodule K V) (k ρ : ℕ)
    (hk : finrank K Kr = k) (hρ : finrank K Rt = ρ) (hk2 : 2 ≤ k) (hρ2 : 2 ≤ ρ) (hsum : 7 ≤ k + ρ) :
    ∃ x₂ ∈ Kr, ∃ x₃ ∈ Kr, x₂ ≠ 0 ∧ x₃ ∉ Submodule.span K {x₂} ∧
      finrank K ↥((Submodule.span K {x₂} ⊔ Submodule.span K {x₃}) ⊓ Rt) + 2 ≤ ρ ∧
      (ρ ≤ 3 → x₂ ∉ Rt) := by
  have hspan1 : ∀ x : V, finrank K ↥(Submodule.span K {x}) ≤ 1 := fun x => by
    have := finrank_span_le_card (R := K) ({x} : Set V); simpa using this
  have hbot : (⊥ : Submodule K V) ≠ ⊤ ∨ True := Or.inr trivial
  by_cases hρ4 : 4 ≤ ρ
  · obtain ⟨x₂, hx₂K, hx₂0⟩ := exists_mem_not_mem_of_finrank_lt Kr (⊥ : Submodule K V)
      (by simp; omega)
    obtain ⟨x₃, hx₃K, hx₃⟩ := exists_mem_not_mem_of_finrank_lt Kr (Submodule.span K {x₂})
      (by have := hspan1 x₂; omega)
    refine ⟨x₂, hx₂K, x₃, hx₃K, by simpa using hx₂0, hx₃, ?_, fun h => absurd h (by omega)⟩
    have := s2_finrank_span_pair_le (K := K) x₂ x₃
    have := Submodule.finrank_mono (inf_le_left : (Submodule.span K {x₂} ⊔ Submodule.span K {x₃}) ⊓ Rt ≤ _)
    omega
  · by_cases hρ3 : ρ = 3
    · subst hρ3
      obtain ⟨x₂, hx₂K, hx₂R⟩ := exists_mem_not_mem_of_finrank_lt Kr Rt (by omega)
      obtain ⟨x₃, hx₃K, hx₃⟩ := exists_mem_not_mem_of_finrank_lt Kr (Submodule.span K {x₂})
        (by have := hspan1 x₂; omega)
      have hx₂0 : x₂ ≠ 0 := by rintro rfl; exact hx₂R (Submodule.zero_mem _)
      refine ⟨x₂, hx₂K, x₃, hx₃K, hx₂0, hx₃, ?_, fun _ => hx₂R⟩
      by_contra hcon
      have h2 : 2 ≤ finrank K ↥((Submodule.span K {x₂} ⊔ Submodule.span K {x₃}) ⊓ Rt) := by omega
      have hW := s2_finrank_span_pair_le (K := K) x₂ x₃
      have heq := Submodule.eq_of_le_of_finrank_le
        (inf_le_left : (Submodule.span K {x₂} ⊔ Submodule.span K {x₃}) ⊓ Rt ≤ _) (by omega)
      apply hx₂R
      have hmem : x₂ ∈ Submodule.span K {x₂} ⊔ Submodule.span K {x₃} :=
        Submodule.mem_sup_left (Submodule.mem_span_singleton_self x₂)
      rw [← heq] at hmem
      exact hmem.2
    · have hρ2' : ρ = 2 := by omega
      subst hρ2'
      obtain ⟨x₂, hx₂K, hx₂R⟩ := exists_mem_not_mem_of_finrank_lt Kr Rt (by omega)
      obtain ⟨x₃, hx₃K, hx₃⟩ := exists_mem_not_mem_of_finrank_lt Kr (Rt ⊔ Submodule.span K {x₂})
        (by have := s2_finrank_sup_le' Rt (Submodule.span K {x₂}); have := hspan1 x₂; omega)
      have hx₂0 : x₂ ≠ 0 := by rintro rfl; exact hx₂R (Submodule.zero_mem _)
      have hx₃' : x₃ ∉ Submodule.span K {x₂} := fun h => hx₃ (Submodule.mem_sup_right h)
      refine ⟨x₂, hx₂K, x₃, hx₃K, hx₂0, hx₃', ?_, fun _ => hx₂R⟩
      have hbot' : (Submodule.span K {x₂} ⊔ Submodule.span K {x₃}) ⊓ Rt = ⊥ := by
        rw [eq_bot_iff]
        rintro w ⟨hwW, hwR⟩
        obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hwW
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy₁
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy₂
        rcases card_two_cases hK a with rfl | rfl <;> rcases card_two_cases hK b with rfl | rfl
        · simp
        · exfalso; apply hx₃
          simp only [zero_smul, zero_add, one_smul] at hwR
          exact Submodule.mem_sup_left hwR
        · exfalso; apply hx₂R
          simpa using hwR
        · exfalso; apply hx₃
          simp only [one_smul] at hwR
          have : x₃ = (x₂ + x₃) - x₂ := by abel
          rw [this]
          exact Submodule.sub_mem _ (Submodule.mem_sup_left hwR)
            (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x₂))
      rw [hbot']; simp
end CFSG.LeanEval.Ore.GLCore
