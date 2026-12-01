module

public import LeanEval.Ore.Lie.GLCore.Split2A6Core
public import LeanEval.Ore.Lie.GLCore.Split2Wprime

/-!
# split_two, regime A, `N = 6`: choosing `x₁` for a given `W' = ⟨x₂, x₃⟩ ⊂ ker (A - 1)`
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Module

variable {K : Type*} [Field K]

theorem inf_range_le_add_one {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Wp W R : Submodule K V) (hle : Wp ≤ W) (hd : finrank K W ≤ finrank K Wp + 1) :
    finrank K ↥(W ⊓ R) ≤ finrank K ↥(Wp ⊓ R) + 1 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq Wp (W ⊓ R)
  have h2 : Wp ⊓ (W ⊓ R) = Wp ⊓ R := by
    ext x; simp only [Submodule.mem_inf]
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨a, c⟩
    · rintro ⟨a, c⟩; exact ⟨a, hle a, c⟩
  rw [h2] at h1
  have h3 : finrank K ↥(Wp ⊔ (W ⊓ R)) ≤ finrank K W :=
    Submodule.finrank_mono (sup_le hle inf_le_left)
  omega

theorem sup_inf_range_le [Finite K] (hK : Nat.card K = 2) {V : Type*} [AddCommGroup V] [Module K V]
    (x₁ : V) (Wp R : Submodule K V) (hx : x₁ ∉ R ⊔ Wp) :
    (Submodule.span K {x₁} ⊔ Wp) ⊓ R ≤ Wp ⊓ R := by
  rintro w ⟨hwW, hwR⟩
  obtain ⟨y, hy, wp, hwp, rfl⟩ := Submodule.mem_sup.mp hwW
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rcases card_two_cases hK b with rfl | rfl
  · simp only [zero_smul, zero_add] at hwR ⊢
    exact ⟨hwp, hwR⟩
  · exfalso; apply hx
    simp only [one_smul] at hwR
    have : x₁ = (x₁ + wp) - wp := by abel
    rw [this]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left hwR) (Submodule.mem_sup_right hwp)


theorem frame6_noavoid [Finite K] (hK : Nat.card K = 2)
    (A : Matrix (Fin (3 + 3)) (Fin (3 + 3)) K) (hdet : A.det = 1)
    (c0 r0 : Fin (3 + 3) → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) (x₂ x₃ : Fin (3 + 3) → K)
    (hρ2 : 2 ≤ finrank K (LinearMap.range (Tl A)))
    (hx₂K : Tl A x₂ = 0) (hx₃K : Tl A x₃ = 0) (hx₂0 : x₂ ≠ 0) (hx₃ : x₃ ∉ Submodule.span K {x₂})
    (hs : finrank K ↥((Submodule.span K {x₂} ⊔ Submodule.span K {x₃}) ⊓ LinearMap.range (Tl A)) + 3 ≤
      finrank K (LinearMap.range (Tl A)))
    (hlt : 2 ^ (finrank K (LinearMap.ker (Tl A)) +
        finrank K ↥((Submodule.span K {x₂} ⊔ Submodule.span K {x₃}) ⊓ LinearMap.range (Tl A)) - 1) +
      2 ^ (0 - 1) + 2 ^ finrank K (LinearMap.ker (Tl A)) < 2 ^ (3 + 3 - 1)) :
    ∃ (x : Fin 3 → (Fin (3 + 3) → K)) (u : Fin 2 → (Fin (3 + 3) → K)),
      IsFrame2 A A⁻¹ c0 r0 x u := by
  classical
  set Wp : Submodule K (Fin (3 + 3) → K) := Submodule.span K {x₂} ⊔ Submodule.span K {x₃} with hWp
  have hS2 := finrank_comap_le_inf (Tl A) Wp
  have hWpK : ∀ w ∈ Wp, Tl A w = 0 := by
    intro w hw
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy₁
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy₂
    simp [hx₂K, hx₃K]
  obtain ⟨x₁, hx₁r, hx₁, hx₁c, -⟩ := exists_x1 hK (by norm_num) A r0 c0 hr Wp ⊥
    (finrank K (LinearMap.ker (Tl A))) (finrank K ↥(Wp ⊓ LinearMap.range (Tl A))) 0
    (by omega) (by simp) le_rfl hlt
  refine regA6_core hK A hdet c0 r0 hc x₁ x₂ x₃ hρ2 hx₂K hx₃K hx₂0 hx₃ hx₁ hx₁c (Or.inl hx₁r) ?_
  have hWd : finrank K ↥(Submodule.span K {x₁} ⊔ Wp) ≤ finrank K Wp + 1 := by
    have := s2_finrank_sup_le' (Submodule.span K {x₁}) Wp
    have := finrank_span_singleton_le' (K := K) x₁
    omega
  have := inf_range_le_add_one Wp (Submodule.span K {x₁} ⊔ Wp) (LinearMap.range (Tl A)) le_sup_right hWd
  show finrank K ↥((Submodule.span K {x₁} ⊔ Wp) ⊓ LinearMap.range (Tl A)) + 2 ≤ _
  omega

theorem frame6_avoid [Finite K] (hK : Nat.card K = 2)
    (A : Matrix (Fin (3 + 3)) (Fin (3 + 3)) K) (hdet : A.det = 1)
    (c0 r0 : Fin (3 + 3) → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) (x₂ x₃ : Fin (3 + 3) → K)
    (hρ2 : 2 ≤ finrank K (LinearMap.range (Tl A)))
    (hx₂K : Tl A x₂ = 0) (hx₃K : Tl A x₃ = 0) (hx₂0 : x₂ ≠ 0) (hx₃ : x₃ ∉ Submodule.span K {x₂})
    (hs : finrank K ↥((Submodule.span K {x₂} ⊔ Submodule.span K {x₃}) ⊓ LinearMap.range (Tl A)) + 2 ≤
      finrank K (LinearMap.range (Tl A)))
    (hlt : 2 ^ (finrank K (LinearMap.ker (Tl A)) +
        finrank K ↥((Submodule.span K {x₂} ⊔ Submodule.span K {x₃}) ⊓ LinearMap.range (Tl A)) - 1) +
      2 ^ (finrank K (LinearMap.range (Tl A)) + 2 -
        finrank K ↥((Submodule.span K {x₂} ⊔ Submodule.span K {x₃}) ⊓ LinearMap.range (Tl A)) - 1) +
      2 ^ finrank K (LinearMap.ker (Tl A)) < 2 ^ (3 + 3 - 1)) :
    ∃ (x : Fin 3 → (Fin (3 + 3) → K)) (u : Fin 2 → (Fin (3 + 3) → K)),
      IsFrame2 A A⁻¹ c0 r0 x u := by
  classical
  set Wp : Submodule K (Fin (3 + 3) → K) := Submodule.span K {x₂} ⊔ Submodule.span K {x₃} with hWp
  have hS2 := finrank_comap_le_inf (Tl A) Wp
  have hWpd : finrank K Wp ≤ 2 := s2_finrank_span_pair_le x₂ x₃
  have hQ : finrank K ↥(LinearMap.range (Tl A) ⊔ Wp) ≤ finrank K (LinearMap.range (Tl A)) + 2 -
      finrank K ↥(Wp ⊓ LinearMap.range (Tl A)) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (Tl A)) Wp
    rw [inf_comm] at h
    omega
  obtain ⟨x₁, hx₁r, hx₁, hx₁c, hx₁Q⟩ := exists_x1 hK (by norm_num) A r0 c0 hr Wp
    (LinearMap.range (Tl A) ⊔ Wp)
    (finrank K (LinearMap.ker (Tl A))) (finrank K ↥(Wp ⊓ LinearMap.range (Tl A)))
    (finrank K (LinearMap.range (Tl A)) + 2 - finrank K ↥(Wp ⊓ LinearMap.range (Tl A)))
    (by omega) hQ le_rfl hlt
  refine regA6_core hK A hdet c0 r0 hc x₁ x₂ x₃ hρ2 hx₂K hx₃K hx₂0 hx₃ hx₁ hx₁c (Or.inl hx₁r) ?_
  have := Submodule.finrank_mono (sup_inf_range_le hK x₁ Wp (LinearMap.range (Tl A)) hx₁Q)
  show finrank K ↥((Submodule.span K {x₁} ⊔ Wp) ⊓ LinearMap.range (Tl A)) + 2 ≤ _
  omega

end CFSG.LeanEval.Ore.GLCore
