module

public import LeanEval.Ore.Lie.GLCore.Split2A6W
public import LeanEval.Ore.Lie.GLCore.Split2Exc2

/-!
# split_two, regime A, `N = 6`: the three cases `(k, ρ) ∈ {(2,4), (3,3), (4,2)}`
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Module

variable {K : Type*} [Field K]

theorem rn6 (A : Matrix (Fin (3 + 3)) (Fin (3 + 3)) K) :
    finrank K (LinearMap.range (Tl A)) + finrank K (LinearMap.ker (Tl A)) = 6 := by
  have h := LinearMap.finrank_range_add_finrank_ker (Tl A)
  simpa using h

/-- Case `(k, ρ) = (2, 4)`. -/
theorem frame6_24 [Finite K] (hK : Nat.card K = 2)
    (A : Matrix (Fin (3 + 3)) (Fin (3 + 3)) K) (hdet : A.det = 1)
    (c0 r0 : Fin (3 + 3) → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0)
    (hk : finrank K (LinearMap.ker (Tl A)) = 2) (hρ : finrank K (LinearMap.range (Tl A)) = 4) :
    ∃ (x : Fin 3 → (Fin (3 + 3) → K)) (u : Fin 2 → (Fin (3 + 3) → K)),
      IsFrame2 A A⁻¹ c0 r0 x u := by
  classical
  obtain ⟨x₂, hx₂K, hx₂R⟩ := exists_mem_not_mem_of_finrank_lt (LinearMap.ker (Tl A)) (⊥ : Submodule K _)
    (by rw [finrank_bot]; omega)
  have hx₂0 : x₂ ≠ 0 := by rintro rfl; simp at hx₂R
  obtain ⟨x₃, hx₃K, hx₃⟩ := exists_mem_not_mem_of_finrank_lt (LinearMap.ker (Tl A))
    (Submodule.span K {x₂}) (by have := finrank_span_singleton_le' (K := K) x₂; omega)
  have hx₂K' : Tl A x₂ = 0 := hx₂K
  have hx₃K' : Tl A x₃ = 0 := hx₃K
  have hWpd : finrank K ↥(Submodule.span K {x₂} ⊔ Submodule.span K {x₃}) ≤ 2 :=
    s2_finrank_span_pair_le x₂ x₃
  obtain ⟨a, ha⟩ : ∃ a, finrank K ↥((Submodule.span K {x₂} ⊔ Submodule.span K {x₃}) ⊓
      LinearMap.range (Tl A)) = a := ⟨_, rfl⟩
  have ha2 : a ≤ 2 := by
    have := Submodule.finrank_mono (inf_le_left : (Submodule.span K {x₂} ⊔ Submodule.span K {x₃}) ⊓
      LinearMap.range (Tl A) ≤ _)
    omega
  by_cases ha2' : a = 2
  · refine frame6_avoid hK A hdet c0 r0 hc hr x₂ x₃ (by omega) hx₂K' hx₃K' hx₂0 hx₃
      (by rw [ha, hρ]; omega) ?_
    rw [ha, hk, hρ, ha2']; norm_num
  · refine frame6_noavoid hK A hdet c0 r0 hc hr x₂ x₃ (by omega) hx₂K' hx₃K' hx₂0 hx₃
      (by rw [ha, hρ]; omega) ?_
    rw [ha, hk]
    have : a ≤ 1 := by omega
    interval_cases a <;> norm_num

theorem wp_inf_range_bot [Finite K] (hK : Nat.card K = 2) {V : Type*} [AddCommGroup V] [Module K V]
    (Kr R : Submodule K V) (x₂ x₃ : V) (hx₂K : x₂ ∈ Kr) (hx₃K : x₃ ∈ Kr)
    (hx₂ : x₂ ∉ Kr ⊓ R) (hx₃ : x₃ ∉ (Kr ⊓ R) ⊔ Submodule.span K {x₂}) :
    (Submodule.span K {x₂} ⊔ Submodule.span K {x₃}) ⊓ R = ⊥ := by
  rw [eq_bot_iff]
  rintro w ⟨hwW, hwR⟩
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hwW
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy₁
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy₂
  have hwK : a • x₂ + b • x₃ ∈ Kr :=
    Kr.add_mem (Kr.smul_mem _ hx₂K) (Kr.smul_mem _ hx₃K)
  have hwL : a • x₂ + b • x₃ ∈ Kr ⊓ R := ⟨hwK, hwR⟩
  rcases card_two_cases hK b with rfl | rfl
  · rcases card_two_cases hK a with rfl | rfl
    · simp
    · exfalso; apply hx₂; simpa using hwL
  · exfalso; apply hx₃
    have : x₃ = (a • x₂ + (1 : K) • x₃) - a • x₂ := by simp
    rw [this]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (by simpa using hwL))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x₂)))

theorem wp_inf_range_le [Finite K] (hK : Nat.card K = 2) {V : Type*} [AddCommGroup V] [Module K V]
    (Kr R : Submodule K V) (x₂ x₃ : V) (hx₂K : x₂ ∈ Kr) (hx₃K : x₃ ∈ Kr)
    (hx₂ : x₂ ∈ R) (hx₃ : x₃ ∉ Kr ⊓ R) :
    (Submodule.span K {x₂} ⊔ Submodule.span K {x₃}) ⊓ R ≤ Submodule.span K {x₂} := by
  rintro w ⟨hwW, hwR⟩
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hwW
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy₁
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy₂
  rcases card_two_cases hK b with rfl | rfl
  · simpa using Submodule.smul_mem _ a (Submodule.mem_span_singleton_self x₂)
  · exfalso; apply hx₃
    refine ⟨hx₃K, ?_⟩
    have : x₃ = (a • x₂ + (1 : K) • x₃) - a • x₂ := by simp
    rw [this]
    exact R.sub_mem hwR (R.smul_mem _ hx₂)

/-- Case `(k, ρ) = (3, 3)`. -/
theorem frame6_33 [Finite K] (hK : Nat.card K = 2)
    (A : Matrix (Fin (3 + 3)) (Fin (3 + 3)) K) (hdet : A.det = 1)
    (hexc : ¬ Exc2 A) (c0 r0 : Fin (3 + 3) → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0)
    (hk : finrank K (LinearMap.ker (Tl A)) = 3) (hρ : finrank K (LinearMap.range (Tl A)) = 3) :
    ∃ (x : Fin 3 → (Fin (3 + 3) → K)) (u : Fin 2 → (Fin (3 + 3) → K)),
      IsFrame2 A A⁻¹ c0 r0 x u := by
  classical
  have hρ' : finrank K (LinearMap.range (Tl A)) = 3 := hρ
  have hk' : finrank K (LinearMap.ker (Tl A)) = 3 := hk
  have hcle : finrank K ↥((LinearMap.ker (Tl A)) ⊓ (LinearMap.range (Tl A))) ≤ 3 := (Submodule.finrank_mono inf_le_left).trans (le_of_eq hk)
  have hc3 : finrank K ↥((LinearMap.ker (Tl A)) ⊓ (LinearMap.range (Tl A))) ≠ 3 := by
    intro h3
    apply hexc
    have hKR : (LinearMap.ker (Tl A)) = (LinearMap.range (Tl A)) := by
      have h1 : (LinearMap.ker (Tl A)) ⊓ (LinearMap.range (Tl A)) = (LinearMap.ker (Tl A)) := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
      have h2 : (LinearMap.ker (Tl A)) ≤ (LinearMap.range (Tl A)) := h1 ▸ inf_le_right
      exact Submodule.eq_of_le_of_finrank_le h2 (by omega)
    refine ⟨rfl, Or.inr ⟨?_, ?_⟩⟩
    · apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      have hv : Tl A v ∈ (LinearMap.ker (Tl A)) := by rw [hKR]; exact ⟨v, rfl⟩
      have : Tl A (Tl A v) = 0 := hv
      simp only [Matrix.toLin'_apply, Matrix.zero_mulVec]
      rw [← Matrix.mulVec_mulVec]; exact this
    · exact hρ
  by_cases hc2 : finrank K ↥((LinearMap.ker (Tl A)) ⊓ (LinearMap.range (Tl A))) = 2
  · -- a = 1: avoid
    obtain ⟨x₂, hx₂L, hx₂0'⟩ := exists_mem_not_mem_of_finrank_lt ((LinearMap.ker (Tl A)) ⊓ (LinearMap.range (Tl A))) (⊥ : Submodule K _)
      (by rw [finrank_bot]; omega)
    have hx₂0 : x₂ ≠ 0 := by rintro rfl; simp at hx₂0'
    obtain ⟨x₃, hx₃K, hx₃L⟩ := exists_mem_not_mem_of_finrank_lt (LinearMap.ker (Tl A)) ((LinearMap.ker (Tl A)) ⊓ (LinearMap.range (Tl A))) (by omega)
    have hx₂K : x₂ ∈ (LinearMap.ker (Tl A)) := hx₂L.1
    have hx₃ : x₃ ∉ Submodule.span K {x₂} := fun h => hx₃L (by
      have : Submodule.span K {x₂} ≤ (LinearMap.ker (Tl A)) ⊓ (LinearMap.range (Tl A)) := by
        rw [Submodule.span_le]; intro y hy; rw [Set.mem_singleton_iff.mp hy]; exact hx₂L
      exact this h)
    have hle := wp_inf_range_le hK (LinearMap.ker (Tl A)) (LinearMap.range (Tl A)) x₂ x₃ hx₂K hx₃K hx₂L.2 hx₃L
    have ha : finrank K ↥((Submodule.span K {x₂} ⊔ Submodule.span K {x₃}) ⊓ (LinearMap.range (Tl A))) ≤ 1 :=
      (Submodule.finrank_mono hle).trans (finrank_span_singleton_le' x₂)
    obtain ⟨a, ha'⟩ : ∃ a, finrank K ↥((Submodule.span K {x₂} ⊔ Submodule.span K {x₃}) ⊓ (LinearMap.range (Tl A))) = a :=
      ⟨_, rfl⟩
    refine frame6_avoid hK A hdet c0 r0 hc hr x₂ x₃ (by omega) hx₂K hx₃K hx₂0 hx₃ ?_ ?_
    · show finrank K ↥((Submodule.span K {x₂} ⊔ Submodule.span K {x₃}) ⊓ (LinearMap.range (Tl A))) + 2 ≤ finrank K (LinearMap.range (Tl A))
      omega
    · show 2 ^ (finrank K (LinearMap.ker (Tl A)) + finrank K ↥((Submodule.span K {x₂} ⊔ Submodule.span K {x₃}) ⊓ (LinearMap.range (Tl A))) - 1) +
        2 ^ (finrank K (LinearMap.range (Tl A)) + 2 - finrank K ↥((Submodule.span K {x₂} ⊔ Submodule.span K {x₃}) ⊓ (LinearMap.range (Tl A))) - 1) +
        2 ^ finrank K (LinearMap.ker (Tl A)) < 2 ^ (3 + 3 - 1)
      rw [ha', hk, hρ]
      have : a ≤ 1 := by omega
      interval_cases a <;> norm_num
  · -- a = 0: no avoidance
    have hc1 : finrank K ↥((LinearMap.ker (Tl A)) ⊓ (LinearMap.range (Tl A))) ≤ 1 := by omega
    obtain ⟨x₂, hx₂K, hx₂L⟩ := exists_mem_not_mem_of_finrank_lt (LinearMap.ker (Tl A)) ((LinearMap.ker (Tl A)) ⊓ (LinearMap.range (Tl A))) (by omega)
    obtain ⟨x₃, hx₃K, hx₃L⟩ := exists_mem_not_mem_of_finrank_lt (LinearMap.ker (Tl A)) (((LinearMap.ker (Tl A)) ⊓ (LinearMap.range (Tl A))) ⊔ Submodule.span K {x₂})
      (by have := s2_finrank_sup_le' ((LinearMap.ker (Tl A)) ⊓ (LinearMap.range (Tl A))) (Submodule.span K {x₂})
          have := finrank_span_singleton_le' (K := K) x₂; omega)
    have hx₂0 : x₂ ≠ 0 := by rintro rfl; exact hx₂L (Submodule.zero_mem _)
    have hx₃ : x₃ ∉ Submodule.span K {x₂} := fun h => hx₃L (Submodule.mem_sup_right h)
    have hbot := wp_inf_range_bot hK (LinearMap.ker (Tl A)) (LinearMap.range (Tl A)) x₂ x₃ hx₂K hx₃K hx₂L hx₃L
    refine frame6_noavoid hK A hdet c0 r0 hc hr x₂ x₃ (by omega) hx₂K hx₃K hx₂0 hx₃ ?_ ?_
    · rw [hbot, finrank_bot, hρ']
    · rw [hbot, finrank_bot, hk']; norm_num

/-- Case `(k, ρ) = (4, 2)`: here `x₁` is chosen first. -/
theorem frame6_42 [Finite K] (hK : Nat.card K = 2)
    (A : Matrix (Fin (3 + 3)) (Fin (3 + 3)) K) (hdet : A.det = 1)
    (c0 r0 : Fin (3 + 3) → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0)
    (hk : finrank K (LinearMap.ker (Tl A)) = 4) (hρ : finrank K (LinearMap.range (Tl A)) = 2) :
    ∃ (x : Fin 3 → (Fin (3 + 3) → K)) (u : Fin 2 → (Fin (3 + 3) → K)),
      IsFrame2 A A⁻¹ c0 r0 x u := by
  classical
  -- step 1: x₁
  let S : Fin 4 → Set (Fin (3 + 3) → K) := ![{x | r0 ⬝ᵥ x = 0},
    {x | x ∈ LinearMap.ker (Tl A) ∧ r0 ⬝ᵥ x ≠ 0}, {x | x ∈ LinearMap.range (Tl A) ∧ r0 ⬝ᵥ x ≠ 0},
    {x | Tl A x = c0}]
  have hbd : ∑ i, (S i).ncard < Nat.card (Fin (3 + 3) → K) := by
    rw [natCard_vec hK]
    have b0 : ({x | r0 ⬝ᵥ x = 0} : Set (Fin (3 + 3) → K)).ncard ≤ 2 ^ (3 + 3 - 1) :=
      ncard_dot_zero_le hK r0 hr
    have b1 := ncard_inter_hyper_le hK r0 (LinearMap.ker (Tl A)) 4 (le_of_eq hk)
    have b2 := ncard_inter_hyper_le hK r0 (LinearMap.range (Tl A)) 2 (le_of_eq hρ)
    have b3 : ({x | Tl A x = c0} : Set (Fin (3 + 3) → K)).ncard ≤ 2 ^ 4 := by
      by_cases hne : ({x | Tl A x = c0} : Set (Fin (3 + 3) → K)).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        have : AffLE (K := K) ({x | Tl A x = c0} : Set (Fin (3 + 3) → K)) 4 := by
          refine ⟨x₀, LinearMap.ker (Tl A), le_of_eq hk, fun s hs => ?_⟩
          show Tl A (s - x₀) = 0
          rw [map_sub, show Tl A s = c0 from hs, show Tl A x₀ = c0 from hx₀, sub_self]
        exact this.ncard_le hK
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp
    rw [Fin.sum_univ_four]
    have e0 : 2 ^ (3 + 3 - 1) = 32 := by norm_num
    have e1 : 2 ^ (4 - 1) = 8 := by norm_num
    have e2 : 2 ^ (2 - 1) = 2 := by norm_num
    have e3 : 2 ^ 4 = 16 := by norm_num
    have e4 : 2 ^ (3 + 3) = 64 := by norm_num
    rw [e0] at b0
    rw [e1] at b1
    rw [e2] at b2
    rw [e3] at b3
    rw [e4]
    change ({x | r0 ⬝ᵥ x = 0} : Set (Fin (3 + 3) → K)).ncard +
      ({x | x ∈ LinearMap.ker (Tl A) ∧ r0 ⬝ᵥ x ≠ 0} : Set (Fin (3 + 3) → K)).ncard +
      ({x | x ∈ LinearMap.range (Tl A) ∧ r0 ⬝ᵥ x ≠ 0} : Set (Fin (3 + 3) → K)).ncard +
      ({x | Tl A x = c0} : Set (Fin (3 + 3) → K)).ncard < 64
    omega
  obtain ⟨x₁, hx⟩ := exists_not_mem_of_sum_lt S hbd
  have x0 : ¬ r0 ⬝ᵥ x₁ = 0 := fun h => hx 0 h
  have x1K : x₁ ∉ LinearMap.ker (Tl A) := fun h => hx 1 ⟨h, x0⟩
  have x1R : x₁ ∉ LinearMap.range (Tl A) := fun h => hx 2 ⟨h, x0⟩
  have x1c : Tl A x₁ ≠ c0 := fun h => hx 3 h
  -- step 2: x₂, x₃
  have hM1 : finrank K ↥(LinearMap.range (Tl A) ⊔ Submodule.span K {x₁}) ≤ 3 := by
    have := s2_finrank_sup_le' (LinearMap.range (Tl A)) (Submodule.span K {x₁})
    have := finrank_span_singleton_le' (K := K) x₁
    omega
  obtain ⟨x₂, hx₂K, hx₂M⟩ := exists_mem_not_mem_of_finrank_lt (LinearMap.ker (Tl A))
    (LinearMap.range (Tl A) ⊔ Submodule.span K {x₁}) (by omega)
  set M := (LinearMap.range (Tl A) ⊔ Submodule.span K {x₁}) ⊔ Submodule.span K {x₂} with hMdef
  have hMd : finrank K ↥M ≤ 4 := by
    have := s2_finrank_sup_le' (LinearMap.range (Tl A) ⊔ Submodule.span K {x₁}) (Submodule.span K {x₂})
    have := finrank_span_singleton_le' (K := K) x₂
    have e : finrank K ↥M = finrank K ↥((LinearMap.range (Tl A) ⊔ Submodule.span K {x₁}) ⊔
      Submodule.span K {x₂}) := rfl
    omega
  have hKM : ¬ LinearMap.ker (Tl A) ≤ M := by
    intro hle
    have heq : LinearMap.ker (Tl A) = M := Submodule.eq_of_le_of_finrank_le hle (by omega)
    apply x1K
    rw [heq]
    exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x₁))
  obtain ⟨x₃, hx₃K, hx₃M⟩ : ∃ x ∈ LinearMap.ker (Tl A), x ∉ M := by
    by_contra hcon; push Not at hcon; exact hKM (fun x hx => hcon x hx)
  have hx₂0 : x₂ ≠ 0 := by rintro rfl; exact hx₂M (Submodule.zero_mem _)
  have hx₃ : x₃ ∉ Submodule.span K {x₂} := fun h => hx₃M (Submodule.mem_sup_right h)
  have hx₂R : x₂ ∉ LinearMap.range (Tl A) := fun h => hx₂M (Submodule.mem_sup_left h)
  have hx₂L : x₂ ∉ LinearMap.ker (Tl A) ⊓ LinearMap.range (Tl A) := fun h => hx₂R h.2
  have hx₃L : x₃ ∉ (LinearMap.ker (Tl A) ⊓ LinearMap.range (Tl A)) ⊔ Submodule.span K {x₂} := by
    intro h
    apply hx₃M
    have hle' : (LinearMap.ker (Tl A) ⊓ LinearMap.range (Tl A)) ⊔ Submodule.span K {x₂} ≤ M :=
      sup_le (inf_le_right.trans (le_sup_left.trans le_sup_left)) le_sup_right
    exact hle' h
  have hbot := wp_inf_range_bot hK (LinearMap.ker (Tl A)) (LinearMap.range (Tl A)) x₂ x₃ hx₂K hx₃K hx₂L hx₃L
  set Wp := Submodule.span K {x₂} ⊔ Submodule.span K {x₃} with hWp
  have hx₁Q : x₁ ∉ LinearMap.range (Tl A) ⊔ Wp := by
    intro h
    obtain ⟨r, hr', w, hw, hsum⟩ := Submodule.mem_sup.mp h
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy₁
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy₂
    have hx1M : x₁ ∈ M := Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x₁))
    have hrM : r ∈ M := Submodule.mem_sup_left (Submodule.mem_sup_left hr')
    have hx2M' : x₂ ∈ M := Submodule.mem_sup_right (Submodule.mem_span_singleton_self x₂)
    rcases card_two_cases hK a with rfl | rfl <;> rcases card_two_cases hK b with rfl | rfl
    · simp only [zero_smul, add_zero] at hsum
      exact x1R (hsum ▸ hr')
    · apply hx₃M
      simp only [zero_smul, zero_add, one_smul] at hsum
      have : x₃ = x₁ - r := by rw [← hsum]; abel
      rw [this]; exact M.sub_mem hx1M hrM
    · apply hx₂M
      simp only [zero_smul, add_zero, one_smul] at hsum
      have : x₂ = x₁ - r := by rw [← hsum]; abel
      rw [this]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x₁)) (Submodule.mem_sup_left hr')
    · apply hx₃M
      simp only [one_smul] at hsum
      have : x₃ = (x₁ - r) - x₂ := by rw [← hsum]; abel
      rw [this]; exact M.sub_mem (M.sub_mem hx1M hrM) hx2M'
  have hle := sup_inf_range_le hK x₁ Wp (LinearMap.range (Tl A)) hx₁Q
  rw [hbot] at hle
  have hx₁ : x₁ ∉ Wp.comap (Tl A) := by
    intro h
    have h1 : Tl A x₁ ∈ Wp ⊓ LinearMap.range (Tl A) := ⟨h, ⟨x₁, rfl⟩⟩
    rw [inf_comm] at h1 
    have : Tl A x₁ = 0 := by
      rw [inf_comm, hbot] at h1
      simpa using h1
    exact x1K this
  refine regA6_core hK A hdet c0 r0 hc x₁ x₂ x₃ (by omega) hx₂K hx₃K hx₂0 hx₃ hx₁ x1c (Or.inl x0) ?_
  have h0 : finrank K ↥((Submodule.span K {x₁} ⊔ (Submodule.span K {x₂} ⊔ Submodule.span K {x₃})) ⊓
      LinearMap.range (Tl A)) = 0 := by
    rw [Submodule.finrank_eq_zero]; exact le_bot_iff.mp hle
  omega

end CFSG.LeanEval.Ore.GLCore
