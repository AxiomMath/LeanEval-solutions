module

public import LeanEval.Ore.Lie.GLCore.Split2Wprime
public import LeanEval.Ore.Lie.GLCore.Split2Num
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# split_two, regime A (`dim ker (A-1) ≥ 2`), `N ≥ 7`
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Module

variable {K : Type*} [Field K]

theorem range_Ml_le {N : ℕ} (A Ai : Matrix (Fin N) (Fin N) K) (hAi : Ai * A = 1) (hA : A * Ai = 1) :
    LinearMap.range (Matrix.mulVecLin (Ai - 1)) ≤ LinearMap.range (Tl A) := by
  rintro _ ⟨v, rfl⟩
  refine ⟨-(Ai *ᵥ v), ?_⟩
  show (A - 1) *ᵥ (-(Ai *ᵥ v)) = (Ai - 1) *ᵥ v
  rw [Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.mulVec_mulVec, hA,
    Matrix.one_mulVec, Matrix.one_mulVec]
  abel

theorem finrank_comap_le_inf {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : V →ₗ[K] V) (p : Submodule K V) :
    finrank K ↥(p.comap f) ≤ finrank K ↥(p ⊓ LinearMap.range f) + finrank K ↥(LinearMap.ker f) := by
  have h : p.comap f = (p ⊓ LinearMap.range f).comap f := by
    ext x; simp
  rw [h]
  exact finrank_comap_le f _

theorem regA_finish [Finite K] (hK : Nat.card K = 2) (n : ℕ) (hn : 4 ≤ n)
    (A : Matrix (Fin (3 + n)) (Fin (3 + n)) K) (hdet : A.det = 1)
    (c0 r0 : Fin (3 + n) → K) (hc : c0 ≠ 0) (x₁ x₂ x₃ : Fin (3 + n) → K)
    (hρ2 : 2 ≤ finrank K (LinearMap.range (Tl A)))
    (hx₂K : Tl A x₂ = 0) (hx₃K : Tl A x₃ = 0) (hx₂0 : x₂ ≠ 0)
    (hx₃ : x₃ ∉ Submodule.span K {x₂})
    (hx₁ : x₁ ∉ (Submodule.span K {x₂} ⊔ Submodule.span K {x₃}).comap (Tl A))
    (hx₁c : Tl A x₁ ≠ c0) (hx₁r : r0 ⬝ᵥ x₁ ≠ 0)
    (hWR : finrank K ↥((Submodule.span K {x₁} ⊔ (Submodule.span K {x₂} ⊔ Submodule.span K {x₃})) ⊓
      LinearMap.range (Tl A)) + 2 ≤ finrank K (LinearMap.range (Tl A)))
    (hker : 2 ≤ finrank K (LinearMap.ker (Tl A))) :
    ∃ (x : Fin 3 → (Fin (3 + n) → K)) (u : Fin 2 → (Fin (3 + n) → K)),
      IsFrame2 A A⁻¹ c0 r0 x u := by
  classical
  have hu : IsUnit A.det := by rw [hdet]; exact isUnit_one
  have hA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hu
  have hAi : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hu
  set Wp : Submodule K (Fin (3 + n) → K) := Submodule.span K {x₂} ⊔ Submodule.span K {x₃} with hWp
  set W : Submodule K (Fin (3 + n) → K) := Submodule.span K {x₁} ⊔ Wp with hW
  have hrn := LinearMap.finrank_range_add_finrank_ker (Tl A)
  have hfr : finrank K (Fin (3 + n) → K) = 3 + n := by simp
  set ρ := finrank K (LinearMap.range (Tl A)) with hρ
  set k := finrank K (LinearMap.ker (Tl A)) with hk
  -- basic facts
  have hWpK : ∀ w ∈ Wp, Tl A w = 0 := by
    intro w hw
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy₁
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy₂
    simp [hx₂K, hx₃K]
  have hWpc : Wp ≤ Wp.comap (Tl A) := fun w hw => by
    show Tl A w ∈ Wp
    rw [hWpK w hw]; exact Wp.zero_mem
  have hx₁Wp : x₁ ∉ Wp := fun h => hx₁ (hWpc h)
  have hTx₁Wp : Tl A x₁ ∉ Wp := fun h => hx₁ h
  have hmapW : W.map (Tl A) = Submodule.span K {Tl A x₁} := by
    rw [hW, Submodule.map_sup, Submodule.map_span, Set.image_singleton]
    have : Wp.map (Tl A) = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨w, hw, rfl⟩
      rw [hWpK w hw]; exact Submodule.zero_mem _
    rw [this, sup_bot_eq]
  have hdisj : Disjoint W (W.map (Tl A)) := by
    rw [hmapW, Submodule.disjoint_def]
    intro z hzW hz
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rcases card_two_cases hK b with rfl | rfl
    · simp
    · exfalso
      rw [one_smul] at hzW
      obtain ⟨y₁, hy₁, w, hw, hsum⟩ := Submodule.mem_sup.mp hzW
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy₁
      rcases card_two_cases hK a with rfl | rfl
      · apply hTx₁Wp
        simp only [zero_smul, zero_add] at hsum
        rw [← hsum]; exact hw
      · apply hx₁Wp
        simp only [one_smul] at hsum
        have hAw : A *ᵥ w = w := by
          have := hWpK w hw
          rw [Tl_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at this
          exact this
        have h2K := card_two_char hK
        have hAx : A *ᵥ x₁ = w := by
          have e1 : A *ᵥ x₁ = Tl A x₁ + x₁ := by simp [Tl_apply, Matrix.sub_mulVec]
          rw [e1, ← hsum]
          have : x₁ + x₁ = 0 := by rw [← two_smul K x₁, h2K, zero_smul]
          calc x₁ + w + x₁ = (x₁ + x₁) + w := by abel
            _ = w := by rw [this, zero_add]
        have : x₁ = A⁻¹ *ᵥ w := by
          rw [← hAx, Matrix.mulVec_mulVec, hAi, Matrix.one_mulVec]
        have hiw : A⁻¹ *ᵥ w = w := by
          conv_lhs => rw [← hAw]
          rw [Matrix.mulVec_mulVec, hAi, Matrix.one_mulVec]
        rw [this, hiw]; exact hw
  have hc0 : c0 ∉ W.map (Tl A) := by
    rw [hmapW]
    intro h
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp h
    rcases card_two_cases hK b with rfl | rfl
    · simp at hb; exact hc hb.symm
    · simp at hb; exact hx₁c hb
  have hind : LinearIndependent K ![x₁, x₃, x₂] :=
    linIndep_three x₂ x₃ x₁ hx₂0 hx₃ hx₁Wp
  have hspan : Submodule.span K (Set.range ![x₁, x₃, x₂]) = W := by
    rw [span_range_three x₂ x₃ x₁, hW, hWp, bot_sup_eq, sup_comm]
  -- dimensions
  have hsp1 : ∀ x : Fin (3 + n) → K, finrank K ↥(Submodule.span K {x}) ≤ 1 := fun x => by
    have := finrank_span_le_card (R := K) ({x} : Set (Fin (3 + n) → K)); simpa using this
  have hWpd : finrank K Wp ≤ 2 := s2_finrank_span_pair_le x₂ x₃
  have hWd : finrank K W ≤ 3 := by
    have := s2_finrank_sup_le' (Submodule.span K {x₁}) Wp
    have := hsp1 x₁
    have e : finrank K W = finrank K ↥(Submodule.span K {x₁} ⊔ Wp) := rfl
    omega
  have hZd : finrank K ↥(W.map (Tl A)) ≤ 1 := by rw [hmapW]; exact hsp1 _
  have hYd : finrank K ↥(W ⊔ W.map (Tl A)) ≤ 4 := by
    have := s2_finrank_sup_le' W (W.map (Tl A))
    omega
  have hMk : finrank K (LinearMap.ker (Matrix.mulVecLin (A⁻¹ - 1))) ≤ k :=
    finrank_ker_M_le A A⁻¹ hA
  have hGd : finrank K ↥(W.comap (Matrix.mulVecLin (A⁻¹ - 1))) ≤ 3 + n - 2 := by
    have h1 := finrank_comap_le_inf (Matrix.mulVecLin (A⁻¹ - 1)) W
    have h2 : finrank K ↥(W ⊓ LinearMap.range (Matrix.mulVecLin (A⁻¹ - 1))) ≤
        finrank K ↥(W ⊓ LinearMap.range (Tl A)) :=
      Submodule.finrank_mono (inf_le_inf_left _ (range_Ml_le A A⁻¹ hAi hA))
    omega
  -- the numeric facts
  have hp1 : 2 ^ (3 + n - 2) * 2 = 2 ^ (3 + n - 1) := by rw [← pow_succ]; congr 1; omega
  have hp2 : 2 ^ (3 + n - 1) * 2 = 2 ^ (3 + n) := by rw [← pow_succ]; congr 1; omega
  have hp3 : 2 ^ 6 ≤ 2 ^ (3 + n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hRt : ∀ P : Set (Fin (3 + n) → K), True := fun _ => trivial
  -- choice of U
  obtain ⟨u₁, u₂, g₁, g₂, g₃, hR⟩ : ∃ u₁ u₂ : Fin (3 + n) → K,
      GoodU A A⁻¹ c0 W u₁ ∧ GoodU A A⁻¹ c0 W u₂ ∧ GoodU A A⁻¹ c0 W (u₁ + u₂) ∧
      (ρ ≤ 3 → u₁ ∉ LinearMap.range (Tl A) ∧ u₂ ∉ LinearMap.range (Tl A) ∧
        u₁ + u₂ ∉ LinearMap.range (Tl A)) := by
    by_cases hρ3 : ρ ≤ 3
    · have hpc : ((LinearMap.range (Tl A) : Submodule K _) : Set (Fin (3 + n) → K)).ncard ≤ 2 ^ ρ :=
        (affLE_submodule (LinearMap.range (Tl A)) (le_refl _)).ncard_le hK
      have h8 : 2 ^ ρ ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hρ3
      obtain ⟨u₁, u₂, g₁, g₂, g₃, p₁, p₂, p₃⟩ := exists_U' hK A A⁻¹ W c0 4 (3 + n - 2) 1 (2 ^ ρ)
        hYd hGd hZd _ hpc (by omega)
      exact ⟨u₁, u₂, g₁, g₂, g₃, fun _ => ⟨p₁, p₂, p₃⟩⟩
    · obtain ⟨u₁, u₂, g₁, g₂, g₃, -, -, -⟩ := exists_U' hK A A⁻¹ W c0 4 (3 + n - 2) 1 0
        hYd hGd hZd ∅ (by simp) (by omega)
      exact ⟨u₁, u₂, g₁, g₂, g₃, fun h => absurd h hρ3⟩
  have hfrx : IsFrame2 A A⁻¹ c0 r0 ![x₁, x₃, x₂] ![u₁, u₂] := by
    apply isFrame2_of_data hK A A⁻¹ c0 r0 _ u₁ u₂ hind
    · rw [hspan]; exact hdisj
    · rw [hspan]; exact hc0
    · rw [hspan]; exact g₁
    · rw [hspan]; exact g₂
    · rw [hspan]; exact g₃
    · refine ⟨0, fun h => hTx₁Wp ?_⟩
      have h' : Tl A x₁ = 0 := h
      rw [h']; exact Wp.zero_mem
    · -- range ⊄ E
      rw [hspan]
      by_contra hcon
      push Not at hcon
      set E := W.map (Tl A) ⊔ Submodule.span K (Set.range ![u₁, u₂]) with hE
      have hrange : LinearMap.range (Tl A) ≤ E := by
        rintro _ ⟨v, rfl⟩; exact hcon v
      have hUd : finrank K ↥(Submodule.span K (Set.range ![u₁, u₂])) ≤ 2 := by
        have := finrank_range_le_card (R := K) (ι := Fin 2) ![u₁, u₂]
        rw [Fintype.card_fin] at this
        exact this
      by_cases hρ3 : ρ ≤ 3
      · obtain ⟨r1, r2, r3⟩ := hR hρ3
        -- every element of range lies in W.map (Tl A)
        have hsub : LinearMap.range (Tl A) ≤ W.map (Tl A) := by
          intro r hr
          obtain ⟨τ, hτ, u, hu, hsum⟩ := Submodule.mem_sup.mp (hrange hr)
          obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hu
          have hτR : τ ∈ LinearMap.range (Tl A) := by
            obtain ⟨w, -, rfl⟩ := hτ
            exact ⟨w, rfl⟩
          have hu0 : ∑ i, c i • ![u₁, u₂] i = 0 := by
            by_contra hne
            have hcne : c ≠ 0 := by rintro rfl; simp at hne
            have hmem : ∑ i, c i • ![u₁, u₂] i ∈ LinearMap.range (Tl A) := by
              have : ∑ i, c i • ![u₁, u₂] i = r - τ := by rw [← hsum]; abel
              rw [this]; exact Submodule.sub_mem _ hr hτR
            rw [Fin.sum_univ_two] at hmem
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hmem
            rcases card_two_cases hK (c 0) with h0 | h0 <;> rcases card_two_cases hK (c 1) with h1 | h1
            · exact hcne (funext fun i => by fin_cases i <;> simp [h0, h1])
            · rw [h0, h1] at hmem; simp at hmem; exact r2 hmem
            · rw [h0, h1] at hmem; simp at hmem; exact r1 hmem
            · rw [h0, h1] at hmem; simp at hmem; exact r3 hmem
          rw [hu0, add_zero] at hsum
          rw [← hsum]; exact hτ
        have := Submodule.finrank_mono hsub
        rw [hmapW] at this
        have := hsp1 (Tl A x₁)
        omega
      · have h1 := s2_finrank_sup_le' (W.map (Tl A)) (Submodule.span K (Set.range ![u₁, u₂]))
        have e : finrank K E = finrank K ↥(W.map (Tl A) ⊔ Submodule.span K (Set.range ![u₁, u₂])) := rfl
        have := Submodule.finrank_mono hrange
        omega
    · exact ⟨0, by simpa using hx₁r⟩
  exact ⟨_, _, hfrx⟩

theorem frame2_regA7 [Finite K] (hK : Nat.card K = 2) (n : ℕ) (hn : 4 ≤ n)
    (A : Matrix (Fin (3 + n)) (Fin (3 + n)) K) (hdet : A.det = 1) (hA : 2 ≤ (A - 1).rank)
    (hker : 2 ≤ finrank K (LinearMap.ker (Tl A)))
    (c0 r0 : Fin (3 + n) → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) :
    ∃ (x : Fin 3 → (Fin (3 + n) → K)) (u : Fin 2 → (Fin (3 + n) → K)),
      IsFrame2 A A⁻¹ c0 r0 x u := by
  classical
  have hrn := LinearMap.finrank_range_add_finrank_ker (Tl A)
  have hfr : finrank K (Fin (3 + n) → K) = 3 + n := by simp
  have hρ2 : 2 ≤ finrank K (LinearMap.range (Tl A)) := hA
  obtain ⟨x₂, hx₂K, x₃, hx₃K, hx₂0, hx₃, hWa, -⟩ := exists_Wprime hK (LinearMap.ker (Tl A))
    (LinearMap.range (Tl A)) _ _ rfl rfl hker hρ2 (by omega)
  set Wp : Submodule K (Fin (3 + n) → K) := Submodule.span K {x₂} ⊔ Submodule.span K {x₃} with hWp
  have hx₂K' : Tl A x₂ = 0 := hx₂K
  have hx₃K' : Tl A x₃ = 0 := hx₃K
  have hWpd : finrank K Wp ≤ 2 := s2_finrank_span_pair_le x₂ x₃
  have hS2 : finrank K ↥(Wp.comap (Tl A)) ≤ finrank K ↥(Wp ⊓ LinearMap.range (Tl A)) +
      finrank K (LinearMap.ker (Tl A)) := finrank_comap_le_inf (Tl A) Wp
  set a := finrank K ↥(Wp ⊓ LinearMap.range (Tl A)) with ha
  set ρ := finrank K (LinearMap.range (Tl A)) with hρ
  set k := finrank K (LinearMap.ker (Tl A)) with hk
  have haρ : a + 2 ≤ ρ := hWa
  have hS2' : finrank K ↥(Wp.comap (Tl A)) ≤ k + a := by omega
  by_cases hρ4 : ρ ≤ 4
  · -- Q = range ⊔ Wp
    have hQd : finrank K ↥(LinearMap.range (Tl A) ⊔ Wp) ≤ ρ + 2 := by
      have := s2_finrank_sup_le' (LinearMap.range (Tl A)) Wp
      omega
    have hnum := num_x1_small k a ρ hρ2 hρ4 haρ (by omega)
    have e : 3 + n - 1 = k + ρ - 1 := by omega
    obtain ⟨x₁, hx₁r, hx₁c, hx₁T, hx₁Q⟩ := exists_x1 hK (by omega) A r0 c0 hr Wp
      (LinearMap.range (Tl A) ⊔ Wp) k a (ρ + 2) hS2' hQd le_rfl (by rw [e]; exact hnum)
    refine regA_finish hK n hn A hdet c0 r0 hc x₁ x₂ x₃ hρ2 hx₂K' hx₃K' hx₂0 hx₃ hx₁c hx₁T hx₁r
      ?_ hker
    show finrank K ↥((Submodule.span K {x₁} ⊔ Wp) ⊓ LinearMap.range (Tl A)) + 2 ≤ ρ
    have hle : (Submodule.span K {x₁} ⊔ Wp) ⊓ LinearMap.range (Tl A) ≤ Wp ⊓ LinearMap.range (Tl A) := by
      rintro w ⟨hwW, hwR⟩
      obtain ⟨y, hy, wp, hwp, rfl⟩ := Submodule.mem_sup.mp hwW
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rcases card_two_cases hK b with rfl | rfl
      · simp only [zero_smul, zero_add] at hwR ⊢
        exact ⟨hwp, hwR⟩
      · exfalso; apply hx₁Q
        simp only [one_smul] at hwR
        have : x₁ = (x₁ + wp) - wp := by abel
        rw [this]
        exact Submodule.sub_mem _ (Submodule.mem_sup_left hwR) (Submodule.mem_sup_right hwp)
    have := Submodule.finrank_mono hle
    omega
  · have ha2 : a ≤ 2 := by
      have := Submodule.finrank_mono (inf_le_left : Wp ⊓ LinearMap.range (Tl A) ≤ Wp)
      omega
    have hnum := num_x1_big k a ρ (by omega) ha2 hker
    have e : 3 + n - 1 = k + ρ - 1 := by omega
    obtain ⟨x₁, hx₁r, hx₁c, hx₁T, -⟩ := exists_x1 hK (by omega) A r0 c0 hr Wp ⊥ k a 0 hS2' (by simp)
      le_rfl (by rw [e]; exact hnum)
    refine regA_finish hK n hn A hdet c0 r0 hc x₁ x₂ x₃ hρ2 hx₂K' hx₃K' hx₂0 hx₃ hx₁c hx₁T hx₁r
      ?_ hker
    show finrank K ↥((Submodule.span K {x₁} ⊔ Wp) ⊓ LinearMap.range (Tl A)) + 2 ≤ ρ
    have h1 := s2_finrank_sup_le' (Submodule.span K {x₁}) Wp
    have h2 : finrank K (Submodule.span K {x₁}) ≤ 1 := by
      have := finrank_span_le_card (R := K) ({x₁} : Set (Fin (3 + n) → K)); simpa using this
    have := Submodule.finrank_mono (inf_le_left : (Submodule.span K {x₁} ⊔ Wp) ⊓ LinearMap.range (Tl A)
      ≤ Submodule.span K {x₁} ⊔ Wp)
    omega

end CFSG.LeanEval.Ore.GLCore
