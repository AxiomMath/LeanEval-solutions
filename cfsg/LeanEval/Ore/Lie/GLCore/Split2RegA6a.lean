module

public import LeanEval.Ore.Lie.GLCore.Split2RegA7

/-!
# split_two, regime A, `N = 6`: the finishing lemma with `U` as hypothesis
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Module

variable {K : Type*} [Field K]

theorem regA_finish_U [Finite K] (hK : Nat.card K = 2) (n : ℕ)
    (A : Matrix (Fin (3 + n)) (Fin (3 + n)) K) (hdet : A.det = 1)
    (c0 r0 : Fin (3 + n) → K) (hc : c0 ≠ 0) (x₁ x₂ x₃ : Fin (3 + n) → K)
    (hρ2 : 2 ≤ finrank K (LinearMap.range (Tl A)))
    (hx₂K : Tl A x₂ = 0) (hx₃K : Tl A x₃ = 0) (hx₂0 : x₂ ≠ 0)
    (hx₃ : x₃ ∉ Submodule.span K {x₂})
    (hx₁ : x₁ ∉ (Submodule.span K {x₂} ⊔ Submodule.span K {x₃}).comap (Tl A))
    (hx₁c : Tl A x₁ ≠ c0) (hx₁r : r0 ⬝ᵥ x₁ ≠ 0 ∨ r0 ⬝ᵥ x₂ ≠ 0 ∨ r0 ⬝ᵥ x₃ ≠ 0)
    (hUex : ∃ u₁ u₂ : Fin (3 + n) → K,
      GoodU A A⁻¹ c0 (Submodule.span K {x₁} ⊔ (Submodule.span K {x₂} ⊔ Submodule.span K {x₃})) u₁ ∧
      GoodU A A⁻¹ c0 (Submodule.span K {x₁} ⊔ (Submodule.span K {x₂} ⊔ Submodule.span K {x₃})) u₂ ∧
      GoodU A A⁻¹ c0 (Submodule.span K {x₁} ⊔ (Submodule.span K {x₂} ⊔ Submodule.span K {x₃}))
        (u₁ + u₂) ∧
      (finrank K (LinearMap.range (Tl A)) ≤ 3 →
        u₁ ∉ LinearMap.range (Tl A) ∧ u₂ ∉ LinearMap.range (Tl A) ∧
          u₁ + u₂ ∉ LinearMap.range (Tl A))) :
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
  obtain ⟨u₁, u₂, g₁, g₂, g₃, hR⟩ := hUex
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
    · rcases hx₁r with h | h | h
      · exact ⟨0, by simpa using h⟩
      · exact ⟨2, by simpa using h⟩
      · exact ⟨1, by simpa using h⟩
  exact ⟨_, _, hfrx⟩


end CFSG.LeanEval.Ore.GLCore
