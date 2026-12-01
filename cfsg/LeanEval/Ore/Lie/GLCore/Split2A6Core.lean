module

public import LeanEval.Ore.Lie.GLCore.Split2RegA6a
public import LeanEval.Ore.Lie.GLCore.Split2A6U

/-!
# split_two, regime A, `N = 6`: the core (given `W` with `dim (W ∩ range T) + 2 ≤ rank`)
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Module

variable {K : Type*} [Field K]

theorem regA6_core [Finite K] (hK : Nat.card K = 2)
    (A : Matrix (Fin (3 + 3)) (Fin (3 + 3)) K) (hdet : A.det = 1)
    (c0 r0 : Fin (3 + 3) → K) (hc : c0 ≠ 0) (x₁ x₂ x₃ : Fin (3 + 3) → K)
    (hρ2 : 2 ≤ finrank K (LinearMap.range (Tl A)))
    (hx₂K : Tl A x₂ = 0) (hx₃K : Tl A x₃ = 0) (hx₂0 : x₂ ≠ 0)
    (hx₃ : x₃ ∉ Submodule.span K {x₂})
    (hx₁ : x₁ ∉ (Submodule.span K {x₂} ⊔ Submodule.span K {x₃}).comap (Tl A))
    (hx₁c : Tl A x₁ ≠ c0) (hx₁r : r0 ⬝ᵥ x₁ ≠ 0 ∨ r0 ⬝ᵥ x₂ ≠ 0 ∨ r0 ⬝ᵥ x₃ ≠ 0)
    (hWR : finrank K ↥((Submodule.span K {x₁} ⊔ (Submodule.span K {x₂} ⊔ Submodule.span K {x₃})) ⊓
      LinearMap.range (Tl A)) + 2 ≤ finrank K (LinearMap.range (Tl A))) :
    ∃ (x : Fin 3 → (Fin (3 + 3) → K)) (u : Fin 2 → (Fin (3 + 3) → K)),
      IsFrame2 A A⁻¹ c0 r0 x u := by
  classical
  have hu : IsUnit A.det := by rw [hdet]; exact isUnit_one
  have hA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hu
  have hAi : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hu
  set Wp : Submodule K (Fin (3 + 3) → K) := Submodule.span K {x₂} ⊔ Submodule.span K {x₃} with hWp
  set W : Submodule K (Fin (3 + 3) → K) := Submodule.span K {x₁} ⊔ Wp with hW
  have hrn := LinearMap.finrank_range_add_finrank_ker (Tl A)
  have hfr : finrank K (Fin (3 + 3) → K) = 3 + 3 := by simp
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
  refine regA_finish_U hK 3 A hdet c0 r0 hc x₁ x₂ x₃ hρ2 hx₂K hx₃K hx₂0 hx₃ hx₁ hx₁c hx₁r ?_
  -- dimension bookkeeping
  have hsp1 : ∀ x : Fin (3 + 3) → K, finrank K ↥(Submodule.span K {x}) ≤ 1 := fun x => by
    have := finrank_span_le_card (R := K) ({x} : Set (Fin (3 + 3) → K)); simpa using this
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
  have hGd : finrank K ↥(W.comap (Matrix.mulVecLin (A⁻¹ - 1))) ≤ k + finrank K ↥(W ⊓ LinearMap.range (Tl A)) := by
    have h1 := finrank_comap_le_inf (Matrix.mulVecLin (A⁻¹ - 1)) W
    have h2 : finrank K ↥(W ⊓ LinearMap.range (Matrix.mulVecLin (A⁻¹ - 1))) ≤
        finrank K ↥(W ⊓ LinearMap.range (Tl A)) :=
      Submodule.finrank_mono (inf_le_inf_left _ (range_Ml_le A A⁻¹ hAi hA))
    omega
  -- Wp ⊆ Y ⊓ G, dim Wp ≥ 2
  have hWpG : Wp ≤ W.comap (Matrix.mulVecLin (A⁻¹ - 1)) := by
    intro w hw
    show (A⁻¹ - 1) *ᵥ w ∈ W
    have hAw : A *ᵥ w = w := by
      have := hWpK w hw
      rw [Tl_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at this
      exact this
    have hiw : A⁻¹ *ᵥ w = w := by
      conv_lhs => rw [← hAw]
      rw [Matrix.mulVec_mulVec, hAi, Matrix.one_mulVec]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hiw, sub_self]
    exact W.zero_mem
  have hWpY : Wp ≤ W ⊔ W.map (Tl A) := le_sup_of_le_left le_sup_right
  have hWp2 : 2 ≤ finrank K Wp := by
    have hlt : Submodule.span K {x₂} < Wp := by
      refine lt_of_le_of_ne le_sup_left ?_
      intro heq
      apply hx₃
      rw [heq]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x₃)
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    have h2 : 1 ≤ finrank K ↥(Submodule.span K {x₂}) := by
      rw [Nat.one_le_iff_ne_zero]
      intro h0
      have := (Submodule.finrank_eq_zero (R := K) (S := Submodule.span K {x₂})).mp h0
      rw [Submodule.span_singleton_eq_bot] at this
      exact hx₂0 this
    omega
  have hYG : 2 ≤ finrank K ↥((W ⊔ W.map (Tl A)) ⊓ W.comap (Matrix.mulVecLin (A⁻¹ - 1))) :=
    hWp2.trans (Submodule.finrank_mono (le_inf hWpY hWpG))
  have hk6 : ρ + k = 3 + 3 := by omega
  have hGd4 : finrank K ↥(W.comap (Matrix.mulVecLin (A⁻¹ - 1))) ≤ 4 := by omega
  by_cases hρ3 : ρ ≤ 3
  · -- ρ ∈ {2,3}: the range must be avoided
    set sW := finrank K ↥(W ⊓ LinearMap.range (Tl A)) with hsW
    have hxW : x₁ ∈ W := Submodule.mem_sup_left (Submodule.mem_span_singleton_self x₁)
    have htW : Tl A x₁ ∉ W := by
      intro h
      have hm : Tl A x₁ ∈ W.map (Tl A) := Submodule.mem_map_of_mem hxW
      have := Submodule.disjoint_def.mp hdisj _ h hm
      exact hTx₁Wp (by rw [this]; exact Wp.zero_mem)
    have ht0 : Tl A x₁ ≠ 0 := fun h => hTx₁Wp (by rw [h]; exact Wp.zero_mem)
    have hRY : sW + 1 ≤ finrank K ↥(LinearMap.range (Tl A) ⊓ (W ⊔ W.map (Tl A))) := by
      have hle : (W ⊓ LinearMap.range (Tl A)) ⊔ Submodule.span K {Tl A x₁} ≤
          LinearMap.range (Tl A) ⊓ (W ⊔ W.map (Tl A)) := by
        refine sup_le ?_ ?_
        · intro z hz; exact ⟨hz.2, Submodule.mem_sup_left hz.1⟩
        · intro z hz
          obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hz
          refine ⟨Submodule.smul_mem _ _ ⟨x₁, rfl⟩, Submodule.mem_sup_right ?_⟩
          exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem hxW)
      have hinf : (W ⊓ LinearMap.range (Tl A)) ⊓ Submodule.span K {Tl A x₁} = ⊥ := by
        rw [eq_bot_iff]
        intro z ⟨hz1, hz2⟩
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hz2
        rcases card_two_cases hK b with rfl | rfl
        · simp
        · exfalso; exact htW (by simpa using hz1.1)
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ LinearMap.range (Tl A))
        (Submodule.span K {Tl A x₁})
      rw [hinf] at h1
      have h2 : finrank K ↥(Submodule.span K {Tl A x₁}) = 1 := finrank_span_singleton ht0
      simp only [finrank_bot, add_zero] at h1
      have := Submodule.finrank_mono hle
      omega
    have hR2 : ((LinearMap.range (Tl A) : Submodule K _) : Set (Fin (3 + 3) → K)).ncard = 2 ^ ρ :=
      ncard_submodule hK _
    have hRYc : 2 ^ (sW + 1) ≤ (((LinearMap.range (Tl A) ⊓ (W ⊔ W.map (Tl A)) : Submodule K _)) :
        Set (Fin (3 + 3) → K)).ncard := by
      rw [ncard_submodule hK]; exact Nat.pow_le_pow_right (by norm_num) hRY
    have hsplit := Set.ncard_inter_add_ncard_diff_eq_ncard
      ((LinearMap.range (Tl A) : Submodule K _) : Set (Fin (3 + 3) → K))
      ((W ⊔ W.map (Tl A) : Submodule K _) : Set (Fin (3 + 3) → K)) (Set.toFinite _)
    have hPc : (((LinearMap.range (Tl A) : Submodule K _) : Set (Fin (3 + 3) → K)) \
        ((W ⊔ W.map (Tl A) : Submodule K _) : Set (Fin (3 + 3) → K))).ncard ≤ 2 ^ ρ - 2 ^ (sW + 1) := by
      have : ((LinearMap.range (Tl A) : Submodule K _) : Set (Fin (3 + 3) → K)) ∩
          ((W ⊔ W.map (Tl A) : Submodule K _) : Set (Fin (3 + 3) → K)) =
          ((LinearMap.range (Tl A) ⊓ (W ⊔ W.map (Tl A)) : Submodule K _) : Set (Fin (3 + 3) → K)) := rfl
      rw [this] at hsplit
      generalize 2 ^ ρ = a at hR2 ⊢
      generalize 2 ^ (sW + 1) = b at hRYc ⊢
      omega
    have h8 : 2 ^ ρ ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hρ3
    have h5 : finrank K ↥(W.comap (Matrix.mulVecLin (A⁻¹ - 1))) = 4 → 2 ^ ρ - 2 ^ (sW + 1) ≤ 5 := by
      intro h4
      have e1 : sW + 2 ≤ ρ := hWR
      have e2 : finrank K ↥(W.comap (Matrix.mulVecLin (A⁻¹ - 1))) ≤ k + sW := hGd
      have hcases : (ρ = 2 ∧ sW = 0) ∨ (ρ = 3 ∧ sW = 1) := by omega
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    obtain ⟨u₁, u₂, g₁, g₂, g₃, p₁, p₂, p₃⟩ := exists_U6 hK A A⁻¹ c0 W
      ((LinearMap.range (Tl A) : Submodule K _) : Set (Fin (3 + 3) → K)) hZd hGd4 hYd hYG
      (2 ^ ρ - 2 ^ (sW + 1)) hPc ((Nat.sub_le _ _).trans (by norm_num at h8; omega)) h5
    exact ⟨u₁, u₂, g₁, g₂, g₃, fun _ => ⟨p₁, p₂, p₃⟩⟩
  · obtain ⟨u₁, u₂, g₁, g₂, g₃, -, -, -⟩ := exists_U6 hK A A⁻¹ c0 W ∅ hZd hGd4 hYd hYG 0
      (by simp) (by omega) (fun _ => by omega)
    exact ⟨u₁, u₂, g₁, g₂, g₃, fun h => absurd h hρ3⟩

end CFSG.LeanEval.Ore.GLCore
