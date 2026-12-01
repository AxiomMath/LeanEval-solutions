module

public import LeanEval.Ore.Lie.GLCore.Split2PhaseU
public import LeanEval.Ore.Lie.GLCore.Split2Indep

/-!
# split_two: frames when `dim ker (A - 1) ≤ 1` and `N ≥ 8` (pure counting)
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Module

variable {K : Type*} [Field K]

/-- The hyperplane `{x | r0 ⬝ᵥ x = 0}` has at most `2^(N-1)` elements when `r0 ≠ 0`. -/
theorem ncard_dot_zero_le [Finite K] (hK : Nat.card K = 2) {N : ℕ} (r0 : Fin N → K) (hr : r0 ≠ 0) :
    ({x | r0 ⬝ᵥ x = 0} : Set (Fin N → K)).ncard ≤ 2 ^ (N - 1) := by
  let f : (Fin N → K) →ₗ[K] K :=
    { toFun := fun x => r0 ⬝ᵥ x
      map_add' := fun x y => dotProduct_add r0 x y
      map_smul' := fun c x => by simp [dotProduct_smul] }
  have hproper : LinearMap.ker f < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro h
    obtain ⟨j, hj⟩ : ∃ j, r0 j ≠ 0 := by
      by_contra hh; push Not at hh; exact hr (funext hh)
    have : Pi.single j (1 : K) ∈ LinearMap.ker f := by rw [h]; trivial
    simp [f, LinearMap.mem_ker, dotProduct_single] at this
    exact hj this
  have hlt := Submodule.finrank_lt hproper.ne
  rw [Module.finrank_pi_fintype, Module.finrank_self] at hlt
  simp at hlt
  have : AffLE (K := K) ({x | r0 ⬝ᵥ x = 0} : Set (Fin N → K)) (N - 1) :=
    (affLE_submodule (LinearMap.ker f) (by omega)).subset (fun x hx => hx)
  exact this.ncard_le hK

theorem finrank_span_singleton_le' {V : Type*} [AddCommGroup V] [Module K V] (x : V) :
    finrank K (Submodule.span K {x}) ≤ 1 := by
  have := finrank_span_le_card (R := K) ({x} : Set V)
  simpa using this

theorem pow_facts (n : ℕ) (hn : 5 ≤ n) :
    2 ^ (3 + n - 1) * 2 = 2 ^ (3 + n) ∧ 2 ^ 8 ≤ 2 ^ (3 + n) := by
  constructor
  · rw [← pow_succ]; congr 1; omega
  · exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem frame2_regB [Finite K] (hK : Nat.card K = 2) (n : ℕ) (hn : 5 ≤ n)
    (A : Matrix (Fin (3 + n)) (Fin (3 + n)) K) (hdet : A.det = 1)
    (hker : finrank K (LinearMap.ker (Tl A)) ≤ 1)
    (c0 r0 : Fin (3 + n) → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) :
    ∃ (x : Fin 3 → (Fin (3 + n) → K)) (u : Fin 2 → (Fin (3 + n) → K)),
      IsFrame2 A A⁻¹ c0 r0 x u := by
  classical
  have hu : IsUnit A.det := by rw [hdet]; exact isUnit_one
  have hA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hu
  have hAi : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hu
  obtain ⟨hp1, hp2⟩ := pow_facts n hn
  -- step 1
  obtain ⟨x₁, hx₁P, hx₁Y, hW₁, hc₁⟩ := extend_step hK A A⁻¹ hAi ⊥ (by simp) c0 (by simpa using hc)
    0 1 (by simp) hker
    ({x | r0 ⬝ᵥ x = 0} ∪ {x | Tl A x = 0}) (2 ^ (3 + n - 1) + 2) (by
      refine (Set.ncard_union_le _ _).trans ?_
      have h1 := ncard_dot_zero_le hK r0 hr
      have h2 : ({x | Tl A x = 0} : Set (Fin (3 + n) → K)).ncard ≤ 2 := by
        have : AffLE (K := K) ({x | Tl A x = 0} : Set (Fin (3 + n) → K)) 1 :=
          (affLE_submodule (LinearMap.ker (Tl A)) hker).subset (fun x hx => hx)
        have := this.ncard_le hK
        simpa using this
      omega) (by omega)
  have hx₁r : r0 ⬝ᵥ x₁ ≠ 0 := by
    intro h; exact hx₁P (Or.inl h)
  have hx₁T : Tl A x₁ ≠ 0 := by
    intro h; exact hx₁P (Or.inr h)
  set W₁ : Submodule K (Fin (3 + n) → K) := ⊥ ⊔ Submodule.span K {x₁} with hW₁def
  have hW₁d : finrank K W₁ ≤ 1 := by
    rw [hW₁def, bot_sup_eq]; exact finrank_span_singleton_le' x₁
  -- step 2
  obtain ⟨x₂, -, hx₂Y, hW₂, hc₂⟩ := extend_step hK A A⁻¹ hAi W₁ hW₁ c0 hc₁ 1 1 hW₁d hker ∅ 0
    (by simp) (by omega)
  set W₂ : Submodule K (Fin (3 + n) → K) := W₁ ⊔ Submodule.span K {x₂} with hW₂def
  have hW₂d : finrank K W₂ ≤ 2 := by
    have := s2_finrank_sup_le' W₁ (Submodule.span K {x₂})
    have := finrank_span_singleton_le' (K := K) x₂
    have e : finrank K W₂ = finrank K ↥(W₁ ⊔ Submodule.span K {x₂}) := rfl
    omega
  -- step 3
  obtain ⟨x₃, -, hx₃Y, hW₃, hc₃⟩ := extend_step hK A A⁻¹ hAi W₂ hW₂ c0 hc₂ 2 1 hW₂d hker ∅ 0
    (by simp) (by omega)
  set W₃ : Submodule K (Fin (3 + n) → K) := W₂ ⊔ Submodule.span K {x₃} with hW₃def
  have hW₃d : finrank K W₃ ≤ 3 := by
    have := s2_finrank_sup_le' W₂ (Submodule.span K {x₃})
    have := finrank_span_singleton_le' (K := K) x₃
    have e : finrank K W₃ = finrank K ↥(W₂ ⊔ Submodule.span K {x₃}) := rfl
    omega
  -- the three vectors
  have hx₁0 : x₁ ≠ 0 := by rintro rfl; simp at hx₁r
  have hspan : Submodule.span K (Set.range ![x₃, x₂, x₁]) = W₃ := span_range_three x₁ x₂ x₃
  have hle1 : Submodule.span K {x₁} ≤ W₁ := le_sup_right
  have hle2 : Submodule.span K {x₂} ≤ W₂ := le_sup_right
  have hle12 : Submodule.span K {x₁} ⊔ Submodule.span K {x₂} ≤ W₂ :=
    sup_le (hle1.trans le_sup_left) hle2
  have hind : LinearIndependent K ![x₃, x₂, x₁] := by
    apply linIndep_three x₁ x₂ x₃ hx₁0
    · intro h; exact hx₂Y (Submodule.mem_sup_left (hle1 h))
    · intro h; exact hx₃Y (Submodule.mem_sup_left (hle12 h))
  have hWT : Disjoint (Submodule.span K (Set.range ![x₃, x₂, x₁]))
      ((Submodule.span K (Set.range ![x₃, x₂, x₁])).map (Tl A)) := by rw [hspan]; exact hW₃
  have hc0' : c0 ∉ (Submodule.span K (Set.range ![x₃, x₂, x₁])).map (Tl A) := by
    rw [hspan]; exact hc₃
  have hlt : 2 * (2 ^ (2 * 3) + 2 ^ (3 + 1) + 2 ^ 3) < 2 ^ (3 + n) := by
    norm_num; omega
  obtain ⟨u₁, u₂, g₁, g₂, g₃⟩ := exists_U hK A A⁻¹ hA W₃ c0 3 1 hW₃d hker hlt
  rw [← hspan] at g₁ g₂ g₃
  refine ⟨![x₃, x₂, x₁], ![u₁, u₂], isFrame2_of_data hK A A⁻¹ c0 r0 _ u₁ u₂ hind hWT hc0' g₁ g₂ g₃
    ⟨2, by simpa [Tl_apply] using hx₁T⟩ ?_ ⟨2, by simpa using hx₁r⟩⟩
  -- R ⊄ E
  by_contra hcon
  push Not at hcon
  set E := (Submodule.span K (Set.range ![x₃, x₂, x₁])).map (Tl A) ⊔
    Submodule.span K (Set.range ![u₁, u₂]) with hE
  have hrange : LinearMap.range (Tl A) ≤ E := by
    rintro _ ⟨v, rfl⟩; exact hcon v
  have hEd : finrank K E ≤ 5 := by
    have h1 := s2_finrank_sup_le' ((Submodule.span K (Set.range ![x₃, x₂, x₁])).map (Tl A))
      (Submodule.span K (Set.range ![u₁, u₂]))
    have h2 : finrank K ↥((Submodule.span K (Set.range ![x₃, x₂, x₁])).map (Tl A)) ≤ 3 := by
      refine (Submodule.finrank_map_le _ _).trans ?_
      rw [hspan]; exact hW₃d
    have h3 : finrank K ↥(Submodule.span K (Set.range ![u₁, u₂])) ≤ 2 := by
      have := finrank_range_le_card (R := K) (ι := Fin 2) ![u₁, u₂]
      rw [Fintype.card_fin] at this
      exact this
    have e : finrank K E = finrank K ↥((Submodule.span K (Set.range ![x₃, x₂, x₁])).map (Tl A) ⊔
        Submodule.span K (Set.range ![u₁, u₂])) := rfl
    omega
  have hrn := LinearMap.finrank_range_add_finrank_ker (Tl A)
  have hfr : finrank K (Fin (3 + n) → K) = 3 + n := by simp
  have := Submodule.finrank_mono hrange
  omega

end CFSG.LeanEval.Ore.GLCore
