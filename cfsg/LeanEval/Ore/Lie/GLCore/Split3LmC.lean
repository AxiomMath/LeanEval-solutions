module

public import LeanEval.Ore.Lie.GLCore.Split3LmB
public import LeanEval.Ore.Lie.GLCore.Split3EvBounds
public import LeanEval.Ore.Lie.GLCore.Split3Cond

/-!
# The `G_ε` events (paper proof §2)
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Module

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- `finrank G ≤ (finrank (Y ⊔ G) - finrank Y) + 2`. -/
theorem finrank_Gsp_le_D [FiniteDimensional K V] (A : V ≃ₗ[K] V) (ε : K) (hε : ε ≠ 0)
    (x : Fin 2 → V) :
    finrank K ↥(Gsp (A : V →ₗ[K] V) ε x) ≤
      finrank K ↥(Ysp (A : V →ₗ[K] V) x ⊔ Gsp (A : V →ₗ[K] V) ε x) -
        finrank K ↥(Ysp (A : V →ₗ[K] V) x) + 2 := by
  have h1 := finrank_Gsp_inf_Ysp_le A ε hε x
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (Ysp (A : V →ₗ[K] V) x)
    (Gsp (A : V →ₗ[K] V) ε x)
  have h3 : finrank K ↥(Ysp (A : V →ₗ[K] V) x) ≤
      finrank K ↥(Ysp (A : V →ₗ[K] V) x ⊔ Gsp (A : V →ₗ[K] V) ε x) :=
    Submodule.finrank_mono le_sup_left
  rw [inf_comm] at h2
  omega

/-- The bad event for `ε`. -/
@[expose] def Bset [FiniteDimensional K V] (A : V ≃ₗ[K] V) (x : Fin 2 → V)
    (ℓ0 : Fin 2 → Module.Dual K V) (ε : K) :
    Set ((Ysp (A : V →ₗ[K] V) x).dualAnnihilator × (Ysp (A : V →ₗ[K] V) x).dualAnnihilator) :=
  {f | ¬ CondG (mkL (Ysp (A : V →ₗ[K] V) x) ℓ0 f) (Gsp (A : V →ₗ[K] V) ε x)}

theorem Bset_bound [Finite K] (hq : Nat.card K = 3) [FiniteDimensional K V]
    (hN : 6 ≤ finrank K V) (A : V ≃ₗ[K] V) (c0 : V) (r0 : Module.Dual K V) (x : Fin 2 → V)
    (hx : WGood A c0 r0 x) (ℓ0 : Fin 2 → Module.Dual K V) (ε : K) (hε : ε = 1 ∨ ε = -1)
    (hρ : 2 ≤ finrank K ↥(LinearMap.range (shf (A : V →ₗ[K] V) ε))) :
    9 * Nat.card (Bset A x ℓ0 ε) ≤
      (if finrank K ↥(Gsp (A : V →ₗ[K] V) ε x) + 2 = finrank K V then 4 else 1) *
        Nat.card (Ysp (A : V →ₗ[K] V) x).dualAnnihilator ^ 2 := by
  have hε0 : ε ≠ 0 := by
    rcases hε with rfl | rfl
    · exact one_ne_zero
    · exact neg_ne_zero.mpr one_ne_zero
  obtain ⟨hg, -⟩ := g_facts A c0 r0 x hx ε hε hρ
  have hD := finrank_Gsp_le_D A ε hε0 x
  set G := Gsp (A : V →ₗ[K] V) ε x with hG
  set Y := Ysp (A : V →ₗ[K] V) x with hY
  by_cases h4 : finrank K ↥G + 4 ≤ finrank K V
  · have : Bset A x ℓ0 ε = ∅ := by
      ext f
      simp only [Bset, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
      exact Or.inl h4
    rw [this]
    simp
  by_cases h3 : finrank K ↥G + 3 = finrank K V
  · have hsub : Bset A x ℓ0 ε ⊆ evZero Y ℓ0 G := by
      intro f hf i u hu
      by_contra hne
      exact hf (Or.inr (Or.inl ⟨h3, u, hu, i, hne⟩))
    have hne2 : ¬ (finrank K ↥G + 2 = finrank K V) := by omega
    rw [if_neg hne2, one_mul]
    calc 9 * Nat.card (Bset A x ℓ0 ε) ≤ 9 * Nat.card (evZero Y ℓ0 G) :=
          Nat.mul_le_mul_left _ (card_mono hsub)
      _ ≤ _ := bound_zero hq Y ℓ0 G (by omega)
  · have h2 : finrank K ↥G + 2 = finrank K V := by omega
    have hsub : Bset A x ℓ0 ε ⊆ evDep Y ℓ0 G := by
      intro f hf v1 hv1 v2 hv2
      by_contra hne
      exact hf (Or.inr (Or.inr ⟨h2, v1, hv1, v2, hv2, hne⟩))
    rw [if_pos h2]
    calc 9 * Nat.card (Bset A x ℓ0 ε) ≤ 9 * Nat.card (evDep Y ℓ0 G) :=
          Nat.mul_le_mul_left _ (card_mono hsub)
      _ ≤ _ := bound_dep hq Y ℓ0 G (by omega)

end CFSG.LeanEval.Ore.GLCore
