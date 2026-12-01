module

public import LeanEval.Ore.Lie.GLCore.Split3Rank2

/-!
# `dim G_ε` and `dim (G_ε ⊓ Y) ≤ 2` (paper proof §1.4)
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Module

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

theorem symm_shf (A : V ≃ₗ[K] V) (ε : K) (u : V) :
    A.symm (shf (A : V →ₗ[K] V) ε u) = shf (A : V →ₗ[K] V) ε (A.symm u) := by
  simp [shf]

theorem map_inf_range (A : V ≃ₗ[K] V) (ε : K) (W : Submodule K V) :
    W.map (A : V →ₗ[K] V) ⊓ LinearMap.range (shf (A : V →ₗ[K] V) ε) =
      (W ⊓ LinearMap.range (shf (A : V →ₗ[K] V) ε)).map (A : V →ₗ[K] V) := by
  ext v; constructor
  · rintro ⟨⟨w, hw, rfl⟩, u, hu⟩
    refine ⟨w, ⟨hw, ?_⟩, rfl⟩
    refine ⟨A.symm u, ?_⟩
    rw [← symm_shf, hu]
    simp
  · rintro ⟨w, ⟨hw, u, hu⟩, rfl⟩
    refine ⟨⟨w, hw, rfl⟩, A u, ?_⟩
    rw [← hu]
    simp [shf, sub_eq_add_neg]

theorem finrank_Gsp [FiniteDimensional K V] (A : V ≃ₗ[K] V) (ε : K) (x : Fin 2 → V) :
    finrank K ↥(Gsp (A : V →ₗ[K] V) ε x) =
      finrank K ↥(LinearMap.ker (shf (A : V →ₗ[K] V) ε)) +
        finrank K ↥((Wsp x : Submodule K V) ⊓ LinearMap.range (shf (A : V →ₗ[K] V) ε)) := by
  unfold Gsp
  rw [finrank_comap_eq, inf_comm, map_inf_range]
  congr 1
  exact LinearEquiv.finrank_map_eq A _

theorem finrank_Wsp_le [FiniteDimensional K V] (x : Fin 2 → V) :
    finrank K ↥(Wsp x : Submodule K V) ≤ 2 := by
  calc finrank K ↥(Wsp x : Submodule K V) = finrank K ↥(Submodule.span K (Set.range x)) := rfl
    _ ≤ Fintype.card (Fin 2) := finrank_range_le_card x
    _ = 2 := by simp

theorem finrank_Gsp_inf_Ysp_le [FiniteDimensional K V] (A : V ≃ₗ[K] V) (ε : K) (hε : ε ≠ 0)
    (x : Fin 2 → V) :
    finrank K ↥(Gsp (A : V →ₗ[K] V) ε x ⊓ Ysp (A : V →ₗ[K] V) x) ≤ 2 := by
  set M := shf (A : V →ₗ[K] V) ε with hM
  set W : Submodule K V := Wsp x with hW
  set Y : Submodule K V := Ysp (A : V →ₗ[K] V) x with hY
  set U : Submodule K V := W.map (A : V →ₗ[K] V) with hU
  have h1 := finrank_inf_comap M Y U
  have h2 := finrank_map_add_inf_ker M Y
  have hsub : Y ≤ Y.map M ⊔ U := by
    have hw : ∀ w ∈ W, w ∈ Y.map M ⊔ U := by
      intro w hw
      have hwY : w ∈ Y := Submodule.mem_sup_left hw
      have h3 : (A : V →ₗ[K] V) w - M w ∈ Y.map M ⊔ U :=
        Submodule.sub_mem _ (Submodule.mem_sup_right ⟨w, hw, rfl⟩)
          (Submodule.mem_sup_left ⟨w, hwY, rfl⟩)
      have h4 : (A : V →ₗ[K] V) w - M w = ε • w := by
        simp [hM, shf]
      rw [h4] at h3
      have := Submodule.smul_mem _ ε⁻¹ h3
      rwa [smul_smul, inv_mul_cancel₀ hε, one_smul] at this
    refine sup_le ?_ ?_
    · exact fun w hw' => hw w hw'
    · rintro _ ⟨w, hw', rfl⟩
      have h5 : shf (A : V →ₗ[K] V) 1 w = (A : V →ₗ[K] V) w - w := by simp [shf]
      rw [h5]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right ⟨w, hw', rfl⟩) (hw w hw')
  have h6 := Submodule.finrank_mono hsub
  have h7 := Submodule.finrank_sup_add_finrank_inf_eq (Y.map M) U
  have h8 : finrank K ↥U ≤ 2 := le_trans (Submodule.finrank_map_le _ _) (finrank_Wsp_le x)
  have e : Gsp (A : V →ₗ[K] V) ε x ⊓ Y = Y ⊓ U.comap M := by
    rw [inf_comm]; rfl
  rw [e]
  omega

end CFSG.LeanEval.Ore.GLCore
