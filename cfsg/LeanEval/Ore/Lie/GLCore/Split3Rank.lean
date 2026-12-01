module

public import LeanEval.Ore.Lie.GLCore.Split3Defs

/-!
# Dimension lemmas for the Lm-stage (paper proof §1)
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Module

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

theorem finrank_inf_comap {V' : Type*} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V]
    (f : V →ₗ[K] V') (Y : Submodule K V) (U : Submodule K V') :
    finrank K ↥(Y ⊓ U.comap f) =
      finrank K ↥(Y ⊓ LinearMap.ker f) + finrank K ↥(Y.map f ⊓ U) := by
  set Z := Y ⊓ U.comap f with hZ
  have h1 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict Z)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h1
  have e1 : Z.map f = Y.map f ⊓ U := by
    ext v; constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz.1, rfl⟩, hz.2⟩
    · rintro ⟨⟨y, hy, rfl⟩, hU⟩
      exact ⟨y, ⟨hy, hU⟩, rfl⟩
  have e3 : Z ⊓ LinearMap.ker f = Y ⊓ LinearMap.ker f := by
    ext v; constructor
    · rintro ⟨hz, hk⟩
      exact ⟨hz.1, hk⟩
    · rintro ⟨hy, hk⟩
      exact ⟨⟨hy, by
        have h0 : f v = 0 := hk
        show f v ∈ U
        rw [h0]; exact U.zero_mem⟩, hk⟩
  have e2 : finrank K ↥((LinearMap.ker f).comap Z.subtype) =
      finrank K ↥(Y ⊓ LinearMap.ker f) := by
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, e3]
  rw [e1, e2] at h1
  omega

theorem finrank_map_add_inf_ker [FiniteDimensional K V] {V' : Type*} [AddCommGroup V']
    [Module K V'] (f : V →ₗ[K] V') (Y : Submodule K V) :
    finrank K ↥(Y.map f) + finrank K ↥(Y ⊓ LinearMap.ker f) = finrank K ↥Y := by
  have h := finrank_inf_comap f Y ⊤
  have e1 : Y ⊓ (⊤ : Submodule K V').comap f = Y := by simp
  have e2 : Y.map f ⊓ (⊤ : Submodule K V') = Y.map f := inf_top_eq _
  rw [e1, e2] at h
  omega

theorem finrank_comap_eq [FiniteDimensional K V] {V' : Type*} [AddCommGroup V'] [Module K V']
    (f : V →ₗ[K] V') (U : Submodule K V') :
    finrank K ↥(U.comap f) = finrank K ↥(LinearMap.ker f) + finrank K ↥(LinearMap.range f ⊓ U) := by
  have h := finrank_inf_comap f ⊤ U
  have e1 : (⊤ : Submodule K V) ⊓ U.comap f = U.comap f := top_inf_eq _
  have e2 : (⊤ : Submodule K V) ⊓ LinearMap.ker f = LinearMap.ker f := top_inf_eq _
  have e3 : (⊤ : Submodule K V).map f = LinearMap.range f := Submodule.map_top f
  rw [e1, e2, e3] at h
  exact h

end CFSG.LeanEval.Ore.GLCore
