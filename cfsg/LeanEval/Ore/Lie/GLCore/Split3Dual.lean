module

public import LeanEval.Ore.Lie.GLCore.Split3Defs

/-!
# Existence of prescribed functionals (B1, B2)
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Module

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- A linear map vanishing on `ker f` factors through `f` (over a field). -/
theorem exists_comp_eq_of_ker_le {M N X : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] [AddCommGroup X] [Module K X] (f : M →ₗ[K] N) (c : M →ₗ[K] X)
    (h : LinearMap.ker f ≤ LinearMap.ker c) : ∃ g : N →ₗ[K] X, g ∘ₗ f = c := by
  let c' : (M ⧸ LinearMap.ker f) →ₗ[K] X := (LinearMap.ker f).liftQ c h
  let e := f.quotKerEquivRange
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (c'.comp e.symm.toLinearMap)
  refine ⟨g, ?_⟩
  ext m
  have h1 : g (f m) = (c'.comp e.symm.toLinearMap) ⟨f m, ⟨m, rfl⟩⟩ := by
    have := congrArg (fun φ => φ ⟨f m, ⟨m, rfl⟩⟩) hg
    simpa using this
  have h2 : e.symm ⟨f m, ⟨m, rfl⟩⟩ = Submodule.Quotient.mk m := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  simp only [LinearMap.comp_apply, h1, LinearEquiv.coe_coe, h2]
  rfl

theorem exists_dual_prescribed [FiniteDimensional K V] (T : V →ₗ[K] V) (x : Fin 2 → V)
    (hx : LinearIndependent K x)
    (hv2 : ∀ w ∈ (Wsp x : Submodule K V), T w ∈ (Wsp x : Submodule K V) → T w = 0) :
    ∃ ℓ0 : Fin 2 → Module.Dual K V, ∀ i j,
      ℓ0 i (x j) = (if i = j then 1 else 0) ∧ ℓ0 i (T (x j)) = 0 := by
  let f : ((Fin 2 → K) × (Fin 2 → K)) →ₗ[K] V :=
    (Fintype.linearCombination K x).comp (LinearMap.fst K _ _) +
    (Fintype.linearCombination K (fun j => T (x j))).comp (LinearMap.snd K _ _)
  have hf : ∀ a b, f (a, b) = ∑ j, a j • x j + ∑ j, b j • T (x j) := by
    intro a b
    simp [f, Fintype.linearCombination_apply]
  have key : ∀ i : Fin 2, ∃ g : V →ₗ[K] K,
      g ∘ₗ f = (LinearMap.proj i).comp (LinearMap.fst K (Fin 2 → K) (Fin 2 → K)) := by
    intro i
    apply exists_comp_eq_of_ker_le
    rintro ⟨a, b⟩ hab
    rw [LinearMap.mem_ker, hf] at hab
    have hwW : ∑ j, a j • x j ∈ (Wsp x : Submodule K V) :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hw'W : ∑ j, b j • x j ∈ (Wsp x : Submodule K V) :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hT : T (∑ j, b j • x j) = ∑ j, b j • T (x j) := by simp [map_sum]
    have hTw : T (∑ j, b j • x j) = -(∑ j, a j • x j) := by
      rw [hT]; exact eq_neg_of_add_eq_zero_right hab
    have hTW : T (∑ j, b j • x j) ∈ (Wsp x : Submodule K V) := by
      rw [hTw]; exact Submodule.neg_mem _ hwW
    have h0 := hv2 _ hw'W hTW
    rw [hTw, neg_eq_zero] at h0
    have ha : a = 0 := by
      have := Fintype.linearIndependent_iff.mp hx a h0
      funext j; exact this j
    simp [ha]
  choose g hg using key
  refine ⟨g, fun i j => ⟨?_, ?_⟩⟩
  · have := congrArg (fun φ => φ (Pi.single j (1:K), (0 : Fin 2 → K))) (hg i)
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.fst_apply] at this
    rw [hf] at this
    simp [Pi.single_apply, eq_comm] at this
    simpa [eq_comm] using this
  · have := congrArg (fun φ => φ ((0 : Fin 2 → K), Pi.single j (1:K))) (hg i)
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.fst_apply] at this
    rw [hf] at this
    simpa [Pi.single_apply] using this

end CFSG.LeanEval.Ore.GLCore
