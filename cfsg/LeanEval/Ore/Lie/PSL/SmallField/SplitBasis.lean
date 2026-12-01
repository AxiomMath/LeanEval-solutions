module

public import LeanEval.Ore.Lie.PSL.SmallField.RegTrans

public section

namespace CFSG.LeanEval.Ore.F2

open Matrix Module

universe u

variable {K : Type u} [Field K]

/-- A basis of `K^(k+2)` whose zeroth vector is `u` and whose other vectors lie in `ker l`. -/
theorem exists_basis_cons (k : ℕ) (u l : Fin (k + 2) → K) (hl : l ⬝ᵥ u = 1) :
    ∃ B : Basis (Fin (k + 2)) K (Fin (k + 2) → K), B 0 = u ∧ ∀ i : Fin (k + 1), l ⬝ᵥ B i.succ = 0 := by
  set φ : (Fin (k + 2) → K) →ₗ[K] K := dotFun l with hφ
  have hu : φ u = 1 := by rw [hφ, dotFun_apply]; exact hl
  have hsurj : Function.Surjective φ := fun y => ⟨y • u, by rw [map_smul, hu, smul_eq_mul, mul_one]⟩
  have hrank : finrank K (LinearMap.ker φ) = k + 1 := by
    have := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_self, Module.finrank_fin_fun] at this
    omega
  let bW : Basis (Fin (k + 1)) K (LinearMap.ker φ) := Module.finBasisOfFinrankEq K _ hrank
  let B : Basis (Fin (k + 2)) K (Fin (k + 2) → K) :=
    Basis.mkFinCons u bW
      (fun c y hy h => by
        have := congrArg φ h
        rw [map_add, map_smul, hu, smul_eq_mul, mul_one, (LinearMap.mem_ker.1 hy), add_zero,
          map_zero] at this
        exact this)
      (fun z => ⟨- φ z, by
        rw [LinearMap.mem_ker, map_add, map_smul, hu, smul_eq_mul, mul_one]; simp⟩)
  refine ⟨B, by simp [B], fun i => ?_⟩
  have : B i.succ = (bW i : Fin (k + 2) → K) := by simp [B]
  rw [this]
  have h2 : dotFun l (bW i : Fin (k + 2) → K) = 0 := LinearMap.mem_ker.1 (bW i).2
  rw [dotFun_apply] at h2
  exact h2

end CFSG.LeanEval.Ore.F2
