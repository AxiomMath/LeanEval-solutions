module

public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelGoodSing
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# `ζ` is onto the row space

A row vector `ν` killing `ker S` is of the form `ζ σ S x = x* S`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K] [CharP K 2] {σ : K →+* K}

theorem exists_zeta_eq (hσσ : ∀ x, σ (σ x) = x) {S : Matrix (Fin 3) (Fin 3) K} (hS : HermM σ S)
    {ν : Fin 3 → K} (h : ∀ w, S.mulVec w = 0 → ν ⬝ᵥ w = 0) : ∃ x, zeta σ S x = ν := by
  classical
  let f : (Fin 3 → K) →ₗ[K] (Fin 3 → K) := Matrix.toLin' S
  let φ : Module.Dual K (Fin 3 → K) := ∑ j, ν j • LinearMap.proj j
  have hφ : φ ∈ (LinearMap.ker f).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    have hw' : S.mulVec w = 0 := hw
    have := h w hw'
    simpa [φ, dotProduct] using this
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hφ
  obtain ⟨ψ, hψ⟩ := hφ
  refine ⟨fun l => σ (ψ (Pi.single l 1)), funext fun j => ?_⟩
  have h1 := congrArg (fun g => g (Pi.single j (1 : K))) hψ
  simp only [LinearMap.dualMap_apply, LinearMap.comp_apply, φ, f] at h1
  have h2 : (Matrix.toLin' S) (Pi.single j (1 : K)) = fun l => S l j := by
    ext l; simp [Matrix.toLin'_apply, Matrix.mulVec_single_one]
  rw [h2] at h1
  have h3 : ψ (fun l => S l j) = ∑ l, S l j * ψ (Pi.single l 1) := by
    conv_lhs => rw [show (fun l => S l j) = ∑ l, S l j • (Pi.single l (1 : K) : Fin 3 → K) from by
      ext i; simp [Finset.sum_apply, Pi.single_apply]]
    simp [map_sum]
  have h4 : (∑ j', ν j' • (LinearMap.proj j' : (Fin 3 → K) →ₗ[K] K)) (Pi.single j (1 : K)) = ν j := by
    simp [LinearMap.sum_apply, Pi.single_apply]
  simp only [zeta, hσσ]
  calc ∑ l, ψ (Pi.single l 1) * S l j = ψ (fun l => S l j) := by
        rw [h3]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    _ = ν j := h1.trans h4

end CFSG.LeanEval.Ore.SUn
