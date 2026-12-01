module

public import LeanEval.Ore.Lie.POmegaMinus.Induction.Spin.One6

/-!
# hS for `m = 1`
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix TauCeti QuadraticMap CFSG.ClassicalGroups.Orthogonal
open CFSG.LeanEval.Ore.OmegaMinus.Base
open scoped commutatorElement

namespace BlockData

variable {K : Type} [Field K] [Finite K] {b c : K}

/-- the case `m = 1` (`Ω⁻₄ ⊂ Ω⁻₆`) of hS. -/
theorem omega_of_embed_one (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    (M : Matrix.GeneralLinearGroup (Idx 1) K) (hM : M ∈ Iso 1 K b c) (D : BlockData 1 K b c)
    (h : Units.map D.B M ∈ OmegaM 2 K b c) : M ∈ OmegaM 1 K b c := by
  haveI : Fact (Irreducible (fp b c)) := ⟨fp_irr b c hbc⟩
  obtain ⟨A, hA⟩ := decomp_stab b c hM
  set s := (rho b c A)⁻¹ * M with hsdef
  have hMs : M = rho b c A * s := by rw [hsdef]; group
  suffices hs : s ∈ OmegaM 1 K b c by
    rw [hMs]; exact Subgroup.mul_mem _ (rho_mem_omega b c A) hs
  have hsI : s ∈ Iso 1 K b c := hA.1
  have hls : toLinEquiv (Idx 1) K s ∈ orthogonalGroup (qs 1 K b c) := by
    rw [iso_eq_comap] at hsI; exact hsI
  have hbig : Units.map D.B s ∈ OmegaM (1 + 1) K b c := by
    have e : Units.map D.B s = (Units.map D.B (rho b c A))⁻¹ * Units.map D.B M := by
      rw [hsdef, map_mul, map_inv]
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (D.map_omega (rho_mem_omega b c A))) h
  have hcomm : ((D.embO ⟨toLinEquiv (Idx 1) K s, hls⟩ : orthogonalGroup (qs (1 + 1) K b c)) :
      (Idx (1 + 1) → K) ≃ₗ[K] (Idx (1 + 1) → K)) ∈
      ⁅orthogonalGroup (qs (1 + 1) K b c), orthogonalGroup (qs (1 + 1) K b c)⁆ := by
    rw [omega_eq_comap] at hbig
    have h1 : toLinEquiv (Idx (1 + 1)) K (Units.map D.B s) ∈
        ⁅orthogonalGroup (qs (1 + 1) K b c), orthogonalGroup (qs (1 + 1) K b c)⁆ := hbig
    rw [← D.embO_toLin s hsI] at h1
    exact h1
  have hsP : (polarBilin (qs 1 K b c)).Nondegenerate :=
    CFSG.LieType.Universal.Spin.nondegenerate_polarBilin_quadMinus_of_finite 2 K hbc
  have hbP : (polarBilin (qs (1 + 1) K b c)).Nondegenerate :=
    CFSG.LieType.Universal.Spin.nondegenerate_polarBilin_quadMinus_of_finite 3 K hbc
  by_cases h2 : (2 : K) = 0
  · haveI : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    exact even_core hsP hA hls (D.dickson_one_of_embO_comm hsP hbP ⟨_, hls⟩ hcomm)
  · haveI : Invertible (2 : K) := invertibleOfNonzero h2
    exact odd_core (QuadraticMap.nondegenerate_polar_iff.mp hsP) hA hls
      (D.phi_one_of_embO_comm (QuadraticMap.nondegenerate_polar_iff.mp hsP)
        (QuadraticMap.nondegenerate_polar_iff.mp hbP) ⟨_, hls⟩ hcomm)

end BlockData

end CFSG.LeanEval.Ore.OmegaMinus
