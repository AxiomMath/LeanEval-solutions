module

public import LeanEval.Ore.Lie.POmegaMinus.Induction.Spin.Emb
public import CFSG.ClassicalInvolution.Orders.OrthogonalIndex
public import CFSG.ClassicalGroups.Orthogonal.StatedOmegaElementary
public import LeanEval.Ore.Lie.POmegaMinus.Induction.Spin.Index

/-!
# Odd characteristic: `detSpinorNorm` is compatible with the block embedding
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix TauCeti QuadraticMap CFSG.ClassicalGroups.Orthogonal CFSG.ClassicalInvolution
open scoped commutatorElement

variable {m : ℕ} {K : Type} [Field K] {b c : K}

namespace BlockData

variable (D : BlockData m K b c) [Finite K] [Invertible (2 : K)]
  (hs : (qs m K b c).Nondegenerate) (hb : (qs (m + 1) K b c).Nondegenerate)

theorem detSpinorNorm_embO (g : orthogonalGroup (qs m K b c)) :
    detSpinorNorm hb (D.embO g) = detSpinorNorm hs g := by
  have : NeZero (2 : K) := ⟨(isUnit_of_invertible (2 : K)).ne_zero⟩
  have h : (detSpinorNorm hb).comp D.embO = detSpinorNorm hs := by
    refine orthogonalGroup_hom_ext (qs m K b c) hs fun u hu => ?_
    have hq : qs (m + 1) K b c (D.ext u) = qs m K b c u := by
      rw [qs_apply, qs_apply]; exact D.Q_ext u
    letI : Invertible (qs (m + 1) K b c (D.ext u)) := hq ▸ hu
    rw [MonoidHom.comp_apply, D.embO_reflection, detSpinorNorm_reflectionOrthogonal,
      detSpinorNorm_reflectionOrthogonal]
    have : unitOfInvertible (qs (m + 1) K b c (D.ext u)) = unitOfInvertible (qs m K b c u) :=
      Units.ext hq
    rw [this]
  exact DFunLike.congr_fun h g

theorem phi_one_of_embO_comm (hs : (qs m K b c).Nondegenerate) (hb : (qs (m + 1) K b c).Nondegenerate)
    (g : orthogonalGroup (qs m K b c))
    (h : ((D.embO g : orthogonalGroup (qs (m + 1) K b c)) : (Idx (m + 1) → K) ≃ₗ[K] (Idx (m + 1) → K)) ∈
      ⁅orthogonalGroup (qs (m + 1) K b c), orthogonalGroup (qs (m + 1) K b c)⁆) :
    detSpinorNorm hs g = 1 := by
  have h1 : detSpinorNorm hb (D.embO g) = 1 := by
    have hle : ⁅orthogonalGroup (qs (m + 1) K b c), orthogonalGroup (qs (m + 1) K b c)⁆ ≤
        (detSpinorNorm hb).ker.map (orthogonalGroup (qs (m + 1) K b c)).subtype := by
      rw [Subgroup.commutator_le]
      intro a ha b' hb'
      refine ⟨⁅(⟨a, ha⟩ : orthogonalGroup (qs (m + 1) K b c)), ⟨b', hb'⟩⁆, ?_, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_commutatorElement,
        commutatorElement_eq_one_iff_mul_comm]
      exact mul_comm (detSpinorNorm hb ⟨a, ha⟩) (detSpinorNorm hb ⟨b', hb'⟩)
    obtain ⟨g', hg', hg'g⟩ := hle h
    have : g' = D.embO g := Subtype.ext hg'g
    rw [← this]; exact hg'
  rw [← D.detSpinorNorm_embO hs hb g]; exact h1

theorem comm_of_embO_odd (hm : 2 ≤ m) (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    (g : orthogonalGroup (qs m K b c))
    (h : ((D.embO g : orthogonalGroup (qs (m + 1) K b c)) : (Idx (m + 1) → K) ≃ₗ[K] (Idx (m + 1) → K)) ∈
      ⁅orthogonalGroup (qs (m + 1) K b c), orthogonalGroup (qs (m + 1) K b c)⁆) :
    (g : (Idx m → K) ≃ₗ[K] (Idx m → K)) ∈ ⁅orthogonalGroup (qs m K b c), orthogonalGroup (qs m K b c)⁆ := by
  have hs : (qs m K b c).Nondegenerate :=
    CFSG.LieType.Universal.Spin.nondegenerate_quadMinus_of_finite (m + 1) K hbc
  have hb : (qs (m + 1) K b c).Nondegenerate :=
    CFSG.LieType.Universal.Spin.nondegenerate_quadMinus_of_finite (m + 2) K hbc
  -- Φ_big (embO g) = 1 since embO g is a commutator
  have h1 : detSpinorNorm hb (D.embO g) = 1 := by
    have hle : ⁅orthogonalGroup (qs (m + 1) K b c), orthogonalGroup (qs (m + 1) K b c)⁆ ≤
        (detSpinorNorm hb).ker.map (orthogonalGroup (qs (m + 1) K b c)).subtype := by
      rw [Subgroup.commutator_le]
      intro a ha b' hb'
      refine ⟨⁅(⟨a, ha⟩ : orthogonalGroup (qs (m + 1) K b c)), ⟨b', hb'⟩⁆, ?_, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_commutatorElement,
        commutatorElement_eq_one_iff_mul_comm]
      exact mul_comm (detSpinorNorm hb ⟨a, ha⟩) (detSpinorNorm hb ⟨b', hb'⟩)
    obtain ⟨g', hg', hg'g⟩ := hle h
    have : g' = D.embO g := Subtype.ext hg'g
    rw [← this]; exact hg'
  have h2 : detSpinorNorm hs g = 1 := by rw [← D.detSpinorNorm_embO hs hb g]; exact h1
  have hP : (CFSG.ClassicalGroups.Orthogonal.minusPair (n := m + 1) K b c ⟨0, by omega⟩).Orth
        (CFSG.ClassicalGroups.Orthogonal.minusPair (n := m + 1) K b c ⟨1, by omega⟩) :=
    CFSG.ClassicalGroups.Orthogonal.minusPair_orth (n := m + 1) (fun h => by simpa using congrArg Fin.val h)
  have hEc := CFSG.ClassicalGroups.Orthogonal.elementaryGroup_quadMinus_le_commutator (m := m + 1)
    (b := b) (c := c) (by omega) hbc
  have h3 := CFSG.LeanEval.Ore.OmegaMinus.ker_detSpinorNorm_le_elementary
    (Q := qs m K b c) (CFSG.LieType.Universal.Spin.nondegenerate_polarBilin_quadMinus_of_finite (m + 1) K hbc)
    hP hEc g h2
  exact hEc h3

end BlockData

end CFSG.LeanEval.Ore.OmegaMinus
