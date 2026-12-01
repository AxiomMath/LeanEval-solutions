module

public import LeanEval.Ore.Lie.POmegaMinus.Induction.Spin.Matrix
public import CFSG.RankThree.OrthogonalInvolutions.Dickson
public import LeanEval.Ore.Lie.POmegaMinus.Induction.Spin.EvenIndex

/-!
# Characteristic 2: the Dickson invariant is compatible with the block embedding
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix TauCeti QuadraticMap CFSG.ClassicalGroups.Orthogonal CFSG.RankThree.OrthogonalInvolutions
open scoped commutatorElement

variable {m : ℕ} {K : Type} [Field K] {b c : K}

namespace BlockData

variable (D : BlockData m K b c)

/-- `ext` as a linear map -/
@[expose] noncomputable def extL : (Idx m → K) →ₗ[K] (Idx (m + 1) → K) where
  toFun := D.ext
  map_add' := D.ext_add
  map_smul' := D.ext_smul

theorem extL_injective : Function.Injective D.extL := by
  intro u w h
  have := congrArg D.res h
  simpa [extL, D.res_ext] using this

theorem commSpace_embO (g : orthogonalGroup (qs m K b c)) :
    commSpace ((D.embO g : orthogonalGroup (qs (m + 1) K b c)) : (Idx (m + 1) → K) ≃ₗ[K] (Idx (m + 1) → K)) =
      (commSpace (g : (Idx m → K) ≃ₗ[K] (Idx m → K))).map D.extL := by
  ext y
  simp only [commSpace, LinearMap.mem_range, Submodule.mem_map]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨_, ⟨D.res w, rfl⟩, ?_⟩
    simp [extL, D.embO_apply]
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨D.extL x, ?_⟩
    simp [extL, D.embO_apply, D.res_ext]

theorem dickson_embO (hs : (polarBilin (qs m K b c)).Nondegenerate)
    (hb : (polarBilin (qs (m + 1) K b c)).Nondegenerate) (g : orthogonalGroup (qs m K b c)) :
    dicksonHom (qs (m + 1) K b c) hb (D.embO g) = dicksonHom (qs m K b c) hs g := by
  rw [dicksonHom_apply, dicksonHom_apply, D.commSpace_embO]
  congr 2
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective D.extL D.extL_injective _)).symm

theorem dickson_one_of_embO_comm [Finite K] (hs : (polarBilin (qs m K b c)).Nondegenerate)
    (hb : (polarBilin (qs (m + 1) K b c)).Nondegenerate) (g : orthogonalGroup (qs m K b c))
    (h : ((D.embO g : orthogonalGroup (qs (m + 1) K b c)) : (Idx (m + 1) → K) ≃ₗ[K] (Idx (m + 1) → K)) ∈
      ⁅orthogonalGroup (qs (m + 1) K b c), orthogonalGroup (qs (m + 1) K b c)⁆) :
    dicksonHom (qs m K b c) hs g = 1 := by
  have h1 : dicksonHom (qs (m + 1) K b c) hb (D.embO g) = 1 := by
    have hle : ⁅orthogonalGroup (qs (m + 1) K b c), orthogonalGroup (qs (m + 1) K b c)⁆ ≤
        (dicksonHom (qs (m + 1) K b c) hb).ker.map (orthogonalGroup (qs (m + 1) K b c)).subtype := by
      rw [Subgroup.commutator_le]
      intro a ha b' hb'
      refine ⟨⁅(⟨a, ha⟩ : orthogonalGroup (qs (m + 1) K b c)), ⟨b', hb'⟩⁆, ?_, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_commutatorElement,
        commutatorElement_eq_one_iff_mul_comm]
      exact mul_comm (dicksonHom (qs (m + 1) K b c) hb ⟨a, ha⟩) (dicksonHom (qs (m + 1) K b c) hb ⟨b', hb'⟩)
    obtain ⟨g', hg', hg'g⟩ := hle h
    have : g' = D.embO g := Subtype.ext hg'g
    rw [← this]; exact hg'
  rw [← D.dickson_embO hs hb g]; exact h1

theorem comm_of_embO_even [Finite K] [CharP K 2] (hm : 2 ≤ m) (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    (g : orthogonalGroup (qs m K b c))
    (h : ((D.embO g : orthogonalGroup (qs (m + 1) K b c)) : (Idx (m + 1) → K) ≃ₗ[K] (Idx (m + 1) → K)) ∈
      ⁅orthogonalGroup (qs (m + 1) K b c), orthogonalGroup (qs (m + 1) K b c)⁆) :
    (g : (Idx m → K) ≃ₗ[K] (Idx m → K)) ∈ ⁅orthogonalGroup (qs m K b c), orthogonalGroup (qs m K b c)⁆ := by
  have hs := CFSG.LieType.Universal.Spin.nondegenerate_polarBilin_quadMinus_of_finite (m + 1) K hbc
  have hb := CFSG.LieType.Universal.Spin.nondegenerate_polarBilin_quadMinus_of_finite (m + 2) K hbc
  have h1 : dicksonHom (qs (m + 1) K b c) hb (D.embO g) = 1 := by
    have hle : ⁅orthogonalGroup (qs (m + 1) K b c), orthogonalGroup (qs (m + 1) K b c)⁆ ≤
        (dicksonHom (qs (m + 1) K b c) hb).ker.map (orthogonalGroup (qs (m + 1) K b c)).subtype := by
      rw [Subgroup.commutator_le]
      intro a ha b' hb'
      refine ⟨⁅(⟨a, ha⟩ : orthogonalGroup (qs (m + 1) K b c)), ⟨b', hb'⟩⁆, ?_, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_commutatorElement,
        commutatorElement_eq_one_iff_mul_comm]
      exact mul_comm (dicksonHom (qs (m + 1) K b c) hb ⟨a, ha⟩) (dicksonHom (qs (m + 1) K b c) hb ⟨b', hb'⟩)
    obtain ⟨g', hg', hg'g⟩ := hle h
    have : g' = D.embO g := Subtype.ext hg'g
    rw [← this]; exact hg'
  have h2 : dicksonHom (qs m K b c) hs g = 1 := by rw [← D.dickson_embO hs hb g]; exact h1
  have hP : (CFSG.ClassicalGroups.Orthogonal.minusPair (n := m + 1) K b c ⟨0, by omega⟩).Orth
        (CFSG.ClassicalGroups.Orthogonal.minusPair (n := m + 1) K b c ⟨1, by omega⟩) :=
    CFSG.ClassicalGroups.Orthogonal.minusPair_orth (n := m + 1) (fun h => by simpa using congrArg Fin.val h)
  have hEc := CFSG.ClassicalGroups.Orthogonal.elementaryGroup_quadMinus_le_commutator (m := m + 1)
    (b := b) (c := c) (by omega) hbc
  have hdim : 6 ≤ Module.finrank K (Idx m → K) := by
    rw [Module.finrank_fintype_fun_eq_card]
    simp [Idx]; omega
  exact hEc (ker_dickson_le_elementary hs hP hdim g h2)

theorem omega_of_embed_even [Finite K] [CharP K 2] (hm : 2 ≤ m)
    (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (M : Matrix.GeneralLinearGroup (Idx m) K)
    (hM : M ∈ Iso m K b c) (h : Units.map D.B M ∈ OmegaM (m + 1) K b c) : M ∈ OmegaM m K b c := by
  have hM' : toLinEquiv (Idx m) K M ∈ orthogonalGroup (qs m K b c) := by
    rw [iso_eq_comap] at hM; exact hM
  rw [omega_eq_comap] at h ⊢
  have h1 : toLinEquiv (Idx (m + 1)) K (Units.map D.B M) ∈
      ⁅orthogonalGroup (qs (m + 1) K b c), orthogonalGroup (qs (m + 1) K b c)⁆ := h
  rw [← D.embO_toLin M hM] at h1
  exact D.comm_of_embO_even hm hbc ⟨_, hM'⟩ h1

end BlockData

end CFSG.LeanEval.Ore.OmegaMinus
