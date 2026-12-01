module

public import LeanEval.Ore.Lie.POmegaMinus.Induction.Spin.Odd

/-!
# Matrix ↔ corpus bridge for `Iso`, `Ω`, and the block embedding
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix TauCeti QuadraticMap CFSG.ClassicalGroups.Orthogonal CFSG.ClassicalInvolution
open scoped commutatorElement

variable {m : ℕ} {K : Type} [Field K] {b c : K}

theorem qs_coe : ⇑(qs m K b c) = Q m K b c := funext qs_apply

theorem iso_eq_comap (m : ℕ) (K : Type) [Field K] (b c : K) :
    Iso m K b c = (orthogonalGroup (qs m K b c)).comap (toLinEquiv (Idx m) K).toMonoidHom :=
  closure_isometries_eq_comap qs_coe

theorem omega_eq_comap (m : ℕ) (K : Type) [Field K] (b c : K) :
    OmegaM m K b c = ⁅orthogonalGroup (qs m K b c), orthogonalGroup (qs m K b c)⁆.comap
      (toLinEquiv (Idx m) K).toMonoidHom :=
  statedOmega_eq_comap qs_coe

namespace BlockData

variable (D : BlockData m K b c)

theorem embO_toLin (M : Matrix.GeneralLinearGroup (Idx m) K) (hM : M ∈ Iso m K b c) :
    ((D.embO ⟨toLinEquiv (Idx m) K M, by
        rw [iso_eq_comap] at hM; exact hM⟩ : orthogonalGroup (qs (m + 1) K b c)) :
      (Idx (m + 1) → K) ≃ₗ[K] (Idx (m + 1) → K)) = toLinEquiv (Idx (m + 1)) K (Units.map D.B M) := by
  simp [embO]

theorem omega_of_embed_odd [Finite K] [Invertible (2 : K)] (hm : 2 ≤ m)
    (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (M : Matrix.GeneralLinearGroup (Idx m) K)
    (hM : M ∈ Iso m K b c) (h : Units.map D.B M ∈ OmegaM (m + 1) K b c) : M ∈ OmegaM m K b c := by
  have hM' : toLinEquiv (Idx m) K M ∈ orthogonalGroup (qs m K b c) := by
    rw [iso_eq_comap] at hM; exact hM
  rw [omega_eq_comap] at h ⊢
  have h1 : toLinEquiv (Idx (m + 1)) K (Units.map D.B M) ∈
      ⁅orthogonalGroup (qs (m + 1) K b c), orthogonalGroup (qs (m + 1) K b c)⁆ := h
  rw [← D.embO_toLin M hM] at h1
  exact D.comm_of_embO_odd hm hbc ⟨_, hM'⟩ h1

end BlockData

end CFSG.LeanEval.Ore.OmegaMinus
