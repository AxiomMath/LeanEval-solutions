module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.U.AutSU
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.U.Std
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.SU.Transport

/-!
# Standard form of the automorphisms of `UH σ (Fin k)` (node `lfU-stdform`)

Transport of `su_aut_antidiag` along `uhEquivSU`: every automorphism is `g ↦ M φ(g) M⁻¹`, `M ∈ GU`,
and `M = g · ℓ(diag(u,1,…,1))` by Hilbert 90.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.U

open Matrix NikolovSegal.Quasisimple.Width.SU CFSG.ClassicalGroups.Unitary
  CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher CFSG.LieType.Universal.Unitary
  CFSG.LieType.BorelTits

variable {K : Type} [Field K] [Finite K] {p f : ℕ} [Fact p.Prime] [CharP K p]

theorem reindexGL_glAut (σ : K ≃+* K) (k : ℕ) (φ : K ≃+* K) (x : GL (Fin (k + k)) K) :
    reindexGL σ k (glAut φ x) = glMap φ (reindexGL σ k x) := by
  apply Units.ext
  rw [reindexGL_coe, glMap_val, reindexGL_coe, coe_glAut]
  ext i j
  simp [Matrix.reindex_apply]

theorem isGU_reindexGL (σ : K ≃+* K) (k : ℕ) (A : GL (Fin (k + k)) K)
    (hA : conjTr σ (A : Matrix (Fin (k + k)) (Fin (k + k)) K) * antidiag (k + k) *
      (A : Matrix (Fin (k + k)) (Fin (k + k)) K) = antidiag (k + k)) :
    IsGU σ (reindexGL σ k A) := by
  unfold IsGU
  rw [reindexGL_coe, ← reindex_cj, ← reindex_antidiag, ← reindex_mul', ← reindex_mul', hA]

theorem reindexGL_conj (σ : K ≃+* K) (k : ℕ) (a b c : GL (Fin (k + k)) K) :
    reindexGL σ k (a * b * c⁻¹) = reindexGL σ k a * reindexGL σ k b * (reindexGL σ k c)⁻¹ := by
  simp [map_mul, map_inv]

/-- local copy of `uhEquivSU` with exposed definition -/
@[expose] noncomputable def uhSU (σ : K ≃+* K) (m : ℕ) : UH σ (Fin m) ≃* SU σ (m + m) where
  toFun u := ⟨(reindexGL σ m).symm u.1, (mem_SU_iff σ m _).2 (by simpa using u.2)⟩
  invFun g := ⟨reindexGL σ m g.1, (mem_SU_iff σ m _).1 g.2⟩
  left_inv u := by ext1; simp
  right_inv g := by ext1; simp
  map_mul' u v := by ext1; simp

theorem uhSU_symm_val (σ : K ≃+* K) (m : ℕ) (g : SU σ (m + m)) :
    (((uhSU σ m).symm g : UH σ (Fin m)) : GL (Fin m ⊕ Fin m) K) = reindexGL σ m (g : GL (Fin (m + m)) K) :=
  rfl

theorem uhSU_val (σ : K ≃+* K) (m : ℕ) (g : UH σ (Fin m)) :
    reindexGL σ m (((uhSU σ m g : SU σ (m + m))) : GL (Fin (m + m)) K) = (g : GL (Fin m ⊕ Fin m) K) := by
  show reindexGL σ m ((reindexGL σ m).symm _) = _
  simp

local notation "σσ" => unitaryInvolution K p f

theorem uh_aut_form (hK : Nat.card K = (p ^ f) ^ 2) {k : ℕ} (hk : 3 ≤ k + k)
    (hnq : (k + k, p ^ f) ≠ (3, 2)) (β : MulAut (UH σσ (Fin k))) :
    ∃ (M : GL (Fin k ⊕ Fin k) K) (hM : IsGU σσ M) (φ : K ≃+* K)
      (hφ : ∀ x, φ (σσ x) = σσ (φ x)),
      β = uhAut (isUnitaryInvolution_unitaryInvolution hK).invol M hM φ hφ := by
  let e := uhSU σσ k
  obtain ⟨A, φ, hAU, hA⟩ := su_aut_antidiag hK hk hnq (e.symm.trans (β.trans e))
  have hφ : ∀ x, φ (σσ x) = σσ (φ x) := by
    intro x
    rw [unitaryInvolution_apply, unitaryInvolution_apply, map_pow]
  refine ⟨reindexGL σσ k A, isGU_reindexGL σσ k A hAU, φ, hφ, ?_⟩
  ext1 g
  apply Subtype.ext
  rw [uhAut_val]
  have h1 := hA (e g)
  have h2 : ((e.symm.trans (β.trans e)) (e g) : SU σσ (k + k)) = e (β g) := by simp
  rw [h2] at h1
  have h3 := (uhSU_val σσ k (β g)).symm
  have h4 := (uhSU_val σσ k g).symm
  have h2' : ((uhSU σσ k (β g) : SU σσ (k + k)) : GL (Fin (k + k)) K) =
      A * glAut φ ((uhSU σσ k g : SU σσ (k + k)) : GL (Fin (k + k)) K) * A⁻¹ := by
    have := h1
    exact this
  rw [h3, h2', reindexGL_conj, reindexGL_glAut, uhSU_val]

end NikolovSegal.Quasisimple.LargeField.U
