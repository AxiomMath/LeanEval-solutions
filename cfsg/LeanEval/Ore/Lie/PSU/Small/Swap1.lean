module

public import LeanEval.Ore.Lie.PSU.Small.LeviData
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# The hyperbolic transposition `E_0 ↔ F_{m-1}`
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix CFSG.LeanEval.Ore.SU3

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

theorem permMatrix_apply' {ι : Type} [DecidableEq ι] (τ : Equiv.Perm ι) (a b : ι) :
    (τ.permMatrix K) a b = if τ a = b then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

theorem perm_conj {ι : Type} [Fintype ι] [DecidableEq ι] (τ : Equiv.Perm ι) (hτ : τ * τ = 1)
    (X : Matrix ι ι K) (a b : ι) :
    (τ.permMatrix K * X * τ.permMatrix K) a b = X (τ a) (τ b) := by
  simp only [Matrix.mul_apply, permMatrix_apply', mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h2 : ∀ x, τ (τ x) = x := fun x => by
    have := congrArg (fun p : Equiv.Perm ι => p x) hτ
    simpa [Equiv.Perm.mul_apply] using this
  rw [Finset.sum_eq_single (τ b)]
  · simp [h2]
  · intro x _ hx
    rw [if_neg]
    intro h; apply hx; rw [← h, h2]
  · simp

/-- the transposition `E_0 ↔ F_{m-1}` of coordinates, on `Fin m ⊕ Fin m` -/
@[expose] def tauSw (e0 : Fin m) : Equiv.Perm (Fin m ⊕ Fin m) :=
  Equiv.swap (Sum.inl e0) (Sum.inr (Fin.rev e0))

@[expose] def Sb (K : Type) [Field K] (e0 : Fin m) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K :=
  (tauSw e0).permMatrix K

theorem tauSw_sq (e0 : Fin m) : tauSw e0 * tauSw e0 = 1 := Equiv.swap_mul_self _ _

theorem Sb_mul_self (e0 : Fin m) : Sb K e0 * Sb K e0 = 1 := by
  have : Sb K e0 * Sb K e0 = ((tauSw e0 * tauSw e0).permMatrix K) := by
    rw [Matrix.permMatrix_mul]; rfl
  rw [this, tauSw_sq, Matrix.permMatrix_one]

theorem adjM_Sb (e0 : Fin m) : adjM σ (Sb K e0) = Sb K e0 := by
  ext a b
  have h2 : ∀ x, tauSw e0 (tauSw e0 x) = x := fun x => by
    have := congrArg (fun p : Equiv.Perm (Fin m ⊕ Fin m) => p x) (tauSw_sq e0)
    simpa [Equiv.Perm.mul_apply] using this
  simp only [adjM, Matrix.transpose_apply, Matrix.map_apply, Sb, permMatrix_apply']
  by_cases h : tauSw e0 b = a
  · have : tauSw e0 a = b := by rw [← h, h2]
    simp [h, this]
  · have : ¬ tauSw e0 a = b := fun h' => h (by rw [← h', h2])
    simp [h, this]

theorem det_Sb (e0 : Fin m) : (Sb K e0).det = -1 := by
  rw [Sb, Matrix.det_permutation, tauSw, Equiv.Perm.sign_swap (by simp)]
  simp

theorem Jb_tau (e0 : Fin m) (a b : Fin m ⊕ Fin m) :
    Jb K (Jm K m) (tauSw e0 a) (tauSw e0 b) = Jb K (Jm K m) a b := by
  rcases a with i | i <;> rcases b with j | j <;>
    simp only [tauSw, Equiv.swap_apply_def, Jb, Jm, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
      Matrix.zero_apply] <;>
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega

/-- the transposition as an element of `GL_{m+m}` -/
@[expose] def Sg (e0 : Fin m) : GL (Fin (m + m)) K :=
  ⟨(rr K m).symm (Sb K e0), (rr K m).symm (Sb K e0),
    by rw [← map_mul, Sb_mul_self, map_one], by rw [← map_mul, Sb_mul_self, map_one]⟩

theorem rr_Sg (e0 : Fin m) :
    rr K m ((Sg e0 : GL (Fin (m + m)) K) : Matrix (Fin (m + m)) (Fin (m + m)) K) = Sb K e0 := by
  simp [Sg]

theorem Sg_inv (e0 : Fin m) : (Sg e0 : GL (Fin (m + m)) K)⁻¹ = Sg e0 := rfl

theorem Sg_mem_Un (hσ : ∀ x, σ (σ x) = x) (e0 : Fin m) : (Sg e0 : GL (Fin (m + m)) K) ∈ Un σ (m + m) := by
  rw [mem_Un_iff, rr_Sg, adjM_Sb]
  have h2 : tauSw e0 * tauSw e0 = 1 := tauSw_sq e0
  ext a b
  exact (perm_conj (K := K) (tauSw e0) h2 (Jb K (Jm K m)) a b).trans (Jb_tau e0 a b)

theorem det_Sg (e0 : Fin m) :
    ((Sg e0 : GL (Fin (m + m)) K) : Matrix (Fin (m + m)) (Fin (m + m)) K).det = -1 := by
  rw [← det_rr, rr_Sg, det_Sb]

end CFSG.LeanEval.Ore.SUn.Cell
