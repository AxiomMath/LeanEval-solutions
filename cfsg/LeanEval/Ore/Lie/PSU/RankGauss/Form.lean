module

public import LeanEval.Ore.Lie.PSU.RankGauss.Defs
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueBHermitianBasis

/-!
# SU_n rank induction: the hermitian form

Sesquilinearity of the form `hf` (additivity, scalar behaviour, symmetry) and the antidiagonal matrix `Jn`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K] (σ : K →+* K) {n : ℕ}

/-- The Hermitian form `h(x, y) = x^* J_n y` as a plain function. -/
@[expose] def hf (x y : Fin n → K) : K := ∑ i, σ (x i) * y (Fin.rev i)

theorem hf_add_left (x x' y : Fin n → K) : hf σ (x + x') y = hf σ x y + hf σ x' y := by
  simp [hf, add_mul, Finset.sum_add_distrib]

theorem hf_add_right (x y y' : Fin n → K) : hf σ x (y + y') = hf σ x y + hf σ x y' := by
  simp [hf, mul_add, Finset.sum_add_distrib]

theorem hf_smul_left (c : K) (x y : Fin n → K) : hf σ (c • x) y = σ c * hf σ x y := by
  simp [hf, Finset.mul_sum, mul_assoc]

theorem hf_smul_right (c : K) (x y : Fin n → K) : hf σ x (c • y) = c * hf σ x y := by
  simp [hf, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring

theorem hf_zero_left (y : Fin n → K) : hf σ 0 y = 0 := by simp [hf]
theorem hf_zero_right (x : Fin n → K) : hf σ x 0 = 0 := by simp [hf]

theorem hf_comm (hσσ : ∀ x, σ (σ x) = x) (x y : Fin n → K) : hf σ y x = σ (hf σ x y) := by
  simp only [hf, map_sum, map_mul, hσσ]
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

/-- the Hermitian form as a sesquilinear map -/
@[expose] def hl : (Fin n → K) →ₛₗ[σ] (Fin n → K) →ₗ[K] K :=
  LinearMap.mk₂'ₛₗ σ (RingHom.id K) (hf σ) (hf_add_left σ) (hf_smul_left σ)
    (hf_add_right σ) (hf_smul_right σ)

@[simp] theorem hl_apply (x y : Fin n → K) : hl σ x y = hf σ x y := rfl


theorem Jn_mulVec (y : Fin n → K) (i : Fin n) : (Jn n *ᵥ y) i = y (Fin.rev i) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Jn, Matrix.of_apply]
  rw [Finset.sum_eq_single (Fin.rev i)]
  · have : i.val + (Fin.rev i).val + 1 = n := by
      rw [Fin.val_rev]; omega
    rw [if_pos this, one_mul]
  · intro j _ hj
    have : ¬ (i.val + j.val + 1 = n) := by
      intro h
      apply hj
      apply Fin.ext
      rw [Fin.val_rev]; omega
    simp [this]
  · simp

theorem hf_eq_dot (x y : Fin n → K) : hf σ x y = (fun i => σ (x i)) ⬝ᵥ (Jn n *ᵥ y) := by
  simp [hf, dotProduct, Jn_mulVec]

theorem hf_mulVec (M N : Matrix (Fin n) (Fin n) K) (x y : Fin n → K) :
    hf σ (M *ᵥ x) (N *ᵥ y) = (fun i => σ (x i)) ⬝ᵥ ((adjN σ M * Jn n * N) *ᵥ y) := by
  rw [hf_eq_dot]
  have h1 : (fun i => σ ((M *ᵥ x) i)) = (M.map σ) *ᵥ (fun i => σ (x i)) := by
    funext i
    exact RingHom.map_mulVec σ M x i
  have h2 : ∀ (M' : Matrix (Fin n) (Fin n) K) (x' w : Fin n → K),
      (M' *ᵥ x') ⬝ᵥ w = x' ⬝ᵥ (M'ᵀ *ᵥ w) := by
    intro M' x' w
    calc (M' *ᵥ x') ⬝ᵥ w = w ⬝ᵥ (M' *ᵥ x') := dotProduct_comm _ _
      _ = (w ᵥ* M') ⬝ᵥ x' := Matrix.dotProduct_mulVec _ _ _
      _ = (M'ᵀ *ᵥ w) ⬝ᵥ x' := by rw [Matrix.mulVec_transpose]
      _ = x' ⬝ᵥ (M'ᵀ *ᵥ w) := dotProduct_comm _ _
  rw [h1, h2]
  simp only [adjN, Matrix.mulVec_mulVec, Matrix.mul_assoc]

theorem hf_single_left (i : Fin n) (a : K) (y : Fin n → K) :
    hf σ (Pi.single i a) y = σ a * y (Fin.rev i) := by
  classical
  simp only [hf]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

theorem hf_single_right (x : Fin n → K) (j : Fin n) (b : K) :
    hf σ x (Pi.single j b) = σ (x (Fin.rev j)) * b := by
  classical
  simp only [hf]
  rw [Finset.sum_eq_single (Fin.rev j)]
  · simp
  · intro i _ hi
    have : Fin.rev i ≠ j := by
      intro h; apply hi; rw [← h]; simp
    simp [Pi.single_apply, this]
  · simp

theorem hf_col (M N : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    hf σ (M *ᵥ Pi.single i 1) (N *ᵥ Pi.single j 1) = (adjN σ M * Jn n * N : Matrix (Fin n) (Fin n) K) i j := by
  classical
  rw [hf_mulVec]
  have : ∀ w : Fin n → K, (fun k => σ ((Pi.single i 1 : Fin n → K) k)) ⬝ᵥ w = w i := by
    intro w
    have : (fun k => σ ((Pi.single i 1 : Fin n → K) k)) = Pi.single i 1 := by
      funext k
      by_cases h : k = i <;> simp [Pi.single_apply, h]
    rw [this]; simp
  rw [this]
  simp [Matrix.mulVec_single_one]

theorem hf_nondeg (x : Fin n → K) (h : ∀ y, hf σ x y = 0) : x = 0 := by
  funext i
  have := h (Pi.single (Fin.rev i) 1)
  rw [hf_single_right] at this
  simp only [Fin.rev_rev, mul_one] at this
  simpa using this

theorem hf_Un {c : GL (Fin n) K} (hc : c ∈ Un σ n) (x y : Fin n → K) :
    hf σ ((c : Matrix (Fin n) (Fin n) K) *ᵥ x) ((c : Matrix (Fin n) (Fin n) K) *ᵥ y) = hf σ x y := by
  rw [hf_mulVec, show adjN σ (c : Matrix (Fin n) (Fin n) K) * Jn n * (c : Matrix (Fin n) (Fin n) K) = Jn n from hc,
    ← hf_eq_dot]

end CFSG.LeanEval.Ore.SUn
