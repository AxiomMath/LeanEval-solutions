module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.NF

/-!
# Normal form with prescribed indices: `R e_a = u`, `vᵀ R = e_bᵀ`
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {n : ℕ} {K : Type} [Field K]

lemma exists_perm_two_ctr {a b i j : Fin n} (hab : a ≠ b) (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin n), σ a = i ∧ σ b = j := by
  set τ1 : Equiv.Perm (Fin n) := Equiv.swap a i
  have h1 : τ1 a = i := Equiv.swap_apply_left a i
  have hb : τ1 b ≠ i := by
    intro h; apply hab; apply τ1.injective; rw [h, h1]
  set τ2 : Equiv.Perm (Fin n) := Equiv.swap (τ1 b) j
  refine ⟨τ1.trans τ2, ?_, ?_⟩
  · show τ2 (τ1 a) = i
    rw [h1]; exact Equiv.swap_apply_of_ne_of_ne hb.symm hij
  · show τ2 (τ1 b) = j
    exact Equiv.swap_apply_left _ _

/-- permutation matrix `P e_s = e_{σ s}` -/
@[expose] def permM (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun r s => if r = σ s then 1 else 0

lemma permM_mul_T (σ : Equiv.Perm (Fin n)) : (permM σ : Matrix (Fin n) (Fin n) K) * (permM σ)ᵀ = 1 := by
  ext r t
  simp only [permM, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
  by_cases h : r = t
  · subst h
    rw [Finset.sum_eq_single (σ.symm r)]
    · simp
    · intro s _ hs
      have : r ≠ σ s := fun h' => hs (by rw [h']; simp)
      simp [this]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro s _
    by_cases h1 : r = σ s
    · have : t ≠ σ s := fun h' => h (h1.trans h'.symm)
      simp [this]
    · simp [h1]

lemma nf_fixed {a b : Fin n} (hab : a ≠ b) {u v : Fin n → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (hc : v ⬝ᵥ u = 0) :
    ∃ R : Matrix (Fin n) (Fin n) K, IsUnit R.det ∧ R *ᵥ Pi.single a 1 = u ∧
      v ᵥ* R = Pi.single b 1 := by
  obtain ⟨i, j, hij, R, hR, hRe, hvR⟩ := nf_zero u v hu hv hc
  obtain ⟨σ, hσa, hσb⟩ := exists_perm_two_ctr hab hij
  have hPu : IsUnit (permM σ : Matrix (Fin n) (Fin n) K).det :=
    Matrix.isUnit_det_of_right_inverse (permM_mul_T σ)
  refine ⟨R * permM σ, by rw [Matrix.det_mul]; exact hR.mul hPu, ?_, ?_⟩
  · have : (permM σ : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single a 1 = Pi.single i 1 := by
      ext r
      simp [permM, Matrix.mulVec_single_one, Pi.single_apply, hσa]
    rw [← Matrix.mulVec_mulVec, this, hRe]
  · have : (Pi.single j 1 : Fin n → K) ᵥ* permM σ = Pi.single b 1 := by
      ext s
      simp only [Matrix.vecMul, dotProduct, permM, Matrix.of_apply, Pi.single_apply]
      rw [Finset.sum_eq_single j]
      · simp only [if_true, one_mul]
        by_cases h : s = b
        · subst h; simp [hσb]
        · have : j ≠ σ s := fun h' => h (σ.injective (by rw [hσb, h']))
          simp [h, this]
      · intro r _ hr; simp [hr]
      · simp
    rw [← Matrix.vecMul_vecMul, hvR, this]

end CFSG.LeanEval.Ore
