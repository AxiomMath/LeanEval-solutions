module

public import LeanEval.Ore.Lie.GLNielsen.ETune11

/-!
# The tuning lemma `exists_Z_cyc`
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix Polynomial CFSG.LeanEval.Ore.GLCore

variable {K : Type*} [Field K]

theorem exists_Z_cyc_succ {n : ℕ} (m : ℕ) (hm : 0 < m) (hms : m < n + 1)
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (hU : ∀ i j : Fin (n + 1), j < i → U i j = 0)
    (hd : ∀ i, U i i ≠ 0) {g : K[X]} (hg : g.Monic) (hgd : g.natDegree = n + 1)
    (hg0 : g.coeff 0 = - U.det) :
    ∃ U' : Matrix (Fin (n + 1)) (Fin (n + 1)) K,
      (∀ i j : Fin (n + 1), ¬ (i.val < m ∧ m ≤ j.val) → U' i j = U i j) ∧
      IsCyc (cycS K (n + 1) * U') g := by
  obtain ⟨ζ, y, hρ⟩ := exists_zeta_y hU hd hm hms (fun t => - g.coeff (n + 1 - 1 - t))
  refine ⟨Ufam U m ζ y, fun i j h => Ufam_agree hm h, ?_⟩
  have hreg := regUp_Npert (m := m) hU hd ζ
  have hcyc := isCyc_add_vecMulVec hreg (rfixf U m + yt m y)
  have hE : cycS K (n + 1) * Ufam U m ζ y =
      Npert U m ζ + vecMulVec (evec K (n + 1)) (rfixf U m + yt m y) := by
    rw [cycS_mul_eq, Nof_Ufam hms]
    congr 2
    funext j
    exact Ufam_row0 j
  rw [hE]
  set ρ : ℕ → K := fun t => (rfixf U m + yt m y) ⬝ᵥ kap (Npert U m ζ) t with hρdef
  have hdet : (Ufam U m ζ y).det = U.det := by
    rw [Matrix.det_of_upperTriangular (M := Ufam U m ζ y) (fun i j hji => Ufam_lower hU hm i j hji),
      Matrix.det_of_upperTriangular (M := U) (fun i j hji => hU i j hji)]
    exact Finset.prod_congr rfl fun i _ => Ufam_diag hm i
  have hdE := Matrix.det_eq_sign_charpoly_coeff (Npert U m ζ +
    vecMulVec (evec K (n + 1)) (rfixf U m + yt m y))
  have hdetE : (Npert U m ζ + vecMulVec (evec K (n + 1)) (rfixf U m + yt m y)).det =
      (-1) ^ n * U.det := by rw [← hE, Matrix.det_mul, det_cycS, hdet]
  rw [hdetE, hcyc.1, recPoly_coeff_zero (n + 1) (by omega), Fintype.card_fin] at hdE
  have hlast : ρ n = - g.coeff (n + 1 - 1 - n) := by
    have hne : ((-1 : K) ^ n) ≠ 0 := pow_ne_zero _ (by simp)
    have : (-1 : K) ^ n * ρ n = (-1) ^ n * U.det := by
      have h2 : (-1 : K) ^ (n + 1) * - ρ (n + 1 - 1) = (-1) ^ n * ρ n := by
        simp [pow_succ]
      rw [Nat.add_sub_cancel] at h2 hdE
      linear_combination h2 - hdE
    have h3 := mul_left_cancel₀ hne this
    have e : n + 1 - 1 - n = 0 := by omega
    rw [e, hg0, h3]; simp
  have heq : recPoly (n + 1) ρ = g := by
    rw [← recPoly_tau hg hgd]
    refine recPoly_congr (n + 1) fun t ht => ?_
    by_cases htn : t = n
    · subst htn; exact hlast
    · exact hρ t (by omega)
  rw [heq] at hcyc
  exact hcyc

end CFSG.LeanEval.Ore.GLNielsen
