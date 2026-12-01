module

public import LeanEval.Ore.Lie.GLFactor.TriWeak
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.Glue
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.CycRev
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.CycTri

/-!
# Glue for weakly regular triangular factors: `L·U = s·s'⁻¹` with eigenvalue pattern `(a, λ, …, λ)`
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix Polynomial

variable {k : ℕ} {K : Type} [Field K]

/-- diagonal pattern `(a, λ, …, λ)` -/
@[expose] def pat (k : ℕ) (a lam : K) : Fin (k+2) → K := fun i => if (i : ℕ) = 0 then a else lam

theorem pat_ne_zero {a lam : K} (ha : a ≠ 0) (hl : lam ≠ 0) (i : Fin (k+2)) : pat k a lam i ≠ 0 := by
  unfold pat; split_ifs <;> assumption

theorem pat_peel {a lam : K} (hne : a ≠ lam) : PeelOK (pat k a lam) := by
  intro i
  by_cases hi : (i : ℕ) = 0
  · left
    intro j hj
    have : (j : ℕ) ≠ 0 := by have := Fin.lt_def.1 hj; omega
    simp only [pat, if_pos hi, if_neg this]
    exact fun h => hne h.symm
  · right
    intro j hj
    have : (j : ℕ) ≠ 0 := by have := Fin.lt_def.1 hj; omega
    simp only [pat, if_neg hi, if_neg this]

theorem pat_peel_any {a lam : K} : PeelOK (pat k a lam) := by
  by_cases hne : a = lam
  · intro i
    right
    intro j _
    simp only [pat, hne]; split_ifs <;> rfl
  · exact pat_peel (fun h => hne h)

theorem pat_prod (a lam : K) : ∏ i, pat k a lam i = a * lam ^ (k + 1) := by
  simp [pat, Fin.prod_univ_succ, Fin.val_succ]

theorem pat_pair {a lam : K} (h1 : a * lam ≠ 1) (h2 : lam * lam ≠ 1) (i j : Fin (k+2)) (hij : i ≠ j) :
    pat k a lam i * pat k a lam j ≠ 1 := by
  unfold pat
  by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0
  · exact absurd (Fin.ext (by omega)) hij
  · simp [hi, hj, h1]
  · simp [hi, hj, mul_comm, h1]
  · simp [hi, hj, h2]

/-- centraliser of an upper triangular matrix with diagonal pattern `(a,λ,…,λ)` has surjective determinant -/
theorem ut_cent_det_pat {a lam : K} (hne : a ≠ lam) (E : Matrix (Fin (k+2)) (Fin (k+2)) K)
    (hE : ∀ i j : Fin (k+2), j < i → E i j = 0) (hd : ∀ i, E i i = pat k a lam i) (c : Kˣ) :
    ∃ Z : Matrix.GeneralLinearGroup (Fin (k+2)) K,
      (Z : Matrix (Fin (k+2)) (Fin (k+2)) K) * E = E * (Z : Matrix (Fin (k+2)) (Fin (k+2)) K) ∧
        Matrix.GeneralLinearGroup.det Z = c := by
  have hal : a - lam ≠ 0 := sub_ne_zero.2 hne
  set g : K[X] := 1 + C (((c : K) - 1) / (a - lam)) * (X - C lam) with hg
  have gμ : g.eval a = c := by
    simp only [hg, eval_add, eval_one, eval_mul, eval_C, eval_sub, eval_X]
    rw [div_mul_cancel₀ _ hal]; ring
  have g1 : g.eval lam = 1 := by simp [hg]
  obtain ⟨hZ0, hZd⟩ := ut_aeval hE g
  have hdet : (aeval E g).det = c := by
    have hZ : (aeval E g).BlockTriangular id := fun i j h => hZ0 i j h
    rw [Matrix.det_of_upperTriangular hZ]
    simp only [hZd, hd]
    simp [pat, Fin.prod_univ_succ, Fin.val_succ, gμ, g1]
  have hu : IsUnit (aeval E g) := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet]; exact c.isUnit
  refine ⟨hu.unit, ?_, ?_⟩
  · show aeval E g * E = E * aeval E g
    calc aeval E g * E = aeval E (g * X) := by rw [map_mul, aeval_X]
      _ = aeval E (X * g) := by rw [mul_comm]
      _ = E * aeval E g := by rw [map_mul, aeval_X]
  · ext
    simp [Matrix.GeneralLinearGroup.val_det_apply, hdet]

theorem glue_weak {a lam : K} (ha : a ≠ 0) (hl : lam ≠ 0) (hmode : a ≠ lam ∨ (a = lam ∧ ∀ x : K, IsSquare x)) (ha1 : a ≠ 1) (hl1 : lam ≠ 1)
    (h2 : lam * lam ≠ 1) (h1 : a * lam ≠ 1) (hsq : IsSquare (a * lam ^ (k + 1)))
    (L U : Matrix (Fin (k+2)) (Fin (k+2)) K) (hL : RegUnitLower L) (hU : RegUnitUpper U) :
    ∃ s g₀ : GL (Fin (k+2)) K, WeakReg (s : Matrix (Fin (k+2)) (Fin (k+2)) K) ∧
      WeakReg ((g₀ * s * g₀⁻¹ : GL (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K) ∧
      IsSquare ((s : Matrix (Fin (k+2)) (Fin (k+2)) K).det) ∧
      IsSquare ((g₀ : Matrix (Fin (k+2)) (Fin (k+2)) K).det) ∧
      ((s * (g₀ * s * g₀⁻¹)⁻¹ : GL (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K) = L * U := by
  obtain ⟨hL0, hL1, hL2⟩ := hL
  obtain ⟨hU0, hU1, hU2⟩ := hU
  set β : Fin (k+2) → K := pat k a lam with hβdef
  have hβ : ∀ i, β i ≠ 0 := pat_ne_zero ha hl
  have hpeel : PeelOK β := pat_peel_any
  have hpeel' : PeelOK (fun i => (β i)⁻¹) := by
    intro i
    rcases hpeel i with h | h
    · left; intro j hj heq; exact h j hj (inv_injective heq)
    · right; intro j hj; show (β j)⁻¹ = (β i)⁻¹; rw [h j hj]
  set D : Matrix (Fin (k+2)) (Fin (k+2)) K := Matrix.diagonal β with hD
  set Di : Matrix (Fin (k+2)) (Fin (k+2)) K := Matrix.diagonal (fun i => (β i)⁻¹) with hDi
  set B := L * D with hB
  set C := Di * U with hC
  have hBe : ∀ i j, B i j = L i j * β j := fun i j => by simp [hB, hD, Matrix.mul_diagonal]
  have hCe : ∀ i j, C i j = (β i)⁻¹ * U i j := fun i j => by simp [hC, hDi, Matrix.diagonal_mul]
  have hDDi : D * Di = 1 := by
    rw [hD, hDi, Matrix.diagonal_mul_diagonal]
    have : (fun i => β i * (β i)⁻¹) = fun _ => (1 : K) := funext fun i => mul_inv_cancel₀ (hβ i)
    rw [this]; exact Matrix.diagonal_one
  have hBC : B * C = L * U := by
    rw [hB, hC, Matrix.mul_assoc, ← Matrix.mul_assoc D, hDDi, Matrix.one_mul]
  have hB0 : ∀ i j : Fin (k+2), i < j → B i j = 0 := fun i j h => by rw [hBe, hL0 i j h, zero_mul]
  have hBd : ∀ i, B i i = β i := fun i => by rw [hBe, hL1, one_mul]
  have hB2 : ∀ i j : Fin (k+2), (j : ℕ) + 1 = i → B i j ≠ 0 := fun i j h => by
    rw [hBe]; exact mul_ne_zero (hL2 i j h) (hβ j)
  have hC0 : ∀ i j : Fin (k+2), j < i → C i j = 0 := fun i j h => by rw [hCe, hU0 i j h, mul_zero]
  have hCd : ∀ i, C i i = (β i)⁻¹ := fun i => by rw [hCe, hU1, mul_one]
  have hC2 : ∀ i j : Fin (k+2), (i : ℕ) + 1 = j → C i j ≠ 0 := fun i j h => by
    rw [hCe]; exact mul_ne_zero (inv_ne_zero (hβ i)) (hU2 i j h)
  have hdetL : L.det = 1 := by
    have : L.BlockTriangular OrderDual.toDual := fun i j h => hL0 i j h
    rw [Matrix.det_of_lowerTriangular L this]; simp [hL1]
  have hdetU : U.det = 1 := by
    have : U.BlockTriangular id := fun i j h => hU0 i j h
    rw [Matrix.det_of_upperTriangular this]; simp [hU1]
  have hdetD : D.det = a * lam ^ (k + 1) := by
    rw [hD, Matrix.det_diagonal, hβdef, pat_prod]
  have hdetDi : Di.det = (a * lam ^ (k + 1))⁻¹ := by
    rw [hDi, Matrix.det_diagonal, Finset.prod_inv_distrib, hβdef, pat_prod]
  have hdetB : B.det = a * lam ^ (k + 1) := by rw [hB, Matrix.det_mul, hdetL, hdetD, one_mul]
  have hdetC : C.det = (a * lam ^ (k + 1))⁻¹ := by rw [hC, Matrix.det_mul, hdetDi, hdetU, mul_one]
  have hne0 : a * lam ^ (k + 1) ≠ 0 := mul_ne_zero ha (pow_ne_zero _ hl)
  have hBu : IsUnit B.det := by rw [hdetB]; exact isUnit_iff_ne_zero.2 hne0
  have hCu : IsUnit C.det := by rw [hdetC]; exact isUnit_iff_ne_zero.2 (inv_ne_zero hne0)
  obtain ⟨vB, hvB⟩ := isCyclicVec_lower (k+1) B hB0 hB2 (by simpa [hBd] using hpeel)
  obtain ⟨vC, hvC⟩ := isCyclicVec_upper (k+1) C hC0 hC2 (by simpa [hCd] using hpeel')
  have hvCi := isCyclicVec_inv hvC hCu
  obtain ⟨hI0, hId⟩ := ut_inv hC0 hCu
  have hcp : B.charpoly = (C⁻¹).charpoly := by
    rw [charpoly_lower B hB0, charpoly_upper (C⁻¹) hI0]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hBd, hId, hCd, inv_inv]
  obtain ⟨P, hP⟩ := exists_conj_of_cyclic B (C⁻¹) vB vC hvB hvCi hcp
  have hdiagCi : ∀ i, (C⁻¹) i i = pat k a lam i := fun i => by rw [hId, hCd, inv_inv]
  have hBU : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).2 hBu
  have hCiU : IsUnit (C⁻¹) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv]
    exact (Ring.inverse_unit hCu.unit ▸ (hCu.unit⁻¹).isUnit : _)
  set sB : GL (Fin (k+2)) K := hBU.unit with hsB
  set Ci : GL (Fin (k+2)) K := hCiU.unit with hCi
  have hsBv : (sB : Matrix (Fin (k+2)) (Fin (k+2)) K) = B := rfl
  have hCiv : (Ci : Matrix (Fin (k+2)) (Fin (k+2)) K) = C⁻¹ := rfl
  have hPgl : Ci = P * sB * P⁻¹ := Units.ext (by simpa [hsBv, hCiv] using hP)
  obtain ⟨Q, hconj, hQsq⟩ : ∃ Q : GL (Fin (k+2)) K, Q * sB * Q⁻¹ = Ci ∧
      IsSquare ((Q : Matrix (Fin (k+2)) (Fin (k+2)) K).det) := by
    rcases hmode with hne | ⟨_, hall⟩
    · -- the centraliser of `C⁻¹` adjusts the determinant of the conjugator
      obtain ⟨Z, hZ, hZd⟩ := ut_cent_det_pat hne (C⁻¹) hI0 hdiagCi
        (Units.mk0 ((P : Matrix (Fin (k+2)) (Fin (k+2)) K).det)⁻¹
          (inv_ne_zero (isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 P.isUnit))))
      have hZgl : Z * Ci = Ci * Z := Units.ext (by simpa [hCiv] using hZ)
      refine ⟨Z * P, ?_, ?_⟩
      · calc (Z * P) * sB * (Z * P)⁻¹ = Z * (P * sB * P⁻¹) * Z⁻¹ := by group
          _ = Z * Ci * Z⁻¹ := by rw [hPgl]
          _ = Ci := by rw [hZgl]; group
      · have hdZ : (Z : Matrix (Fin (k+2)) (Fin (k+2)) K).det = ((P : Matrix (Fin (k+2)) (Fin (k+2)) K).det)⁻¹ := by
          have := congrArg (fun u : Kˣ => (u : K)) hZd
          simpa [Matrix.GeneralLinearGroup.val_det_apply] using this
        have hPd : (P : Matrix (Fin (k+2)) (Fin (k+2)) K).det ≠ 0 :=
          isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 P.isUnit)
        rw [Units.val_mul, Matrix.det_mul, hdZ, inv_mul_cancel₀ hPd]
        exact ⟨1, by simp⟩
    · exact ⟨P, hPgl.symm, hall _⟩
  refine ⟨sB, Q, ?_, ?_, ?_, hQsq, ?_⟩
  · rw [hsBv]
    exact weak_of_lower B hB0 (fun i => by rw [hBd, hβdef]; unfold pat; split_ifs <;> assumption)
      (fun i j hij => by rw [hBd, hBd, hβdef]; exact pat_pair h1 h2 i j hij)
  · rw [hconj, hCiv]
    exact weak_of_upper (C⁻¹) hI0 (fun i => by rw [hdiagCi]; unfold pat; split_ifs <;> assumption)
      (fun i j hij => by rw [hdiagCi, hdiagCi]; exact pat_pair h1 h2 i j hij)
  · rw [hsBv, hdetB]; exact hsq
  · rw [hconj, Units.val_mul, Matrix.coe_units_inv, hsBv, hCiv, Matrix.nonsing_inv_nonsing_inv _ hCu, hBC]

end CFSG.LeanEval.Ore