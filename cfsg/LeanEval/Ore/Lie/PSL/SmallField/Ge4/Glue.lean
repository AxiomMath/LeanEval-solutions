module

public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.TriAlg
public import LeanEval.Ore.Lie.PSL.SmallField.Criterion
public import LeanEval.Ore.Lie.PSL.SmallField.Basic
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.Defs

public section

namespace CFSG.LeanEval.Ore

open Matrix Polynomial

theorem exists_mu (K : Type) [Field K] [Finite K] (h4 : 4 ≤ Nat.card K) :
    ∃ μ : K, μ ≠ 0 ∧ μ ≠ 1 ∧ μ * μ ≠ 1 := by
  classical
  haveI := Fintype.ofFinite K
  by_contra hcon
  push Not at hcon
  have : (Finset.univ : Finset K) ⊆ {0, 1, -1} := by
    intro x _
    by_cases h0 : x = 0
    · simp [h0]
    by_cases h1 : x = 1
    · simp [h1]
    have := hcon x h0 h1
    rcases mul_self_eq_one_iff.1 this with h | h
    · exact absurd h h1
    · simp [h]
  have hc := Finset.card_le_card this
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at hc
  have : ({0, 1, -1} : Finset K).card ≤ 3 := Finset.card_le_three
  omega

/-- diagonal pattern  -/
@[expose] def betaPat {k : ℕ} {K : Type*} [Field K] (μ : K) : Fin (k+2) → K :=
  fun i => if (i : ℕ) = 0 then μ else if (i : ℕ) = 1 then μ⁻¹ else 1

theorem betaPat_ne_zero {k : ℕ} {K : Type*} [Field K] {μ : K} (hμ : μ ≠ 0) (i : Fin (k+2)) :
    betaPat μ i ≠ 0 := by
  unfold betaPat; split_ifs <;> simp [hμ]

theorem betaPat_prod {k : ℕ} {K : Type*} [Field K] {μ : K} (hμ : μ ≠ 0) :
    ∏ i, betaPat (k := k) μ i = 1 := by
  simp [betaPat, Fin.prod_univ_succ, hμ, Fin.val_succ]

theorem betaPat_peel {k : ℕ} {K : Type*} [Field K] {μ : K} (hμ : μ ≠ 0) (h1 : μ ≠ 1)
    (h2 : μ * μ ≠ 1) : PeelOK (betaPat (k := k) μ) := by
  intro i
  by_cases hi0 : (i : ℕ) = 0
  · left
    intro j hj
    have hj' : (0:ℕ) < j := by have := Fin.lt_def.1 hj; omega
    unfold betaPat
    rw [if_pos hi0]
    split_ifs with h3 h4
    · omega
    · intro h
      apply h2
      field_simp at h
      linear_combination -h
    · exact fun h => h1 h.symm
  by_cases hi1 : (i : ℕ) = 1
  · left
    intro j hj
    have hj' : (1:ℕ) < j := by have := Fin.lt_def.1 hj; omega
    unfold betaPat
    rw [if_neg hi0, if_pos hi1]
    split_ifs with h3 h4
    · omega
    · omega
    · intro h
      exact h1 (by simpa using h.symm)
  · right
    intro j hj
    have hj' : (i : ℕ) < j := Fin.lt_def.1 hj
    unfold betaPat
    rw [if_neg hi0, if_neg hi1, if_neg (by omega), if_neg (by omega)]


/-- centraliser of the upper triangular matrix with diagonal pattern has surjective determinant -/
theorem ut_centralizer_det {k : ℕ} {K : Type*} [Field K] {μ : K} (hμ : μ ≠ 0) (h1 : μ ≠ 1)
    (h2 : μ * μ ≠ 1) (E : Matrix (Fin (k+2)) (Fin (k+2)) K)
    (hE : ∀ i j : Fin (k+2), j < i → E i j = 0) (hd : ∀ i, E i i = betaPat μ i) (c : Kˣ) :
    ∃ Z : Matrix.GeneralLinearGroup (Fin (k+2)) K,
      (Z : Matrix (Fin (k+2)) (Fin (k+2)) K) * E = E * (Z : Matrix (Fin (k+2)) (Fin (k+2)) K) ∧
        Matrix.GeneralLinearGroup.det Z = c := by
  have hne : μ - μ⁻¹ ≠ 0 := by
    intro h
    apply h2
    have : μ = μ⁻¹ := sub_eq_zero.1 h
    field_simp at this
    linear_combination this
  have ha : (μ - μ⁻¹) * (μ - 1) ≠ 0 := mul_ne_zero hne (sub_ne_zero.2 h1)
  set g : K[X] := 1 + C (((c : K) - 1) / ((μ - μ⁻¹) * (μ - 1))) * ((X - C μ⁻¹) * (X - C 1)) with hg
  have gμ : g.eval μ = c := by
    simp only [hg, eval_add, eval_one, eval_mul, eval_C, eval_sub, eval_X]
    rw [div_mul_cancel₀ _ ha]
    ring
  have gμ' : g.eval μ⁻¹ = 1 := by simp [hg]
  have g1 : g.eval 1 = 1 := by simp [hg]
  obtain ⟨hZ0, hZd⟩ := ut_aeval hE g
  have hdet : (aeval E g).det = c := by
    have hZ : (aeval E g).BlockTriangular id := fun i j h => hZ0 i j h
    rw [Matrix.det_of_upperTriangular hZ]
    simp only [hZd, hd]
    simp [betaPat, Fin.prod_univ_succ, Fin.val_succ, gμ, gμ', g1]
  have hu : IsUnit (aeval E g) := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet]; exact c.isUnit
  refine ⟨hu.unit, ?_, ?_⟩
  · show aeval E g * E = E * aeval E g
    calc aeval E g * E = aeval E (g * X) := by rw [map_mul, aeval_X]
      _ = aeval E (X * g) := by rw [mul_comm]
      _ = E * aeval E g := by rw [map_mul, aeval_X]
  · ext
    simp [Matrix.GeneralLinearGroup.val_det_apply, hdet]


theorem glue_core (k : ℕ) (K : Type) [Field K] {μ : K} (hμ : μ ≠ 0) (h1 : μ ≠ 1) (h2 : μ * μ ≠ 1)
    (L U : Matrix (Fin (k+2)) (Fin (k+2)) K) (hL : RegUnitLower L) (hU : RegUnitUpper U)
    (A : Matrix.SpecialLinearGroup (Fin (k+2)) K)
    (hA : (A : Matrix (Fin (k+2)) (Fin (k+2)) K) = L * U) :
    ∃ x y : Matrix.SpecialLinearGroup (Fin (k+2)) K, A = x * y * x⁻¹ * y⁻¹ := by
  obtain ⟨hL0, hL1, hL2⟩ := hL
  obtain ⟨hU0, hU1, hU2⟩ := hU
  set β : Fin (k+2) → K := betaPat μ with hβdef
  have hβ : ∀ i, β i ≠ 0 := betaPat_ne_zero hμ
  have hpeel : PeelOK β := betaPat_peel hμ h1 h2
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
  -- triangularity
  have hB0 : ∀ i j : Fin (k+2), i < j → B i j = 0 := fun i j h => by rw [hBe, hL0 i j h, zero_mul]
  have hBd : ∀ i, B i i = β i := fun i => by rw [hBe, hL1, one_mul]
  have hB2 : ∀ i j : Fin (k+2), (j : ℕ) + 1 = i → B i j ≠ 0 := fun i j h => by
    rw [hBe]; exact mul_ne_zero (hL2 i j h) (hβ j)
  have hC0 : ∀ i j : Fin (k+2), j < i → C i j = 0 := fun i j h => by rw [hCe, hU0 i j h, mul_zero]
  have hCd : ∀ i, C i i = (β i)⁻¹ := fun i => by rw [hCe, hU1, mul_one]
  have hC2 : ∀ i j : Fin (k+2), (i : ℕ) + 1 = j → C i j ≠ 0 := fun i j h => by
    rw [hCe]; exact mul_ne_zero (inv_ne_zero (hβ i)) (hU2 i j h)
  -- determinants
  have hdetL : L.det = 1 := by
    have : L.BlockTriangular OrderDual.toDual := fun i j h => hL0 i j h
    rw [Matrix.det_of_lowerTriangular L this]; simp [hL1]
  have hdetU : U.det = 1 := by
    have : U.BlockTriangular id := fun i j h => hU0 i j h
    rw [Matrix.det_of_upperTriangular this]; simp [hU1]
  have hdetD : D.det = 1 := by
    rw [hD, Matrix.det_diagonal]; exact betaPat_prod hμ
  have hdetDi : Di.det = 1 := by
    rw [hDi, Matrix.det_diagonal, Finset.prod_inv_distrib]
    have := betaPat_prod (k := k) hμ
    simp only [hβdef] at *
    rw [this]; simp
  have hdetB : B.det = 1 := by rw [hB, Matrix.det_mul, hdetL, hdetD, one_mul]
  have hdetC : C.det = 1 := by rw [hC, Matrix.det_mul, hdetDi, hdetU, one_mul]
  have hCu : IsUnit C.det := by rw [hdetC]; exact isUnit_one
  -- cyclicity
  obtain ⟨vB, hvB⟩ := isCyclicVec_lower (k+1) B hB0 hB2 (by simpa [hBd] using hpeel)
  obtain ⟨vC, hvC⟩ := isCyclicVec_upper (k+1) C hC0 hC2 (by simpa [hCd] using hpeel')
  have hvCi := isCyclicVec_inv hvC hCu
  -- charpoly
  obtain ⟨hI0, hId⟩ := ut_inv hC0 hCu
  have hcp : B.charpoly = (C⁻¹).charpoly := by
    rw [charpoly_lower B hB0, charpoly_upper (C⁻¹) hI0]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hBd, hId, hCd, inv_inv]
  obtain ⟨P, hP⟩ := exists_conj_of_cyclic B (C⁻¹) vB vC hvB hvCi hcp
  have hCi_det : (C⁻¹).det = 1 := by rw [Matrix.det_nonsing_inv, hdetC]; simp
  let Dsl : Matrix.SpecialLinearGroup (Fin (k+2)) K := ⟨C⁻¹, hCi_det⟩
  have hAD : ((A * Dsl : Matrix.SpecialLinearGroup (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K) = B := by
    rw [Matrix.SpecialLinearGroup.coe_mul, hA, ← hBC, Matrix.mul_assoc]
    show B * (C * C⁻¹) = B
    rw [Matrix.mul_nonsing_inv _ hCu, Matrix.mul_one]
  have hP' : ((P⁻¹ : Matrix.GeneralLinearGroup (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K) *
      (Dsl : Matrix (Fin (k+2)) (Fin (k+2)) K) =
      ((A * Dsl : Matrix.SpecialLinearGroup (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K) *
        ((P⁻¹ : Matrix.GeneralLinearGroup (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K) := by
    rw [hAD]
    have h3 : (P : Matrix (Fin (k+2)) (Fin (k+2)) K) *
        ((P⁻¹ : Matrix.GeneralLinearGroup (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K) = 1 := by
      rw [← Units.val_mul]; simp
    have h4 : ((P⁻¹ : Matrix.GeneralLinearGroup (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K) *
        (P : Matrix (Fin (k+2)) (Fin (k+2)) K) = 1 := by
      rw [← Units.val_mul]; simp
    show ((P⁻¹ : Matrix.GeneralLinearGroup (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K) * C⁻¹ =
      B * ((P⁻¹ : Matrix.GeneralLinearGroup (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K)
    rw [hP]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, h4, Matrix.one_mul]
  obtain ⟨S, hS⟩ := exists_sl_conj_of_gl_conj A Dsl P⁻¹ hP' (fun c =>
    ut_centralizer_det hμ h1 h2 (C⁻¹) hI0 (fun i => by rw [hId, hCd, inv_inv]) c)
  exact ⟨S, Dsl, hS⟩


theorem conj_cancel {n : ℕ} {K : Type} [Field K] (Pm Pi M : Matrix (Fin n) (Fin n) K) (h3 : Pm * Pi = 1)
    (h5 : Pi * Pm = 1) : Pi * (Pm * M * Pi) * Pm = M := by
  calc Pi * (Pm * M * Pi) * Pm = (Pi * Pm) * M * (Pi * Pm) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [h5]; simp

/-- conjugation by a `GL` element as an endomorphism of `SL` -/
@[expose] def conjSLGlue {n : ℕ} {K : Type} [Field K] (Q : Matrix.GeneralLinearGroup (Fin n) K) :
    Matrix.SpecialLinearGroup (Fin n) K →* Matrix.SpecialLinearGroup (Fin n) K :=
  MonoidHom.mk' (fun g => ⟨(Q : Matrix (Fin n) (Fin n) K) * g *
      ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K), by
    rw [Matrix.det_mul, Matrix.det_mul, g.2, mul_one, ← Matrix.det_mul]
    have : (Q : Matrix (Fin n) (Fin n) K) *
        ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 := by
      rw [← Units.val_mul]; simp
    rw [this]; simp⟩) (by
    intro g h
    apply Subtype.ext
    have h4 : ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *
        (Q : Matrix (Fin n) (Fin n) K) = 1 := by
      rw [← Units.val_mul]; simp
    show (Q : Matrix (Fin n) (Fin n) K) * ((g : Matrix (Fin n) (Fin n) K) * h) *
        ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      (Q : Matrix (Fin n) (Fin n) K) * g * ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *
        ((Q : Matrix (Fin n) (Fin n) K) * h * ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K))
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (((Q⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)), h4,
      Matrix.one_mul])

theorem coe_conjSLGlue {n : ℕ} {K : Type} [Field K] (Q : Matrix.GeneralLinearGroup (Fin n) K)
    (g : Matrix.SpecialLinearGroup (Fin n) K) :
    ((conjSLGlue Q g : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      (Q : Matrix (Fin n) (Fin n) K) * g *
        ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) := rfl

theorem glue_ge4' (n : ℕ) (hn : 3 ≤ n) (K : Type) [Field K] [Finite K] (h4 : 4 ≤ Nat.card K)
    (A : Matrix.SpecialLinearGroup (Fin n) K)
    (P : Matrix.GeneralLinearGroup (Fin n) K) (L U : Matrix (Fin n) (Fin n) K)
    (hL : RegUnitLower L) (hU : RegUnitUpper U)
    (hA : (A : Matrix (Fin n) (Fin n) K) =
        (P : Matrix (Fin n) (Fin n) K) * (L * U) *
          ((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)) :
    ∃ x y : Matrix.SpecialLinearGroup (Fin n) K, A = x * y * x⁻¹ * y⁻¹ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨μ, hμ, h1, h2⟩ := exists_mu K h4
  have h3 : (P : Matrix (Fin (k+2)) (Fin (k+2)) K) *
      ((P⁻¹ : Matrix.GeneralLinearGroup (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K) = 1 := by
    rw [← Units.val_mul]; simp
  have h5 : ((P⁻¹ : Matrix.GeneralLinearGroup (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K) *
      (P : Matrix (Fin (k+2)) (Fin (k+2)) K) = 1 := by
    rw [← Units.val_mul]; simp
  have hA0 : ((conjSLGlue P⁻¹ A : Matrix.SpecialLinearGroup (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K) = L * U := by
    rw [coe_conjSLGlue, hA, inv_inv]
    exact conj_cancel _ _ _ h3 h5
  obtain ⟨x, y, hxy⟩ := glue_core k K hμ h1 h2 L U hL hU (conjSLGlue P⁻¹ A) hA0
  refine ⟨conjSLGlue P x, conjSLGlue P y, ?_⟩
  have : A = conjSLGlue P (conjSLGlue P⁻¹ A) := by
    apply Subtype.ext
    rw [coe_conjSLGlue, coe_conjSLGlue, inv_inv]
    exact (conj_cancel _ _ _ h5 h3).symm
  rw [this, hxy]
  simp [map_mul, map_inv]

end CFSG.LeanEval.Ore
