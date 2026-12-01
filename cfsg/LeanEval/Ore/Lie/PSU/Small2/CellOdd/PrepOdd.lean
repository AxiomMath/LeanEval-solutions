module

public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.MakeCWeyl
public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.Phi
public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.ReduceOdd

/-!
# Preparatory `radUO` move for Levi-type elements (piece P; owner 545075cb)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} {m : ℕ}

theorem prep_struct (hσ : ∀ x, σ (σ x) = x) (g : GL (Fin (m + 1 + m)) K) (hg : g ∈ SUn σ (m + 1 + m))
    (hC0 : toBlocks₂₁ (rrO K m g.val) = 0) :
    ∃ (A11 : Matrix (Fin m) (Fin m) K) (a12 : Matrix (Fin m) (Fin 1) K) (d : K)
      (B1 : Matrix (Fin m) (Fin m) K) (B2 : Matrix (Fin 1) (Fin m) K) (D : Matrix (Fin m) (Fin m) K),
      rrO K m g.val = fromBlocks (fromBlocks A11 a12 0 (sc d)) (fromRows B1 B2) 0 D ∧
      d * σ d = 1 ∧ adjM σ a12 * (Jm K m * D) + σ d • B2 = 0 := by
  obtain ⟨A', Bp, C, D, hgb⟩ : ∃ A' Bp C D, rrO K m g.val = fromBlocks A' Bp C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  have hC : C = 0 := by
    have := hC0; rw [hgb, toBlocks_fromBlocks₂₁] at this; exact this
  subst hC
  have hh := (memO_Un_iff g).1 hg.1
  rw [hgb] at hh
  obtain ⟨A11, a12, d, B1, B2, rfl, rfl, hd, -, h5⟩ := g_struct hσ A' Bp D hh
  exact ⟨A11, a12, d, B1, B2, D, hgb, hd, h5⟩

/-- the column unit vector -/
@[expose] def colE (j : Fin m) : Matrix (Fin m) (Fin 1) K := Matrix.of fun i _ => if i = j then 1 else 0

theorem Jm_cancel {n : Type} (M : Matrix (Fin m) n K) (h : Jm K m * M = 0) : M = 0 := by
  have := congrArg (fun N => Jm K m * N) h
  simpa [← Matrix.mul_assoc, Jm_mul_Jm] using this

theorem Jm_cancel' (M : Matrix (Fin m) (Fin m) K) (h : M * Jm K m = 0) : M = 0 := by
  have := congrArg (fun N => N * Jm K m) h
  simpa [Matrix.mul_assoc, Jm_mul_Jm] using this

theorem weyl_ne {A11 : Matrix (Fin m) (Fin m) K} {a12 : Matrix (Fin m) (Fin 1) K} {d : K}
    {B1 : Matrix (Fin m) (Fin m) K} {B2 : Matrix (Fin 1) (Fin m) K} {D : Matrix (Fin m) (Fin m) K}
    {ε ε' : K} (hε' : ε' ≠ 0) (h : ¬ (B1 = 0 ∧ a12 = 0)) :
    toBlocks₂₁ (sB m ε * fromBlocks (fromBlocks A11 a12 0 (sc d)) (fromRows B1 B2) 0 D * sB m ε')
      ≠ 0 := by
  rw [(weyl_conj_blocks ε ε' A11 a12 0 (sc d) B1 B2 D).2]
  intro h0
  have h0' : (fromCols (Jm K m * B1 * Jm K m) (ε' • (Jm K m * a12)) : Matrix (Fin m) (Fin m ⊕ Fin 1) K)
      = fromCols 0 0 := by rw [h0]; ext i (j | j) <;> simp
  obtain ⟨e1, e2⟩ := fromCols_inj h0'
  apply h
  constructor
  · exact Jm_cancel _ (Jm_cancel' _ e1)
  · have e2' : Jm K m * a12 = 0 := (smul_eq_zero.1 e2).resolve_left hε'
    exact Jm_cancel _ e2'


theorem prep_move (hσ : ∀ x, σ (σ x) = x) (u : Matrix (Fin m) (Fin 1) K)
    (X1 : Matrix (Fin m) (Fin m) K) (X2 : Matrix (Fin 1) (Fin m) K)
    (hX2 : X2 = -(adjM σ u * Jm K m))
    (hX1 : Jm K m * X1 + adjM σ (Jm K m * X1) + (Jm K m * u) * adjM σ (Jm K m * u) = 0)
    (g : GL (Fin (m + 1 + m)) K) (A11 : Matrix (Fin m) (Fin m) K) (a12 : Matrix (Fin m) (Fin 1) K)
    (d : K) (B1 : Matrix (Fin m) (Fin m) K) (B2 : Matrix (Fin 1) (Fin m) K)
    (D : Matrix (Fin m) (Fin m) K)
    (hgeq : rrO K m g.val = fromBlocks (fromBlocks A11 a12 0 (sc d)) (fromRows B1 B2) 0 D)
    (ε ε' : K) :
    ∃ c0 ∈ radUO σ m, toBlocks₂₁ (rrO K m ((c0 * g * c0⁻¹ : GL (Fin (m + 1 + m)) K) :
        Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K)) = 0 ∧
      toBlocks₂₁ (sB m ε * rrO K m ((c0 * g * c0⁻¹ : GL (Fin (m + 1 + m)) K) :
        Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) * sB m ε') =
      fromCols (Jm K m * (A11 * (-X1 + u * X2) - (a12 + d • u) * X2 + B1 + u * B2 + X1 * D) *
        Jm K m) (ε' • (Jm K m * (a12 + d • u - A11 * u))) := by
  obtain ⟨c0, hc0, h1, h2⟩ := exists_radUO hσ u X1 X2 hX2 hX1
  have hrr : rrO K m ((c0 * g * c0⁻¹ : GL (Fin (m + 1 + m)) K) :
      Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) =
      fromBlocks (fromBlocks A11 (a12 + d • u - A11 * u) 0 (sc d))
        (fromRows (A11 * (-X1 + u * X2) - (a12 + d • u) * X2 + B1 + u * B2 + X1 * D)
          (-(d • X2) + B2 + X2 * D)) 0 D := by
    rw [Units.val_mul, Units.val_mul, map_mul, map_mul, h1, h2, hgeq]
    exact conj_upB_blocks u X1 X2 A11 a12 d B1 B2 D
  refine ⟨c0, hc0, ?_, ?_⟩
  · rw [hrr, toBlocks_fromBlocks₂₁]
  · rw [hrr]
    exact (weyl_conj_blocks ε ε' A11 (a12 + d • u - A11 * u) 0 (sc d) _ _ D).2

theorem uPar_colE (j : Fin m) : uPar (Jm K m * colE j) (1 : K) = colE j := by
  rw [uPar, one_smul]
  exact (Matrix.mul_assoc (Jm K m) (Jm K m) (colE j)).symm.trans (by rw [Jm_mul_Jm, Matrix.one_mul])

theorem prep_case_a (hσ : ∀ x, σ (σ x) = x) (hne : ∃ x, σ x ≠ x)
    (g : GL (Fin (m + 1 + m)) K) (A11 : Matrix (Fin m) (Fin m) K) (d : K)
    (D : Matrix (Fin m) (Fin m) K)
    (hgeq : rrO K m g.val = fromBlocks (fromBlocks A11 0 0 (sc d)) (fromRows 0 0) 0 D)
    (hA : A11 ≠ d • 1) (ε ε' : K) (hε' : ε' ≠ 0) :
    ∃ c0 ∈ radUO σ m, toBlocks₂₁ (rrO K m ((c0 * g * c0⁻¹ : GL (Fin (m + 1 + m)) K) :
        Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K)) = 0 ∧
      toBlocks₂₁ (sB m ε * rrO K m ((c0 * g * c0⁻¹ : GL (Fin (m + 1 + m)) K) :
        Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) * sB m ε') ≠ 0 := by
  obtain ⟨i, j, hij⟩ : ∃ i j, A11 i j ≠ (d • (1 : Matrix (Fin m) (Fin m) K)) i j := by
    by_contra h
    push Not at h
    exact hA (by ext i j; exact h i j)
  obtain ⟨a, ha⟩ := exists_trace_one hσ hne
  have hc1 : (-a) + σ (-a) = 1 * σ 1 := by
    rw [map_neg, map_one, mul_one]; linear_combination -ha
  obtain ⟨c0, hc0, h1, h2⟩ := prep_move hσ (uPar (Jm K m * colE j) (1 : K))
    (X1Par σ (Jm K m * colE j) 1 (-a)) (X2Par σ (Jm K m * colE j) 1) rfl
    (hX1_par hσ (Jm K m * colE j) 1 (-a) hc1) g A11 0 d 0 0 D hgeq ε ε'
  refine ⟨c0, hc0, h1, ?_⟩
  rw [h2]
  intro h0
  have h0' := fromCols_inj (h0.trans (show (0 : Matrix (Fin m) (Fin m ⊕ Fin 1) K) = fromCols 0 0 by
    ext i (j | j) <;> simp))
  have e2 := h0'.2
  have e3 : Jm K m * (0 + d • uPar (Jm K m * colE j) (1 : K) - A11 * uPar (Jm K m * colE j) 1) = 0 :=
    (smul_eq_zero.1 e2).resolve_left hε'
  have e4 := Jm_cancel _ e3
  rw [uPar_colE] at e4
  have e5 := congrFun (congrFun e4 i) 0
  apply hij
  simp [colE, Matrix.mul_apply, Matrix.one_apply, Matrix.smul_apply] at e5 ⊢
  linear_combination -e5

theorem uPar_zero (p : Matrix (Fin m) (Fin 1) K) : uPar p (0 : K) = 0 := by simp [uPar]

theorem X2Par_zero (p : Matrix (Fin m) (Fin 1) K) : X2Par σ p (0 : K) = 0 := by
  rw [X2Par_eq]; simp

theorem JX1Par (p : Matrix (Fin m) (Fin 1) K) (c1 : K) :
    Jm K m * X1Par σ p 0 c1 = c1 • (p * adjM σ p) := by
  rw [X1Par, ← Matrix.mul_assoc, Jm_mul_Jm, Matrix.one_mul]
  simp

theorem prep_case_b (hσ : ∀ x, σ (σ x) = x) (hne : ∃ x, σ x ≠ x)
    (g : GL (Fin (m + 1 + m)) K) (d : K) (D : Matrix (Fin m) (Fin m) K)
    (hgeq : rrO K m g.val = fromBlocks (fromBlocks (d • 1) 0 0 (sc d)) (fromRows 0 0) 0 D)
    (hD : D ≠ d • 1) (ε ε' : K) (hε' : ε' ≠ 0) :
    ∃ c0 ∈ radUO σ m, toBlocks₂₁ (rrO K m ((c0 * g * c0⁻¹ : GL (Fin (m + 1 + m)) K) :
        Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K)) = 0 ∧
      toBlocks₂₁ (sB m ε * rrO K m ((c0 * g * c0⁻¹ : GL (Fin (m + 1 + m)) K) :
        Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) * sB m ε') ≠ 0 := by
  obtain ⟨i, k, hik⟩ : ∃ i k, D i k ≠ (d • (1 : Matrix (Fin m) (Fin m) K)) i k := by
    by_contra h
    push Not at h
    exact hD (by ext i j; exact h i j)
  obtain ⟨c1, hc1ne, hc1σ⟩ := exists_skew_const hσ hne
  have hc1 : c1 + σ c1 = 0 * σ 0 := by rw [hc1σ]; simp
  obtain ⟨c0, hc0, h1, h2⟩ := prep_move hσ (uPar (colE i) (0 : K))
    (X1Par σ (colE i) 0 c1) (X2Par σ (colE i) 0) rfl (hX1_par hσ (colE i) 0 c1 hc1) g (d • 1) 0 d 0 0 D
    hgeq ε ε'
  refine ⟨c0, hc0, h1, ?_⟩
  rw [h2]
  intro h0
  have h0' := fromCols_inj (h0.trans (show (0 : Matrix (Fin m) (Fin m ⊕ Fin 1) K) = fromCols 0 0 by
    ext i (j | j) <;> simp))
  have e1 := h0'.1
  rw [uPar_zero, X2Par_zero] at e1
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, smul_zero, sub_zero] at e1
  have e2 := Jm_cancel _ (Jm_cancel' _ e1)
  have e4 := congrArg (fun N => Jm K m * N) e2
  simp only [Matrix.mul_add, Matrix.mul_zero, Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul] at e4
  simp only [← Matrix.mul_assoc, Jm_mul_Jm, Matrix.one_mul, JX1Par] at e4
  have e5 := congrFun (congrFun e4 i) k
  apply hik
  simp [colE, adjM, Matrix.mul_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.sub_apply] at e5 ⊢
  by_cases h : i = k
  · subst h
    simp at e5 ⊢
    have h3 : c1 * (D i i - d) = 0 := by linear_combination e5
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hc1ne)
  · have h' : ¬ k = i := fun h2 => h h2.symm
    simp [h, h'] at e5 ⊢
    exact e5.resolve_left hc1ne

/-- If `g ∈ SUn` is nonscalar with `C(g) = 0` and invertible corner, some `radUO`-conjugate keeps `C = 0`
and has nonvanishing Weyl-conjugate lower-left block (i.e. `(B₁, a₁₂) ≠ 0`). -/
theorem prep_exists (hσ : ∀ x, σ (σ x) = x) (hne : ∃ x, σ x ≠ x) (hm : 2 ≤ m)
    (g : GL (Fin (m + 1 + m)) K) (hg : g ∈ SUn σ (m + 1 + m))
    (hnc : ∀ a : K, (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) ≠ a • 1)
    (hD : IsUnit (toBlocks₂₂ (rrO K m g.val)))
    (hC0 : toBlocks₂₁ (rrO K m g.val) = 0) (ε ε' : K) (hε' : ε' ≠ 0) :
    ∃ c0 ∈ radUO σ m, toBlocks₂₁ (rrO K m ((c0 * g * c0⁻¹ : GL (Fin (m + 1 + m)) K) :
        Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K)) = 0 ∧
      toBlocks₂₁ (sB m ε * rrO K m ((c0 * g * c0⁻¹ : GL (Fin (m + 1 + m)) K) :
        Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) * sB m ε') ≠ 0 := by
  obtain ⟨A11, a12, d, B1, B2, D, hgeq, hd, h5⟩ := prep_struct hσ g hg hC0
  by_cases hB : B1 = 0 ∧ a12 = 0
  · obtain ⟨hB1, ha12⟩ := hB
    have hσd : σ d ≠ 0 := right_ne_zero_of_mul (a := d) (by rw [hd]; exact one_ne_zero)
    have hB2 : B2 = 0 := by
      rw [ha12, adjM_zero, Matrix.zero_mul, zero_add] at h5
      exact (smul_eq_zero.1 h5).resolve_left hσd
    subst hB1 hB2 ha12
    by_cases hA : A11 = d • 1
    · subst hA
      have hD' : D ≠ d • 1 := by
        intro hDD
        apply hnc d
        apply (rrO K m).injective
        have hfr : (fromRows (0 : Matrix (Fin m) (Fin m) K) (0 : Matrix (Fin 1) (Fin m) K)) = 0 := by
          ext (i | i) j <;> simp
        rw [hgeq, hDD, map_smul, map_one, hfr]
        ext ((i | i) | i) ((j | j) | j) <;> simp [fromBlocks, Matrix.one_apply, sc]
      exact prep_case_b hσ hne g d D hgeq hD' ε ε' hε'
    · exact prep_case_a hσ hne g A11 d D hgeq hA ε ε' hε'
  · refine ⟨1, (radUO σ m).one_mem, ?_, ?_⟩
    · rw [one_mul, inv_one, mul_one, hgeq, toBlocks_fromBlocks₂₁]
    · rw [one_mul, inv_one, mul_one, hgeq]
      exact weyl_ne hε' hB

end CFSG.LeanEval.Ore.SUn.Cell
