module

public import LeanEval.Ore.Lie.GLFactor.Eigen
public import LeanEval.Ore.Lie.POmegaOdd.LeviDecomp

/-!
# `GLF.weak_factor` for `P = L·U` when `K` has enough distinct admissible eigenvalues (split case)
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {n : ℕ} {K : Type} [Field K] [Finite K]

theorem det_sub_lower (M : Matrix (Fin n) (Fin n) K) (hM : ∀ i j : Fin n, i < j → M i j = 0) (c : K) :
    (M - c • (1 : Matrix (Fin n) (Fin n) K)).det = ∏ j, (M j j - c) := by
  rw [Matrix.det_of_lowerTriangular]
  · simp
  · intro i j hij
    have : i < j := hij
    simp [Matrix.one_apply, hM i j this, this.ne]

theorem det_sub_upper (M : Matrix (Fin n) (Fin n) K) (hM : ∀ i j : Fin n, j < i → M i j = 0) (c : K) :
    (M - c • (1 : Matrix (Fin n) (Fin n) K)).det = ∏ j, (M j j - c) := by
  rw [Matrix.det_of_upperTriangular]
  · simp
  · intro i j hij
    have : j < i := hij
    simp [Matrix.one_apply, hM i j this, this.ne']

/-- diagonal element of `GL` -/
@[expose] noncomputable def dg (d : Fin n → K) (hd : ∀ i, d i ≠ 0) : GL (Fin n) K :=
  Matrix.GeneralLinearGroup.mk'' (diagonal d) (by
    rw [Matrix.det_diagonal]; exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => hd i))

theorem dg_val (d : Fin n → K) (hd : ∀ i, d i ≠ 0) :
    ((dg d hd : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = diagonal d := rfl

theorem split_factor (hn : 0 < n) (d : Fin n → K) (hd0 : ∀ i, d i ≠ 0) (hdi : Function.Injective d)
    (hd1 : ∀ i, d i ≠ 1) (hdd : ∀ i j, i ≠ j → d i * d j ≠ 1) (hsq : IsSquare (∏ i, d i))
    {L U : GL (Fin n) K} (hL : L ∈ LTn n K) (hU : U ∈ UTn n K) :
    ∃ s g₀ : GL (Fin n) K, WeakReg (s : Matrix (Fin n) (Fin n) K) ∧
      WeakReg ((g₀ * s * g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) ∧
      IsSquare ((s : Matrix (Fin n) (Fin n) K).det) ∧ IsSquare ((g₀ : Matrix (Fin n) (Fin n) K).det) ∧
      L * U = s * (g₀ * s * g₀⁻¹)⁻¹ := by
  set Dg : GL (Fin n) K := dg d hd0 with hDg
  have hUi : U⁻¹ ∈ UTn n K := Subgroup.inv_mem _ hU
  set s : GL (Fin n) K := L * Dg with hsdef
  set s' : GL (Fin n) K := U⁻¹ * Dg with hs'def
  have hsv : ∀ i j, (s : Matrix (Fin n) (Fin n) K) i j = (L : Matrix (Fin n) (Fin n) K) i j * d j := by
    intro i j
    simp only [hsdef, Units.val_mul, hDg, dg_val, Matrix.mul_diagonal]
  have hs'v : ∀ i j, (s' : Matrix (Fin n) (Fin n) K) i j = ((U⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j * d j := by
    intro i j
    simp only [hs'def, Units.val_mul, hDg, dg_val, Matrix.mul_diagonal]
  have hsl : ∀ i j : Fin n, i < j → (s : Matrix (Fin n) (Fin n) K) i j = 0 := by
    intro i j hij
    rw [hsv, hL.2 i j (by simpa using hij), zero_mul]
  have hs'u : ∀ i j : Fin n, j < i → (s' : Matrix (Fin n) (Fin n) K) i j = 0 := by
    intro i j hij
    rw [hs'v, hUi.2 i j (by simpa using hij), zero_mul]
  have hsd : ∀ i, (s : Matrix (Fin n) (Fin n) K) i i = d i := fun i => by rw [hsv, hL.1 i, one_mul]
  have hs'd : ∀ i, (s' : Matrix (Fin n) (Fin n) K) i i = d i := fun i => by rw [hs'v, hUi.1 i, one_mul]
  obtain ⟨P, hP⟩ := exists_eigbasis (s : Matrix (Fin n) (Fin n) K) d hdi (fun i => by
    rw [det_sub_lower _ hsl]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hsd]; exact sub_self _))
  obtain ⟨P', hP'⟩ := exists_eigbasis (s' : Matrix (Fin n) (Fin n) K) d hdi (fun i => by
    rw [det_sub_upper _ hs'u]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hs'd]; exact sub_self _))
  have hPg : s * P = P * Dg := Units.ext (by simpa [hDg, dg_val] using hP)
  have hP'g : s' * P' = P' * Dg := Units.ext (by simpa [hDg, dg_val] using hP')
  have hPdet : (P : Matrix (Fin n) (Fin n) K).det ≠ 0 :=
    isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 P.isUnit)
  have hP'det : (P' : Matrix (Fin n) (Fin n) K).det ≠ 0 :=
    isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 P'.isUnit)
  set i0 : Fin n := ⟨0, hn⟩ with hi0
  set c0 : K := (P : Matrix (Fin n) (Fin n) K).det / (P' : Matrix (Fin n) (Fin n) K).det with hc0
  have hc0ne : c0 ≠ 0 := div_ne_zero hPdet hP'det
  set cf : Fin n → K := Function.update 1 i0 c0 with hcf
  have hcf0 : ∀ i, cf i ≠ 0 := by
    intro i; by_cases h : i = i0 <;> simp [hcf, Function.update, h, hc0ne]
  set Dc : GL (Fin n) K := dg cf hcf0 with hDc
  have hcomm : Dc * Dg = Dg * Dc := Units.ext (by
    simp only [hDc, hDg, Units.val_mul, dg_val, Matrix.diagonal_mul_diagonal, mul_comm])
  set g₀ : GL (Fin n) K := P' * Dc * P⁻¹ with hg₀
  have e1 : P⁻¹ * s * P = Dg := by rw [mul_assoc, hPg, inv_mul_cancel_left]
  have e2 : g₀ * s * g₀⁻¹ = s' := by
    calc g₀ * s * g₀⁻¹ = P' * Dc * (P⁻¹ * s * P) * Dc⁻¹ * P'⁻¹ := by rw [hg₀]; group
      _ = P' * (Dc * Dg * Dc⁻¹) * P'⁻¹ := by rw [e1]; group
      _ = P' * Dg * P'⁻¹ := by rw [hcomm]; group
      _ = s' := by rw [← hP'g]; group
  refine ⟨s, g₀, weak_of_eigbasis _ d P hP hd1 hdd, ?_, ?_, ?_, ?_⟩
  · rw [e2]; exact weak_of_eigbasis _ d P' hP' hd1 hdd
  · rw [hsdef, Units.val_mul, Matrix.det_mul, hDg, dg_val, Matrix.det_diagonal]
    have hLdet : (L : Matrix (Fin n) (Fin n) K).det = 1 := by
      rw [Matrix.det_of_lowerTriangular]
      · exact Finset.prod_eq_one fun i _ => hL.1 i
      · intro i j hij; exact hL.2 i j (by simpa using hij)
    rw [hLdet, one_mul]; exact hsq
  · have h1 : (P : Matrix (Fin n) (Fin n) K).det * ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    have hdc : (Dc : Matrix (Fin n) (Fin n) K).det = c0 := by
      rw [hDc, dg_val, Matrix.det_diagonal]
      simp [hcf, Function.update_apply, Finset.prod_ite_eq']
    have hc0' : (P' : Matrix (Fin n) (Fin n) K).det * c0 = (P : Matrix (Fin n) (Fin n) K).det := by
      rw [hc0]; field_simp
    have : (g₀ : Matrix (Fin n) (Fin n) K).det = 1 := by
      rw [hg₀, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, hdc, hc0', h1]
    rw [this]; exact ⟨1, by simp⟩
  · rw [e2]
    rw [hsdef, hs'def]; group

end CFSG.LeanEval.Ore