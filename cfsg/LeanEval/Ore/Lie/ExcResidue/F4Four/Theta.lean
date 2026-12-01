module

public import LeanEval.Ore.Lie.ExcResidue.F4Four.LeviHomK

/-!
# F4(4), piece (d): the action `θ` of the inverter on `Amb = GL₃(K) × GL₂(K)`

`θ(A, B) = (W A⁻ᵀ W, B · (det B)² · I)` with `W` the antidiagonal permutation matrix.  It restricts to
an endomorphism of `LSub w` when `w³ = 1`: `θ(incG1 P) = incG1 (flip P.1, P.2)` and
`θ(zD) = incG1 g₁ · zD⁻¹`, `g₁ = (diag(w,1,w⁻¹), diag(w⁻¹,w))`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.F4Four

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore
  CFSG.LeanEval.Ore.ExcSmall CFSG.LeanEval.Ore.ExcResidue.Q2Bit CFSG.LeanEval.Ore.ExcResidue.F4Three

open scoped Matrix

variable {K : Type} [Field K]

/-- the antidiagonal permutation matrix -/
@[expose] def Wm : Matrix (Fin 3) (Fin 3) K := !![0, 0, 1; 0, 1, 0; 1, 0, 0]

theorem Wm_mul : (Wm : Matrix (Fin 3) (Fin 3) K) * Wm = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Wm, Matrix.mul_apply, Fin.sum_univ_three]

theorem Wm_transpose : (Wm : Matrix (Fin 3) (Fin 3) K)ᵀ = Wm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Wm]

/-- graph automorphism of `GL₃`: `A ↦ W A⁻ᵀ W` -/
@[expose] def phi1 (g : GL (Fin 3) K) : GL (Fin 3) K :=
  ⟨Wm * ((g⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)ᵀ * Wm,
    Wm * (g : Matrix (Fin 3) (Fin 3) K)ᵀ * Wm, by
      have h : ((g⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)ᵀ * (g : Matrix (Fin 3) (Fin 3) K)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel]; simp
      calc Wm * ((g⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)ᵀ * Wm *
            (Wm * (g : Matrix (Fin 3) (Fin 3) K)ᵀ * Wm)
          = Wm * (((g⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)ᵀ * (Wm * Wm) *
              (g : Matrix (Fin 3) (Fin 3) K)ᵀ) * Wm := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Wm_mul, Matrix.mul_one, h, Matrix.mul_one, Wm_mul], by
      have h : (g : Matrix (Fin 3) (Fin 3) K)ᵀ * ((g⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel]; simp
      calc Wm * (g : Matrix (Fin 3) (Fin 3) K)ᵀ * Wm *
            (Wm * ((g⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)ᵀ * Wm)
          = Wm * ((g : Matrix (Fin 3) (Fin 3) K)ᵀ * (Wm * Wm) *
              ((g⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)ᵀ) * Wm := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Wm_mul, Matrix.mul_one, h, Matrix.mul_one, Wm_mul]⟩

theorem phi1_coe (g : GL (Fin 3) K) : ((phi1 g : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) =
    Wm * ((g⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)ᵀ * Wm := rfl

theorem Wm_conj_mul (X Y : Matrix (Fin 3) (Fin 3) K) :
    Wm * (X * Y) * Wm = (Wm * X * Wm) * (Wm * Y * Wm) := by
  calc Wm * (X * Y) * Wm = Wm * X * (Wm * Wm) * Y * Wm := by
        rw [Wm_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (Wm * X * Wm) * (Wm * Y * Wm) := by simp only [Matrix.mul_assoc]

@[expose] def phi1Hom : GL (Fin 3) K →* GL (Fin 3) K := MonoidHom.mk' phi1 (by
  intro g h
  refine Units.ext ?_
  rw [phi1_coe, Units.val_mul, phi1_coe, phi1_coe, mul_inv_rev, Units.val_mul, Matrix.transpose_mul]
  exact Wm_conj_mul _ _)

/-- scalar matrices as units of `GL₂` -/
@[expose] def scalGL (u : Kˣ) : GL (Fin 2) K :=
  Units.map (algebraMap K (Matrix (Fin 2) (Fin 2) K)).toMonoidHom u

theorem scalGL_coe (u : Kˣ) : ((scalGL u : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
    algebraMap K (Matrix (Fin 2) (Fin 2) K) (u : K) := rfl

theorem scalGL_comm (u : Kˣ) (B : GL (Fin 2) K) : scalGL u * B = B * scalGL u := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, scalGL_coe]
  exact (Algebra.commutes _ _)

theorem scalGL_mul (u v : Kˣ) : scalGL (u * v) = scalGL u * scalGL v := map_mul _ _ _

/-- `B ↦ B · (det B)² · I` on `GL₂` -/
@[expose] def phi2Hom : GL (Fin 2) K →* GL (Fin 2) K := MonoidHom.mk'
  (fun B => B * scalGL ((Matrix.GeneralLinearGroup.det B) ^ 2)) (by
    intro B C
    rw [map_mul, mul_pow, scalGL_mul]
    calc B * C * (scalGL (Matrix.GeneralLinearGroup.det B ^ 2) * scalGL (Matrix.GeneralLinearGroup.det C ^ 2))
        = B * (C * scalGL (Matrix.GeneralLinearGroup.det B ^ 2)) *
            scalGL (Matrix.GeneralLinearGroup.det C ^ 2) := by group
      _ = B * (scalGL (Matrix.GeneralLinearGroup.det B ^ 2) * C) *
            scalGL (Matrix.GeneralLinearGroup.det C ^ 2) := by rw [scalGL_comm]
      _ = _ := by group)

/-- the action of the inverter on `Amb` -/
@[expose] def theta : Amb K →* Amb K := phi1Hom.prodMap phi2Hom

/-- `A ↦ W A⁻ᵀ W` on `SL₃` -/
@[expose] def flipSL (A : Matrix.SpecialLinearGroup (Fin 3) K) : Matrix.SpecialLinearGroup (Fin 3) K :=
  ⟨Wm * ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)ᵀ * Wm, by
    have hW : (Wm : Matrix (Fin 3) (Fin 3) K).det * (Wm : Matrix (Fin 3) (Fin 3) K).det = 1 := by
      rw [← Matrix.det_mul, Wm_mul, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, (A⁻¹).2, mul_one, hW]⟩

theorem toGL_inv_coe (A : Matrix.SpecialLinearGroup (Fin 3) K) :
    (((Matrix.SpecialLinearGroup.toGL A)⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) =
      ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) := by
  rw [← map_inv]; rfl

theorem phi1_toGL (A : Matrix.SpecialLinearGroup (Fin 3) K) :
    phi1 (Matrix.SpecialLinearGroup.toGL A) = Matrix.SpecialLinearGroup.toGL (flipSL A) := by
  refine Units.ext ?_
  rw [phi1_coe, toGL_inv_coe]; rfl

theorem phi2_toGL (B : Matrix.SpecialLinearGroup (Fin 2) K) :
    phi2Hom (Matrix.SpecialLinearGroup.toGL B) = Matrix.SpecialLinearGroup.toGL B := by
  have hd : Matrix.GeneralLinearGroup.det (Matrix.SpecialLinearGroup.toGL B) = 1 := by
    refine Units.ext ?_
    rw [Matrix.GeneralLinearGroup.val_det_apply]
    simpa using B.2
  show Matrix.SpecialLinearGroup.toGL B * scalGL (Matrix.GeneralLinearGroup.det
    (Matrix.SpecialLinearGroup.toGL B) ^ 2) = _
  rw [hd, one_pow]
  refine Units.ext ?_
  rw [Units.val_mul, scalGL_coe]; simp

theorem theta_incG1 (P : G1 K) : theta (incG1 P) = incG1 (flipSL P.1, P.2) := by
  refine Prod.ext ?_ ?_
  · exact phi1_toGL P.1
  · exact phi2_toGL P.2

section zpart

variable (w : Kˣ)

@[expose] def diag3 : Matrix.SpecialLinearGroup (Fin 3) K :=
  ⟨Matrix.diagonal ![(w : K), 1, ((w⁻¹ : Kˣ) : K)], by
    simp [Matrix.det_diagonal, Fin.prod_univ_succ]⟩

@[expose] def diag2 : Matrix.SpecialLinearGroup (Fin 2) K :=
  ⟨Matrix.diagonal ![((w⁻¹ : Kˣ) : K), (w : K)], by
    simp [Matrix.det_diagonal, Fin.prod_univ_succ]⟩

/-- `g₁ = (diag(w,1,w⁻¹), diag(w⁻¹,w))` -/
@[expose] def g1 : G1 K := (diag3 w, diag2 w)

theorem det_zD2 : Matrix.GeneralLinearGroup.det (zD w).2 = (w⁻¹ : Kˣ) := by
  refine Units.ext ?_
  rw [Matrix.GeneralLinearGroup.val_det_apply, zD2_val]
  simp [Matrix.det_diagonal, Fin.prod_univ_succ]

theorem theta_zD (hw3 : w ^ 3 = 1) : theta (zD w) = incG1 (g1 w) * zD w ^ 2 := by
  have hinv : w⁻¹ = w ^ 2 := by
    rw [inv_eq_iff_mul_eq_one, ← pow_succ']; exact hw3
  have e1 : (w : K) * ((w⁻¹ : Kˣ) : K) = 1 := by
    rw [← Units.val_mul]; simp
  have e2 : ((w⁻¹ : Kˣ) : K) ^ 2 = (w : K) := by
    have : (w⁻¹ : Kˣ) ^ 2 = w := by
      rw [hinv, ← pow_mul]
      calc w ^ (2 * 2) = w ^ 3 * w := by rw [← pow_succ]
        _ = w := by rw [hw3, one_mul]
    rw [← Units.val_pow_eq_pow_val, this]
  have hw0 : (w : K) ≠ 0 := w.ne_zero
  have e3 : (w : K) ^ 3 = 1 := by rw [← Units.val_pow_eq_pow_val, hw3]; simp
  refine Prod.ext ?_ ?_
  · refine Units.ext ?_
    show ((phi1 (zD w).1 : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) = _
    rw [phi1_coe, zD1_inv_val, Matrix.diagonal_transpose, Prod.fst_mul, Units.val_mul, zD_pow_fst_val]
    show _ = (diag3 w : Matrix (Fin 3) (Fin 3) K) * _
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Wm, diag3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply, Matrix.vecMul_diagonal, e1, e2] <;>
      (field_simp <;> first | linear_combination e3 | linear_combination -e3 | skip)
  · refine Units.ext ?_
    show ((((zD w).2 * scalGL (Matrix.GeneralLinearGroup.det (zD w).2 ^ 2)) : GL (Fin 2) K) :
      Matrix (Fin 2) (Fin 2) K) = _
    rw [det_zD2, Prod.snd_mul, Units.val_mul, Units.val_mul, scalGL_coe, zD2_val, zD_pow_snd_val]
    show _ = (diag2 w : Matrix (Fin 2) (Fin 2) K) * _
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [diag2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, e1, e2, Matrix.algebraMap_eq_diagonal, pow_two] <;>
      (field_simp <;> first | linear_combination e3 | linear_combination -e3 | skip)

theorem theta_mem (hw3 : w ^ 3 = 1) (c : Amb K) (hc : c ∈ LSub w) : theta c ∈ LSub w := by
  have hz : zD w ∈ LSub w := Subgroup.subset_closure (Or.inr rfl)
  have hG : ∀ P : G1 K, incG1 P ∈ LSub w := fun P => Subgroup.subset_closure (Or.inl ⟨P, rfl⟩)
  have : LSub w ≤ (LSub w).comap (theta (K := K)) := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ (⟨P, rfl⟩ | h)
    · show theta (incG1 P) ∈ LSub w
      rw [theta_incG1]; exact hG _
    · rw [Set.mem_singleton_iff.1 h]
      show theta (zD w) ∈ LSub w
      rw [theta_zD w hw3]
      exact mul_mem (hG _) (pow_mem hz 2)
  exact this hc

end zpart

end CFSG.LeanEval.Ore.ExcResidue.F4Four
