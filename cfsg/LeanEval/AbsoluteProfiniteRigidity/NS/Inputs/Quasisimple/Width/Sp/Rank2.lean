module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Sp.Main
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Sp.Levi

/-!
# `Sp_4(K)`, `|K| ≥ 3`: at most 12 commutators (node `wSp-rank2`)

`g = d(a) u l u`; `d(a) = d(a₀) d(diag(δ,1))`, `a₀ ∈ SL_2` is `e_U e_L e_U` (or `e_L` times that), and
`d(e_U x)`, `d(e_L x)` are single commutators `[d(diag(α,1)), d(e y)]` with `α ≠ 1`.
-/

public section

namespace NikolovSegal.Quasisimple.Width.Sp

open Matrix CFSG.Open

variable {K : Type} [Field K]

/-- `1 + x e₁₂`. -/
@[expose] def eU (x : K) : GL (Fin 2) K :=
  ⟨!![1, x; 0, 1], !![1, -x; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- `1 + x e₂₁`. -/
@[expose] def eL (x : K) : GL (Fin 2) K :=
  ⟨!![1, 0; x, 1], !![1, 0; -x, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- `diag(α, 1)`. -/
@[expose] def hD (α : Kˣ) : GL (Fin 2) K :=
  ⟨!![(α : K), 0; 0, 1], !![((α⁻¹ : Kˣ) : K), 0; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

theorem eU_inv (x : K) : (eU x)⁻¹ = eU (-x) := Units.ext rfl
theorem eL_inv (x : K) : (eL x)⁻¹ = eL (-x) := Units.ext rfl

theorem hD_eU (α : Kˣ) (y : K) : hD α * eU y * (hD α)⁻¹ * (eU y)⁻¹ = eU (((α : K) - 1) * y) := by
  rw [eU_inv]
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hD, eU, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

theorem hD_eL (α : Kˣ) (y : K) :
    hD α * eL y * (hD α)⁻¹ * (eL y)⁻¹ = eL ((((α⁻¹ : Kˣ) : K) - 1) * y) := by
  rw [eL_inv]
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hD, eL, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

theorem exists_unit_ne_one (hK : 3 ≤ Nat.card K) [Finite K] : ∃ α : Kˣ, (α : K) ≠ 1 := by
  by_contra h
  push Not at h
  have : Subsingleton Kˣ := ⟨fun a b => Units.ext (by rw [h a, h b])⟩
  have h1 := Finite.card_le_one_iff_subsingleton.mpr this
  rw [Nat.card_units] at h1
  omega

theorem isCommProd_dSp_eU [Finite K] (hK : 3 ≤ Nat.card K) (x : K) : IsCommProd 1 (dSp (eU x)) := by
  obtain ⟨α, hα⟩ := exists_unit_ne_one hK
  have hne : (α : K) - 1 ≠ 0 := sub_ne_zero.mpr hα
  have : eU x = hD α * eU (x / ((α : K) - 1)) * (hD α)⁻¹ * (eU (x / ((α : K) - 1)))⁻¹ := by
    rw [hD_eU, mul_div_cancel₀ _ hne]
  rw [this, map_mul, map_mul, map_mul, map_inv, map_inv]
  exact isCommProd_one _ _

theorem isCommProd_dSp_eL [Finite K] (hK : 3 ≤ Nat.card K) (x : K) : IsCommProd 1 (dSp (eL x)) := by
  obtain ⟨α, hα⟩ := exists_unit_ne_one hK
  have hne : ((α⁻¹ : Kˣ) : K) - 1 ≠ 0 := by
    intro h
    apply hα
    have : ((α⁻¹ : Kˣ) : K) = 1 := sub_eq_zero.mp h
    have h2 : (α : K) * ((α⁻¹ : Kˣ) : K) = 1 := by simp
    rw [this, mul_one] at h2
    exact h2
  have : eL x = hD α * eL (x / (((α⁻¹ : Kˣ) : K) - 1)) * (hD α)⁻¹ * (eL (x / (((α⁻¹ : Kˣ) : K) - 1)))⁻¹ := by
    rw [hD_eL, mul_div_cancel₀ _ hne]
  rw [this, map_mul, map_mul, map_mul, map_inv, map_inv]
  exact isCommProd_one _ _

theorem sl2_decomp (a0 : GL (Fin 2) K) (hdet : ((a0 : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).det = 1)
    (hc : ((a0 : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0) :
    a0 = eU ((a0 0 0 - 1) / a0 1 0) * eL (a0 1 0) * eU ((a0 1 1 - 1) / a0 1 0) := by
  apply Units.ext
  rw [Matrix.det_fin_two] at hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eU, eL, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> first | ring1 | linear_combination hdet | linear_combination (-1 : K) * hdet

theorem isCommProd_dSp_det1_ne [Finite K] (hK : 3 ≤ Nat.card K) (a0 : GL (Fin 2) K)
    (hdet : ((a0 : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).det = 1)
    (hc : ((a0 : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0) : IsCommProd 3 (dSp a0) := by
  have e : dSp a0 = dSp (eU ((a0 0 0 - 1) / a0 1 0)) * dSp (eL (a0 1 0)) *
      dSp (eU ((a0 1 1 - 1) / a0 1 0)) := by
    rw [← map_mul, ← map_mul, ← sl2_decomp a0 hdet hc]
  rw [e]
  exact ((isCommProd_dSp_eU hK _).mul (isCommProd_dSp_eL hK _)).mul (isCommProd_dSp_eU hK _)

theorem isCommProd_dSp_det1 [Finite K] (hK : 3 ≤ Nat.card K) (a0 : GL (Fin 2) K)
    (hdet : ((a0 : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).det = 1) : IsCommProd 4 (dSp a0) := by
  by_cases hc : ((a0 : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
  · set b : GL (Fin 2) K := eL (-1) * a0 with hb
    have hbdet : ((b : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).det = 1 := by
      rw [hb, Units.val_mul, det_mul, hdet]; simp [eL, Matrix.det_fin_two]
    have hbc : ((b : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0 := by
      have h00 : ((a0 : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0 0 ≠ 0 := by
        intro h0
        rw [Matrix.det_fin_two, h0, hc] at hdet
        simp at hdet
      simp only [hb, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, eL, hc]
      simpa using h00
    have e : dSp a0 = dSp (eL 1) * dSp b := by
      rw [← map_mul, hb, ← mul_assoc]
      congr 1
      apply Units.ext; ext i j
      fin_cases i <;> fin_cases j <;> simp [eL, Matrix.mul_apply, Fin.sum_univ_two]
    rw [e]
    exact (isCommProd_dSp_eL hK 1).mul (isCommProd_dSp_det1_ne hK b hbdet hbc)
  · exact (isCommProd_dSp_det1_ne hK a0 hdet hc).mono (by norm_num)

theorem isCommProd_dSp_two [Finite K] (hK : 3 ≤ Nat.card K) (a : GL (Fin 2) K) :
    IsCommProd 9 (dSp a) := by
  let i0 : Fin 2 := 0
  let δ : Kˣ := Matrix.GeneralLinearGroup.det a
  let t : GL (Fin 2) K := diagGL i0 δ
  have hdett : ((t : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).det = δ := det_diagGL i0 δ
  let a0 : GL (Fin 2) K := a * t⁻¹
  have hdeta : ((a : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).det = δ :=
    Matrix.GeneralLinearGroup.val_det_apply a
  have hdet0 : ((a0 : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).det = 1 := by
    have h1 : ((a0 * t : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).det =
        ((a : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).det := by simp [a0]
    rw [Units.val_mul, det_mul, hdett, hdeta] at h1
    exact mul_right_cancel₀ δ.ne_zero (by rw [h1, one_mul])
  have h5 := isCommProd_dSp_diagGL (n := 2) (K := K) ⟨le_refl _, Or.inr hK⟩ i0 δ
  have ha : dSp a = dSp a0 * dSp t := by
    rw [← map_mul]; congr 1; simp [a0]
  rw [ha]
  exact (isCommProd_dSp_det1 hK a0 hdet0).mul h5

/-- `Sp_4(K)`, `|K| ≥ 3`: 12 commutators. -/
theorem sp4_isCommProd [Finite K] (hK : 3 ≤ Nat.card K) (g : StatedSp 2 K) : IsCommProd 12 g := by
  have hs : SingerOK 2 K := ⟨le_refl _, Or.inr hK⟩
  obtain ⟨a, S₁, S₂, S₃, h₁, h₂, h₃, rfl⟩ := sp_bruhat g
  exact (((isCommProd_dSp_two hK a).mul (isCommProd_uSp hs S₁ h₁)).mul
    (isCommProd_lSp hs S₂ h₂)).mul (isCommProd_uSp hs S₃ h₃)

theorem sp4_commWidth [Finite K] (hK : 3 ≤ Nat.card K) : CommWidthLE (StatedSp 2 K) 12 :=
  fun g => sp4_isCommProd hK g

theorem psp4_commWidth [Finite K] (hK : 3 ≤ Nat.card K) :
    CommWidthLE (StatedProj (StatedSp 2 K)) 12 := by
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact IsCommProd.map (QuotientGroup.mk' _) (sp4_isCommProd hK g)

end NikolovSegal.Quasisimple.Width.Sp
