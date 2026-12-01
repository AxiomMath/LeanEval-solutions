module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7ExceptionalFinite

@[expose] public section

/-! Inverse conjugacy in degree-two projective special linear groups. -/

namespace Submission.ProjectiveNoInversion

open Matrix
open Submission.Section7TraceNormalization
open Submission.Section7ExceptionalFinite

noncomputable section

abbrev SL2 (F : Type*) [CommRing F] := Matrix.SpecialLinearGroup (Fin 2) F
abbrev PSL2 (F : Type*) [CommRing F] := Matrix.ProjectiveSpecialLinearGroup (Fin 2) F

variable {F : Type*} [Field F]

/-- Inverting a nonscalar special-linear matrix forces the conjugator's trace to vanish. -/
theorem trace_eq_zero_or_mem_center_of_mul_eq_inv_mul
    (A B : SL2 F) (h : A * B = B⁻¹ * A) :
    slTrace A = 0 ∨ B ∈ Subgroup.center (SL2 F) := by
  by_cases ht : slTrace A = 0
  · exact Or.inl ht
  right
  have h00 := congrArg (fun C : SL2 F => (C : Matrix (Fin 2) (Fin 2) F) 0 0) h
  have h01 := congrArg (fun C : SL2 F => (C : Matrix (Fin 2) (Fin 2) F) 0 1) h
  have h10 := congrArg (fun C : SL2 F => (C : Matrix (Fin 2) (Fin 2) F) 1 0) h
  have h11 := congrArg (fun C : SL2 F => (C : Matrix (Fin 2) (Fin 2) F) 1 1) h
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01 h10 h11
  have htrace : (A : Matrix (Fin 2) (Fin 2) F) 0 0 + A 1 1 ≠ 0 := by
    simpa [slTrace, Matrix.trace, Fin.sum_univ_two] using ht
  have hb01 : (B : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 := by
    apply (mul_eq_zero.mp (show (A 0 0 + A 1 1) * B 0 1 = 0 by linear_combination h01)).resolve_left htrace
  have hb10 : (B : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
    apply (mul_eq_zero.mp (show (A 0 0 + A 1 1) * B 1 0 = 0 by linear_combination h10)).resolve_left htrace
  have hbdiag : (B : Matrix (Fin 2) (Fin 2) F) 0 0 = B 1 1 := by
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show (A 0 0 + A 1 1) * (B 0 0 - B 1 1) = 0 by
      linear_combination h00 - h11)).resolve_left htrace
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  refine ⟨B 0 0, ?_, ?_⟩
  · have hd := B.2
    simpa only [Matrix.det_fin_two, hb01, hb10, ← hbdiag, Fintype.card_fin, pow_two, mul_zero, sub_zero] using hd
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, hb01, hb10, hbdiag]

/-- Over a field, the center of SL₂ consists of the two scalar signs. -/
theorem eq_one_or_neg_one_of_mem_center (A : SL2 F)
    (hA : A ∈ Subgroup.center (SL2 F)) : A = 1 ∨ A = -1 := by
  obtain ⟨r, hr, hscalar⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hA
  have hr2 : r ^ 2 = 1 := by simpa using hr
  rcases sq_eq_one_iff.mp hr2 with hr | hr
  · left
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    rw [← hscalar, hr]
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
  · right
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    rw [← hscalar, hr]
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]

private theorem trace_conj (A B : SL2 F) :
    slTrace (A * B * A⁻¹) = slTrace B := by
  calc
    slTrace (A * B * A⁻¹) = slTrace (A⁻¹ * (A * B)) :=
      Matrix.trace_mul_comm _ _
    _ = slTrace B := by congr 1; group

private theorem trace_inv (B : SL2 F) : slTrace B⁻¹ = slTrace B := by
  simp [slTrace, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
    Matrix.trace, Fin.sum_univ_two, add_comm]

/-- An inverse-conjugacy relation in characteristic-zero PSL₂ forces an involution. -/
theorem sq_eq_one_or_sq_eq_one_of_conj_eq_inv [CharZero F]
    (x y : PSL2 F) (h : x * y * x⁻¹ = y⁻¹) : x ^ 2 = 1 ∨ y ^ 2 = 1 := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL2 F)) x
  obtain ⟨B, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL2 F)) y
  change projectivizationHom F A * projectivizationHom F B *
    (projectivizationHom F A)⁻¹ = (projectivizationHom F B)⁻¹ at h
  have hc : A * B * A⁻¹ * B ∈ Subgroup.center (SL2 F) := by
    apply (QuotientGroup.eq_one_iff _).mp
    change projectivizationHom F (A * B * A⁻¹ * B) = 1
    simp only [map_mul, map_inv, h, inv_mul_cancel]
  rcases eq_one_or_neg_one_of_mem_center _ hc with hpos | hneg
  · have hconj : A * B * A⁻¹ = B⁻¹ := mul_eq_one_iff_eq_inv.mp hpos
    have hab : A * B = B⁻¹ * A := by
      calc
        A * B = (A * B * A⁻¹) * A := by group
        _ = B⁻¹ * A := by rw [hconj]
    rcases trace_eq_zero_or_mem_center_of_mul_eq_inv_mul A B hab with htrace | hcenter
    · left
      change (projectivizationHom F A) ^ 2 = 1
      rw [← map_pow, sl2_sq_eq_neg_one_of_trace_zero A htrace, projectivization_neg_one]
    · right
      have hb : projectivizationHom F B = 1 := (QuotientGroup.eq_one_iff _).mpr hcenter
      change (projectivizationHom F B) ^ 2 = 1
      rw [hb, one_pow]
  · have hconj : A * B * A⁻¹ = -B⁻¹ := by
      calc
        A * B * A⁻¹ = (-1) * B⁻¹ := (eq_mul_inv_iff_mul_eq).mpr hneg
        _ = -B⁻¹ := by simp
    have htrace : slTrace B = 0 := by
      have ht := congrArg slTrace hconj
      rw [trace_conj, slTrace_neg, trace_inv] at ht
      linear_combination (1 / 2 : F) * ht
    right
    change (projectivizationHom F B) ^ 2 = 1
    rw [← map_pow, sl2_sq_eq_neg_one_of_trace_zero B htrace, projectivization_neg_one]

/-- A torsion-free group admitting a faithful characteristic-zero PSL₂ representation
has no nontrivial element conjugate to its inverse. -/
theorem eq_one_of_conj_eq_inv [CharZero F]
    {G : Type*} [Group G] (ρ : G →* PSL2 F) (hρ : Function.Injective ρ)
    (htorsion : ∀ g : G, IsOfFinOrder g → g = 1)
    (x y : G) (h : x * y * x⁻¹ = y⁻¹) : y = 1 := by
  have hmap : ρ x * ρ y * (ρ x)⁻¹ = (ρ y)⁻¹ := by
    simpa only [map_mul, map_inv] using congrArg ρ h
  have hsquare (g : G) (hg : (ρ g) ^ 2 = 1) : g = 1 := by
    apply htorsion g
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨2, by norm_num, ?_⟩
    apply hρ
    simpa only [map_pow, map_one] using hg
  rcases sq_eq_one_or_sq_eq_one_of_conj_eq_inv _ _ hmap with hx | hy
  · have hxone := hsquare x hx
    rw [hxone, one_mul, inv_one, mul_one] at h
    apply htorsion y
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨2, by norm_num, ?_⟩
    calc
      y ^ 2 = y * y := pow_two y
      _ = y⁻¹ * y := by rw [← h]
      _ = 1 := inv_mul_cancel y
  · exact hsquare y hy

end

end Submission.ProjectiveNoInversion
