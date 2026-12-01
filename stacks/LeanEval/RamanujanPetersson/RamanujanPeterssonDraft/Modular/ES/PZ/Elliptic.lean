module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.PZ.EllipticOrb

set_option maxSynthPendingDepth 3

/-!
# Elliptic classes for (C)

The elliptic part (fundamental domain `F`); owned by the chiF worker.  `chiF` and `chiF_sum` are in
`PZ/ChiF.lean`, the definitions (`classSumHat`, `IsElliptic`, `ellFixedPt`) in
`PZ/EllipticDefs.lean`, the fixed point calculus in `PZ/EllipticFix.lean`, and centralisers /
orbit–stabiliser in `PZ/EllipticOrb.lean`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open UpperHalfPlane
open scoped MatrixGroups

/-! ### Elliptic classes (the fundamental domain `F`) -/

/-- the centraliser of a non-scalar elliptic matrix in `SL₂(ℤ)` is finite (it fixes a point of `ℍ`). -/
theorem centralizer_finite {M : Mat2} (h : IsElliptic M) :
    {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ | γ.1 * M = M * γ.1}.Finite :=
  centralizer_finite_aux h

theorem centralizerCard_pos {M : Mat2} (h : IsElliptic M) : 0 < centralizerCard M :=
  centralizerCard_pos_aux h

/-- matrices with entries bounded by `K` form a finite set. -/
theorem finite_box (K : ℤ) : {N : Mat2 | ∀ i j, |N i j| ≤ K}.Finite := by
  refine (Set.Finite.pi fun i : Fin 2 => Set.Finite.pi fun j : Fin 2 => Set.finite_Icc (-K) K).subset ?_
  intro N hN i _ j _
  exact abs_le.mp (hN i j)

/-- orbit–stabiliser: the class sum is the `SL₂(ℤ)`-sum divided by `centralizerCard`
(`|C_{SL₂}| = 2 · centralizerCard`; `M ≁ -M` for `det > 0`; each class element is hit
`|C_{SL₂}|` times by `(γ, ±)`; the two signs account for the factor `2`). -/
theorem classSumHat_eq_sum_sl2 (n : ℕ) (M₀ : Mat2) (hM₀ : M₀.det = n) (hell : IsElliptic M₀)
    (f : Mat2 → ℚ) (hf : ∀ M : Mat2, M.det = n → f M ≠ 0 → ∀ i j, |M i j| ≤ n) :
    classSumHat f M₀ = (1 / (centralizerCard M₀ : ℚ)) *
      ∑ᶠ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ,
        pzHat f ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * M₀ * γ.1) := by
  refine classSumHat_eq_sum_sl2_aux M₀ hell f ?_
  refine (finite_box n).subset ?_
  rintro N ⟨hdet, _, hne⟩
  rw [hM₀] at hdet
  unfold pzHat at hne
  by_cases h1 : f N = 0
  · have h2 : f (-N) ≠ 0 := by intro h2; apply hne; rw [h1, h2]; simp
    have := hf (-N) (by rw [Matrix.det_neg]; simpa using hdet) h2
    intro i j
    simpa using this i j
  · exact hf N hdet h1

/-- the algebraic weight `E` is the angle weight at the fixed point (`b < 0 < c` is automatic
once `c > 0`; `-N` has the same fixed point). -/
theorem pzHat_pzE_eq_chiF {N : Mat2} (h : IsElliptic N) : pzHat pzE N = chiF (ellFixedPt N) :=
  pzHat_pzE_eq_chiF' h

theorem ellFixedPt_conj {N : Mat2} (h : IsElliptic N) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ellFixedPt ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * N * γ.1) = γ⁻¹ • ellFixedPt N :=
  ellFixedPt_conj' h γ

/-- the support of `E` at an elliptic matrix of determinant `n` lies in the box `|entries| ≤ 2 n`. -/
theorem pzE_bound_two {X : Mat2} (hX : IsElliptic X) (hne : pzE X ≠ 0) :
    ∀ i j, |X i j| ≤ 2 * X.det := by
  have hdet := hX.det_pos
  have hX' := hX
  unfold IsElliptic at hX'
  rw [Matrix.det_fin_two, Matrix.trace_fin_two] at hX'
  rw [Matrix.det_fin_two] at hdet ⊢
  have hc : X 0 1 < 0 ∧ 0 < X 1 0 ∧ 0 ≤ X 0 0 - X 1 1 ∧ X 0 0 - X 1 1 ≤ -X 0 1 ∧
      X 0 0 - X 1 1 ≤ X 1 0 := by
    by_contra hcon
    apply hne
    unfold pzE
    simp only
    rw [if_neg hcon]
  obtain ⟨hb, hc0, hA0, hAb, hAc⟩ := hc
  have hA2 : (X 0 0 - X 1 1) ^ 2 ≤ (-X 0 1) * X 1 0 := by
    nlinarith [mul_le_mul hAb hAc hA0 (by linarith : (0 : ℤ) ≤ -X 0 1)]
  have h3 : 3 * ((-X 0 1) * X 1 0) ≤ 4 * (X 0 0 * X 1 1 - X 0 1 * X 1 0) := by
    nlinarith [sq_nonneg (X 0 0 + X 1 1)]
  set n := X 0 0 * X 1 1 - X 0 1 * X 1 0 with hn
  have hPc : -X 0 1 ≤ (-X 0 1) * X 1 0 := by nlinarith
  have hcP : X 1 0 ≤ (-X 0 1) * X 1 0 := by nlinarith
  have hb2 : -X 0 1 ≤ 2 * n := by nlinarith
  have hc2 : X 1 0 ≤ 2 * n := by nlinarith
  have ht1 : X 0 0 + X 1 1 ≤ 2 * n := by
    by_contra h'
    push Not at h'
    nlinarith
  have ht2 : -(2 * n) ≤ X 0 0 + X 1 1 := by
    by_contra h'
    push Not at h'
    nlinarith
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, abs_le] <;>
    constructor <;> linarith

theorem classSumHat_E_elliptic (M₀ : Mat2) (hell : IsElliptic M₀) :
    classSumHat pzE M₀ = 2 / (centralizerCard M₀ : ℚ) := by
  have hfin : {N : Mat2 | N.det = M₀.det ∧ IsElliptic N ∧ pzHat pzE N ≠ 0}.Finite := by
    refine (finite_box (2 * M₀.det)).subset ?_
    rintro N ⟨hdet, hN, hne⟩
    rw [← hdet]
    unfold pzHat at hne
    by_cases h1 : pzE N = 0
    · have h2 : pzE (-N) ≠ 0 := by intro h2; apply hne; rw [h1, h2]; simp
      have := pzE_bound_two hN.neg h2
      intro i j
      simpa [Matrix.det_neg] using this i j
    · exact pzE_bound_two hN h1
  rw [classSumHat_eq_sum_sl2_aux M₀ hell pzE hfin]
  have e : ∀ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      pzHat pzE ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * M₀ * γ.1) =
        chiF (γ⁻¹ • ellFixedPt M₀) := fun γ => by
    rw [pzHat_pzE_eq_chiF' (hell.conj γ), ellFixedPt_conj' hell γ]
  simp_rw [e]
  have := finsum_comp_equiv (Equiv.inv (Matrix.SpecialLinearGroup (Fin 2) ℤ))
    (f := fun γ => chiF (γ • ellFixedPt M₀))
  simp only [Equiv.inv_apply] at this
  rw [this, chiF_sum]
  ring

end RamanujanPetersson
