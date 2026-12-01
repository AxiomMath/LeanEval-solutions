module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.PZ.Region

set_option maxSynthPendingDepth 3

/-!
# Coefficient calculus in `ℚ[M₂(ℤ)]` modulo `±1`

`hcFun ξ M = ξ(M) + ξ(-M)` is the coefficient of `±M` of the image of `ξ` in `ℚ[M₂(ℤ)/±1]`.
Multiplying by `[P]` with `det P = 1` on the left/right translates the coefficient function by
`P⁻¹ = adjugate P`.
-/

@[expose] public section

namespace RamanujanPetersson

/-- folded coefficient. -/
def hcFun (ξ : HeckeAlg) (M : Mat2) : ℚ := ξ.coeff M + ξ.coeff (-M)

theorem hcFun_add (x y : HeckeAlg) (M : Mat2) : hcFun (x + y) M = hcFun x M + hcFun y M := by
  simp only [hcFun, MonoidAlgebra.coeff_add, Finsupp.add_apply]; ring

theorem hcFun_sub (x y : HeckeAlg) (M : Mat2) : hcFun (x - y) M = hcFun x M - hcFun y M := by
  simp only [hcFun, MonoidAlgebra.coeff_sub, Finsupp.sub_apply]; ring

theorem hcFun_neg (x : HeckeAlg) (M : Mat2) : hcFun x (-M) = hcFun x M := by
  simp only [hcFun, neg_neg]; ring

theorem coeff_hk (M N : Mat2) : (hk M).coeff N = if M = N then 1 else 0 := by
  show (MonoidAlgebra.single M (1:ℚ)).coeff N = _
  rw [MonoidAlgebra.coeff_single_apply]

/-- `x ∈ pmSpan` iff all folded coefficients vanish. -/
theorem mem_pmSpan_iff (x : HeckeAlg) : x ∈ pmSpan ↔ ∀ M, hcFun x M = 0 := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨M, rfl⟩ := hy
      intro N
      simp only [hcFun, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_hk]
      simp only [neg_eq_iff_eq_neg, neg_inj, neg_neg]; ring
    | zero => intro M; simp [hcFun]
    | add a b _ _ ha hb => intro M; rw [hcFun_add, ha, hb]; simp
    | smul c a _ ha =>
      intro M
      have := ha M
      unfold hcFun at this ⊢
      simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
      rw [← mul_add, this, mul_zero]
  · intro h
    classical
    set S : Finset Mat2 := x.coeff.support ∪ x.coeff.support.image Neg.neg with hS
    have key : x = (1/2 : ℚ) • ∑ M ∈ S, x.coeff M • (hk M - hk (-M)) := by
      ext N
      simp only [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_sub, Finsupp.smul_apply, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.sub_apply,
        coeff_hk, smul_eq_mul]
      have hneg : ∀ M, x.coeff (-M) = - x.coeff M := fun M => by
        have := h M; simp only [hcFun] at this; linarith
      have e1 : ∀ M, (if -M = N then (1:ℚ) else 0) = if M = -N then 1 else 0 := fun M => by
        simp [neg_eq_iff_eq_neg]
      simp only [e1, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq']
      have hmem : ∀ N, N ∈ S ↔ x.coeff N ≠ 0 := fun N => by
        simp only [hS, Finset.mem_union, Finset.mem_image, Finsupp.mem_support_iff]
        constructor
        · rintro (h1 | ⟨a, ha, rfl⟩)
          · exact h1
          · rw [hneg]; exact neg_ne_zero.2 ha
        · intro h; exact Or.inl h
      by_cases hz : x.coeff N = 0
      · have h1 : N ∉ S := by rw [hmem]; simpa using hz
        have h2 : -N ∉ S := by rw [hmem, hneg]; simpa using hz
        simp [h1, h2, hz]
      · have h1 : N ∈ S := (hmem N).2 hz
        have h2 : -N ∈ S := by rw [hmem, hneg]; simpa using hz
        simp only [h1, h2, if_true, hneg]
        ring
    rw [key]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun M _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨M, rfl⟩))

theorem pmEq_iff (x y : HeckeAlg) : PMEq x y ↔ ∀ M, hcFun x M = hcFun y M := by
  unfold PMEq
  rw [mem_pmSpan_iff]
  simp only [hcFun_sub, sub_eq_zero]

theorem coeff_hk_mul (P : Mat2) (hP : P.det = 1) (x : HeckeAlg) (M : Mat2) :
    (hk P * x).coeff M = x.coeff (P.adjugate * M) := by
  have h1 : P.adjugate * P = 1 := by rw [Matrix.adjugate_mul, hP]; simp
  have h2 : P * P.adjugate = 1 := by rw [Matrix.mul_adjugate, hP]; simp
  show (MonoidAlgebra.single P (1:ℚ) * x).coeff M = _
  rw [MonoidAlgebra.coeff_single_mul_eq_mul_coeff (P.adjugate * M), one_mul]
  intro m' _
  constructor
  · rintro rfl; rw [← Matrix.mul_assoc, h1]; simp
  · rintro rfl; rw [← Matrix.mul_assoc, h2]; simp

theorem coeff_mul_hk (P : Mat2) (hP : P.det = 1) (x : HeckeAlg) (M : Mat2) :
    (x * hk P).coeff M = x.coeff (M * P.adjugate) := by
  have h1 : P.adjugate * P = 1 := by rw [Matrix.adjugate_mul, hP]; simp
  have h2 : P * P.adjugate = 1 := by rw [Matrix.mul_adjugate, hP]; simp
  show (x * MonoidAlgebra.single P (1:ℚ)).coeff M = _
  rw [MonoidAlgebra.coeff_mul_single_eq_coeff_mul (M * P.adjugate), mul_one]
  intro m' _
  constructor
  · rintro rfl; rw [Matrix.mul_assoc, h2]; simp
  · rintro rfl; rw [Matrix.mul_assoc, h1]; simp

theorem hcFun_hk_mul (P : Mat2) (hP : P.det = 1) (x : HeckeAlg) (M : Mat2) :
    hcFun (hk P * x) M = hcFun x (P.adjugate * M) := by
  simp only [hcFun, coeff_hk_mul P hP, Matrix.mul_neg]

theorem hcFun_mul_hk (P : Mat2) (hP : P.det = 1) (x : HeckeAlg) (M : Mat2) :
    hcFun (x * hk P) M = hcFun x (M * P.adjugate) := by
  simp only [hcFun, coeff_mul_hk P hP, Matrix.neg_mul]

theorem det_matS : matS.det = 1 := by decide
theorem det_matT : matT.det = 1 := by decide
theorem det_matU : matU.det = 1 := by decide

end RamanujanPetersson
