module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LocalRamanujanGrowth
public import LeanEval.DirichletWeyl.WeylBoundDraft.LocalZProduct

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrincipalLocalProduct
open Complex Real LocalZProduct LocalGeometricSeries

/-- The true principal local bound has a constant independent of the prime and exponent. -/
def localConstant (a : ℝ) : ℝ := (2+geometricConstant a)^3+(2+geometricConstant a)

theorem one_le_localConstant {a : ℝ} (ha : 1/2 < a) : 1 ≤ localConstant a := by
  have hg := geometricConstant_pos (by linarith : 0 < a)
  have hb : 0 ≤ (2+geometricConstant a)^3 := by positivity
  dsimp [localConstant]
  linarith

/-- Exact uniform exponent of the genuine finite principal product before absorbing per-prime constants. -/
theorem norm_product_le {q : ℕ} (hq : q.IsCubeFree')
    {a : ℝ} (ha : 1/2 < a) (ha1 : a ≤ 1) (χ : Family q) (hχ : ∀ r, (χ r).IsPrimitive)
    (η : Factor q → Fin 4 → ℕ → ℂ) (hη0 : ∀ r i, η r i 0 = 1)
    (hη : ∀ r i n, ‖η r i n‖ ≤ 1) (s : Fin 4 → ℂ) (hs : ∀ i, a ≤ (s i).re) :
    ‖product (fun _ => 1) χ η s‖ ≤ (localConstant a)^q.primeFactors.card * (q : ℝ)^(2-a) := by
  rw [product,norm_prod]
  calc
    _ ≤ ∏ r : Factor q, localConstant a * ((r.val ^ q.factorization r.val : ℕ) : ℝ)^(2-a) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro r _
      have h := LocalRamanujanGrowth.norm_principal_le _ (factor_exponent hq r) (χ r) (hχ r)
        (η r) (hη0 r) (hη r) s ha ha1 hs
      have he : ((r.val ^ q.factorization r.val : ℕ) : ℝ)^(2-a) =
          (r.val : ℝ)^((q.factorization r.val : ℝ)*(2-a)) := by
        rw [Nat.cast_pow,← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg _)]
      simpa only [he,localConstant] using h
    _ = _ := by
      rw [Finset.prod_mul_distrib,Finset.prod_const,prod_level_rpow q hq.ne_zero]
      simp

/-- No finite-field cancellation premise is required to absorb all principal per-prime constants. -/
theorem exists_product_bound (a ε : ℝ) (ha : 1/2 < a) (ha1 : a ≤ 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), q.IsCubeFree' →
      ∀ χ : Family q, (∀ r, (χ r).IsPrimitive) →
      ∀ η : Factor q → Fin 4 → ℕ → ℂ, (∀ r i, η r i 0 = 1) →
      (∀ r i n, ‖η r i n‖ ≤ 1) → ∀ s : Fin 4 → ℂ, (∀ i, a ≤ (s i).re) →
      ‖product (fun _ => 1) χ η s‖ ≤ C*(q : ℝ)^(2-a+ε) := by
  obtain ⟨C,hC,hbound⟩ := exists_primeFactor_loss (localConstant a) ε (one_le_localConstant ha) hε
  refine ⟨C,hC,?_⟩
  intro q hq χ hχ η hη0 hη s hs
  apply (norm_product_le hq ha ha1 χ hχ η hη0 hη s hs).trans
  calc
    _ ≤ (C*(q : ℝ)^ε)*(q : ℝ)^(2-a) := mul_le_mul_of_nonneg_right (hbound q hq.ne_zero) (by positivity)
    _ = _ := by
      rw [mul_assoc,← Real.rpow_add (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq.ne_zero))]
      congr 2
      ring

end DirichletWeylBound.PrincipalLocalProduct
