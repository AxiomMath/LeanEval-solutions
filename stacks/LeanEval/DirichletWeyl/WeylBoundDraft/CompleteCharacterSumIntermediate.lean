module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompleteCharacterSumFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompleteCharacterSumTrivial
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompleteCharacterSumEvaluation
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeSquareSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalUnits
public import LeanEval.DirichletWeyl.WeylBoundDraft.RootNumber

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.CompleteCharacterSumIntermediate

open Complex CompleteCharacterSumH CompleteCharacterSumFourier CompleteCharacterSumTrivial
  CompleteCharacterSumEvaluation PrimeSquare

variable {p : ℕ} [Fact p.Prime]

/-- The auxiliary character of level p² induced from the given character modulo p. -/
def inducedAux (ψ : DirichletCharacter ℂ p) : DirichletCharacter ℂ (p ^ 2) :=
  ψ.changeLevel (dvd_pow_self p (by decide : 2 ≠ 0))

theorem inducedAux_apply (ψ : DirichletCharacter ℂ p) (x : ZMod (p ^ 2)) :
    inducedAux ψ x = ψ (reduction p x) := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    rw [inducedAux, DirichletCharacter.changeLevel_eq_cast_of_dvd]
    rfl
  · have hz : reduction p x = 0 := by
      have h := primePower_isUnit_iff (Fact.out : p.Prime) (by decide : 0 < 2) x
      exact not_ne_iff.mp (fun hn => hx (h.mpr hn))
    rw [(inducedAux ψ).map_nonunit hx, hz, MulChar.map_zero]

theorem inducedAux_inv_apply (ψ : DirichletCharacter ℂ p) (x : ZMod (p ^ 2)) :
    (inducedAux ψ)⁻¹ x = ψ⁻¹ (reduction p x) := by
  rw [MulChar.inv_apply_eq_inv', inducedAux_apply, MulChar.inv_apply_eq_inv']

/-- The p² additive character on a principal increment is the p additive character. -/
theorem stdAddChar_increment (a : ZMod p) :
    ZMod.stdAddChar (principalIncrement p a) = ZMod.stdAddChar a := by
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective a
  rw [principalIncrement_intCast]
  rw [← Int.cast_natCast, ← Int.cast_mul, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  field_simp

theorem sum_reduction (f : ZMod p → ℂ) :
    (∑ x : ZMod (p ^ 2), f (reduction p x)) = (p : ℂ) * ∑ a : ZMod p, f a := by
  rw [sum_digits]
  simp only [map_add, reduction_liftDigit, reduction_increment, add_zero,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum]

/-- Actual positive Fourier coefficient of the induced inverse auxiliary character. -/
def auxFourier (ψ : DirichletCharacter ℂ p) (k : ZMod (p ^ 2)) : ℂ :=
  ∑ v : ZMod (p ^ 2), ψ⁻¹ (reduction p v) * ZMod.stdAddChar (k * v)

theorem auxFourier_increment (ψ : DirichletCharacter ℂ p) (hψ : ψ.IsPrimitive) (a : ZMod p) :
    auxFourier ψ (principalIncrement p a) =
      (p : ℂ) * gaussSum ψ⁻¹ ZMod.stdAddChar * ψ a := by
  have hi : ψ⁻¹.IsPrimitive := by
    rwa [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv,
      ← DirichletCharacter.isPrimitive_def]
  unfold auxFourier
  simp_rw [mul_comm (principalIncrement p a), mul_increment, stdAddChar_increment]
  rw [sum_reduction (fun x => ψ⁻¹ x * ZMod.stdAddChar (x * a))]
  have hg : (∑ x : ZMod p, ψ⁻¹ x * ZMod.stdAddChar (x * a)) =
      gaussSum ψ⁻¹ ZMod.stdAddChar * ψ a := by
    simpa only [mul_comm _ a, inv_inv] using primitive_positive_fourier ψ⁻¹ hi a
  rw [hg, mul_assoc]

theorem auxFourier_eq_zero (ψ : DirichletCharacter ℂ p) (k : ZMod (p ^ 2))
    (hk : reduction p k ≠ 0) : auxFourier ψ k = 0 := by
  unfold auxFourier
  rw [sum_digits]
  simp only [map_add, reduction_liftDigit, reduction_increment, add_zero,
    mul_add, AddChar.map_add_eq_mul, mul_increment, stdAddChar_increment, ← mul_assoc]
  simp only [← Finset.mul_sum, PrimeSquare.stdAddChar_sum, ite_eq_right hk,
    mul_zero, Finset.sum_const_zero]

theorem auxFourier_zero (ψ : DirichletCharacter ℂ p) (hψ : ψ.IsPrimitive) : auxFourier ψ 0 = 0 := by
  have h := auxFourier_increment ψ hψ 0
  simpa only [map_zero, MulChar.map_zero, mul_zero] using h

/-- The actual Hhat is a two-variable kernel weighted by the induced Fourier coefficient (6.7). -/
theorem Hhat_eq_auxFourier (ψ : DirichletCharacter ℂ p) (χ : DirichletCharacter ℂ (p ^ 2))
    (m₁ m₂ m₃ : ZMod (p ^ 2)) (r : ℕ) :
    Hhat (inducedAux ψ) χ m₁ m₂ m₃ r = ∑ t : ZMod (p ^ 2), ∑ u : ZMod (p ^ 2),
      affineKernel χ m₁ m₂ (r : ZMod (p ^ 2)) t u * auxFourier ψ (m₃ * t) := by
  rw [Hhat_eq_triple_sum]
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro u hu
  rw [auxFourier, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [inducedAux_inv_apply, show m₃ * v * t = m₃ * t * v by ring]
  dsimp [affineKernel]
  ring

/-- A primitive character has a nonzero additive parameter on principal units. -/
theorem principal_parameter (χ : DirichletCharacter ℂ (p ^ 2)) (hχ : χ.IsPrimitive) :
    ∃ A : ZMod p, A ≠ 0 ∧ ∀ x : ZMod p,
      principalAddChar χ x = ZMod.stdAddChar (A * x) := by
  obtain ⟨A, hA⟩ := exists_stdAddChar_parameter (principalAddChar χ)
  refine ⟨A, ?_, hA⟩
  intro hz
  apply principalAddChar_ne_one_of_isPrimitive (Fact.out : p.Prime) χ hχ
  ext x
  simp [hA, hz]

/-- The principal-unit Gauss sum has exactly sqrt(p) norm for a nonzero scale. -/
theorem norm_principal_gauss (ψ : DirichletCharacter ℂ p) (hψ : ψ.IsPrimitive)
    (χ : DirichletCharacter ℂ (p ^ 2)) (hχ : χ.IsPrimitive) (a : ZMod p) (ha : a ≠ 0) :
    ‖∑ x : ZMod p, ψ x * principalAddChar χ (a * x)‖ = Real.sqrt p := by
  obtain ⟨A, hA, hpar⟩ := principal_parameter χ hχ
  simp_rw [hpar, ← mul_assoc]
  rw [primitive_positive_fourier ψ hψ, norm_mul, norm_gaussSum_eq_sqrt ψ hψ]
  have hunit : IsUnit (A * a) := isUnit_iff_ne_zero.mpr (mul_ne_zero hA ha)
  obtain ⟨u, hu⟩ := hunit
  rw [← hu, DirichletCharacter.unit_norm_eq_one ψ⁻¹ u, mul_one]

/-- A weighted induced Fourier sum collapses to the p principal increments. -/
theorem sum_mul_auxFourier (ψ : DirichletCharacter ℂ p) (hψ : ψ.IsPrimitive)
    (F : ZMod (p ^ 2) → ℂ) :
    (∑ t : ZMod (p ^ 2), F t * auxFourier ψ t) =
      ((p : ℂ) * gaussSum ψ⁻¹ ZMod.stdAddChar) *
        ∑ a : ZMod p, F (principalIncrement p a) * ψ a := by
  rw [sum_digits]
  rw [Finset.sum_eq_single (0 : ZMod p)]
  · simp only [liftDigit, ZMod.val_zero, Nat.cast_zero, zero_add, auxFourier_increment ψ hψ,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  · intro a ha hne
    apply Finset.sum_eq_zero
    intro b hb
    rw [auxFourier_eq_zero ψ _ (by simpa only [map_add, reduction_liftDigit,
      reduction_increment, add_zero] using hne), mul_zero]
  · simp

/-- The primitive character sums to zero on every residue fiber modulo p. -/
theorem sum_character_increment (χ : DirichletCharacter ℂ (p ^ 2)) (hχ : χ.IsPrimitive)
    (z : ZMod (p ^ 2)) : (∑ b : ZMod p, χ (z + principalIncrement p b)) = 0 := by
  by_cases hz : reduction p z = 0
  · apply Finset.sum_eq_zero
    intro b hb
    exact character_eq_zero_of_reduction_eq_zero χ (by simp only [map_add, hz, reduction_increment, add_zero])
  · obtain ⟨A, hA, hpar⟩ := principal_parameter χ hχ
    simp_rw [character_shift χ z hz, hpar, div_eq_mul_inv]
    rw [← Finset.mul_sum]
    have he (b : ZMod p) : A * (b * (reduction p z)⁻¹) = (A / reduction p z) * b := by ring
    simp_rw [he]
    rw [PrimeSquare.stdAddChar_sum, ite_eq_right (div_ne_zero hA hz), mul_zero]

/-- Multiplying by any function of the residue modulo p preserves primitive fiber cancellation. -/
theorem sum_reduction_mul_character (χ : DirichletCharacter ℂ (p ^ 2)) (hχ : χ.IsPrimitive)
    (F : ZMod p → ℂ) (b : ZMod (p ^ 2)) :
    (∑ u : ZMod (p ^ 2), F (reduction p u) * χ (u + b)) = 0 := by
  rw [sum_digits]
  simp only [map_add, reduction_liftDigit, reduction_increment, add_zero]
  apply Finset.sum_eq_zero
  intro a ha
  rw [← Finset.mul_sum]
  simp_rw [show ∀ d : ZMod p, liftDigit a + principalIncrement p d + b =
    (liftDigit a + b) + principalIncrement p d by intro d; ring]
  rw [sum_character_increment χ hχ, mul_zero]

theorem principal_reduction (u : ZMod (p ^ 2)) :
    (1 : DirichletCharacter ℂ (p ^ 2)) u = (1 : DirichletCharacter ℂ p) (reduction p u) := by
  by_cases hu : reduction p u = 0
  · rw [character_eq_zero_of_reduction_eq_zero _ hu, hu, MulChar.map_zero]
  · have hu' : IsUnit u := (primePower_isUnit_iff (Fact.out : p.Prime) (by decide : 0 < 2) u).mpr hu
    rw [MulChar.one_apply hu', MulChar.one_apply (isUnit_iff_ne_zero.mpr hu)]

/-- First-order character ratios depend only on the residue modulo p, including zero rows. -/
theorem character_increment_ratio (χ : DirichletCharacter ℂ (p ^ 2))
    (u : ZMod (p ^ 2)) (a : ZMod p) :
    χ (u + principalIncrement p a) * χ⁻¹ u =
      principalAddChar χ (a / reduction p u) * (1 : DirichletCharacter ℂ p) (reduction p u) := by
  by_cases hu : reduction p u = 0
  · rw [character_eq_zero_of_reduction_eq_zero χ⁻¹ hu, mul_zero, hu, MulChar.map_zero, mul_zero]
  · rw [character_shift χ u hu]
    calc
      _ = principalAddChar χ (a / reduction p u) * (χ u * χ⁻¹ u) := by ring
      _ = _ := by rw [character_mul_inverse, principal_reduction]

/-- The normalized all-unit intermediate-conductor coefficient vanishes. -/
theorem Hhat_all_one_eq_zero (ψ : DirichletCharacter ℂ p) (hψ : ψ.IsPrimitive)
    (χ : DirichletCharacter ℂ (p ^ 2)) (hχ : χ.IsPrimitive) :
    Hhat (inducedAux ψ) χ 1 1 1 1 = 0 := by
  rw [Hhat_eq_auxFourier]
  simp only [one_mul, Nat.cast_one]
  have hreorder : (∑ t : ZMod (p ^ 2), ∑ u : ZMod (p ^ 2),
      affineKernel χ 1 1 1 t u * auxFourier ψ t) =
      ∑ t : ZMod (p ^ 2), (∑ u : ZMod (p ^ 2), affineKernel χ 1 1 1 t u) * auxFourier ψ t := by
    simp only [Finset.sum_mul]
  rw [hreorder, sum_mul_auxFourier ψ hψ]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro a ha
  have hz : (∑ u : ZMod (p ^ 2), affineKernel χ 1 1 1 (principalIncrement p a) u) = 0 := by
    calc
      _ = χ⁻¹ (principalIncrement p a + 1) *
          ∑ u : ZMod (p ^ 2),
            (principalAddChar χ (a / reduction p u) * (1 : DirichletCharacter ℂ p) (reduction p u)) *
              χ (u + -1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u hu
        rw [← character_increment_ratio χ u a]
        dsimp [affineKernel]
        simp only [one_mul, mul_one]
        rw [add_comm (principalIncrement p a) u, add_comm (-1 : ZMod (p ^ 2)) u]
        ring
      _ = 0 := by rw [sum_reduction_mul_character χ hχ (fun c => principalAddChar χ (a / c) * (1 : DirichletCharacter ℂ p) c) (-1), mul_zero]
  rw [hz, zero_mul]

/-- A principal-unit Gauss factor. -/
def principalGauss (χ : DirichletCharacter ℂ (p ^ 2)) (ψ : DirichletCharacter ℂ p) (a : ZMod p) : ℂ :=
  ∑ x : ZMod p, ψ x * principalAddChar χ (a * x)

theorem principalGauss_zero (χ : DirichletCharacter ℂ (p ^ 2))
    (ψ : DirichletCharacter ℂ p) (hψ1 : ψ ≠ 1) : principalGauss χ ψ 0 = 0 := by
  simp only [principalGauss, zero_mul, AddChar.map_zero_eq_one, mul_one]
  exact MulChar.sum_eq_zero_of_ne_one hψ1

theorem norm_principalGauss (χ : DirichletCharacter ℂ (p ^ 2)) (hχ : χ.IsPrimitive)
    (ψ : DirichletCharacter ℂ p) (hψ : ψ.IsPrimitive) (a : ZMod p) (ha : a ≠ 0) :
    ‖principalGauss χ ψ a‖ = Real.sqrt p := norm_principal_gauss ψ hψ χ hχ a ha

theorem character_neg_one_increment (χ : DirichletCharacter ℂ (p ^ 2)) (a : ZMod p) :
    χ (-1 + principalIncrement p a) = χ (-1) * principalAddChar χ (-a) := by
  change _ = χ (-1) * χ (1 + principalIncrement p (-a))
  rw [← map_mul, map_neg]
  congr 1
  ring

/-- Scaling the first summation variable by the nonzero second variable separates a ratio kernel. -/
theorem ratio_sum_factorization (ψ : DirichletCharacter ℂ p) (E F : ZMod p → ℂ) :
    (∑ a : ZMod p, ∑ c : ZMod p, E (a / c) * (1 : DirichletCharacter ℂ p) c * F c * ψ a) =
      (∑ y : ZMod p, ψ y * E y) * (∑ c : ZMod p, ψ c * F c) := by
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  by_cases hcz : c = 0
  · simp only [hcz, MulChar.map_zero, mul_zero, zero_mul, Finset.sum_const_zero]
  · rw [← Equiv.sum_comp (Units.mulLeft (Units.mk0 c hcz))]
    simp only [Units.mulLeft_apply, Units.val_mk0]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y hy
    rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr hcz)]
    simp only [map_mul, mul_one, mul_div_cancel_left₀ _ hcz]
    ring

/-- Exact reduction of the complementary-modulus branch to two principal-unit Gauss factors. -/
theorem Hhat_r_increment (ψ : DirichletCharacter ℂ p) (hψ : ψ.IsPrimitive)
    (χ : DirichletCharacter ℂ (p ^ 2)) (R : ZMod p) (r : ℕ)
    (hr : (r : ZMod (p ^ 2)) = principalIncrement p R) :
    Hhat (inducedAux ψ) χ 1 1 1 r = (p : ℂ) ^ 2 * gaussSum ψ⁻¹ ZMod.stdAddChar * χ (-1) *
      principalGauss χ ψ 1 * principalGauss χ ψ (-R) := by
  rw [Hhat_eq_auxFourier]
  simp only [one_mul]
  have hreorder : (∑ t : ZMod (p ^ 2), ∑ u : ZMod (p ^ 2),
      affineKernel χ 1 1 (r : ZMod (p ^ 2)) t u * auxFourier ψ t) =
      ∑ t : ZMod (p ^ 2), (∑ u : ZMod (p ^ 2), affineKernel χ 1 1 (r : ZMod (p ^ 2)) t u) * auxFourier ψ t := by
    simp only [Finset.sum_mul]
  rw [hreorder, sum_mul_auxFourier ψ hψ]
  have hk (a : ZMod p) : (∑ u : ZMod (p ^ 2), affineKernel χ 1 1 (r : ZMod (p ^ 2)) (principalIncrement p a) u) =
      (p : ℂ) * χ (-1) * ∑ c : ZMod p,
        principalAddChar χ (a / c) * (1 : DirichletCharacter ℂ p) c * principalAddChar χ (-R * c) := by
    calc
      _ = χ (-1) * ∑ u : ZMod (p ^ 2),
          principalAddChar χ (a / reduction p u) * (1 : DirichletCharacter ℂ p) (reduction p u) *
            principalAddChar χ (-R * reduction p u) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u hu
        dsimp [affineKernel]
        rw [hr, principalIncrement_mul]
        simp only [one_mul, mul_one, zero_add, map_one]
        rw [mul_comm (principalIncrement p R) u, mul_increment, character_neg_one_increment]
        rw [add_comm (principalIncrement p a) u]
        have harg : -(reduction p u * R) = -R * reduction p u := by ring
        rw [harg, ← character_increment_ratio χ u a]
        ring
      _ = _ := by
        rw [sum_reduction (fun c => principalAddChar χ (a / c) * (1 : DirichletCharacter ℂ p) c *
          principalAddChar χ (-R * c))]
        ring
  simp_rw [hk]
  calc
    _ = (p : ℂ) ^ 2 * gaussSum ψ⁻¹ ZMod.stdAddChar * χ (-1) *
        ∑ a : ZMod p, ∑ c : ZMod p,
          principalAddChar χ (a / c) * (1 : DirichletCharacter ℂ p) c * principalAddChar χ (-R * c) * ψ a := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro c hc
      ring
    _ = _ := by
      rw [ratio_sum_factorization]
      simp only [principalGauss, one_mul]
      ring

/-- Inversion of the field variable in a character-weighted sum inverts the multiplicative character. -/
theorem inverse_character_sum (ψ : DirichletCharacter ℂ p) (E : ZMod p → ℂ) :
    (∑ x : ZMod p, ψ x * E x⁻¹) = ∑ x : ZMod p, ψ⁻¹ x * E x := by
  rw [← Equiv.sum_comp (Equiv.inv (ZMod p))]
  simp only [Equiv.inv_apply, inv_inv]
  apply Finset.sum_congr rfl
  intro x hx
  rw [MulChar.inv_apply, Ring.inverse_eq_inv]

/-- The two inverse-ratio factors separate into inverse-character Gauss sums. -/
theorem inverse_ratio_sum_factorization (ψ : DirichletCharacter ℂ p) (E F : ZMod p → ℂ) :
    (∑ a : ZMod p, ∑ c : ZMod p,
      E (c / a) * F c⁻¹ * (1 : DirichletCharacter ℂ p) a * (1 : DirichletCharacter ℂ p) c * ψ a) =
      (∑ x : ZMod p, ψ⁻¹ x * E x) * (∑ y : ZMod p, ψ⁻¹ y * F y) := by
  calc
    _ = ∑ a : ZMod p, ∑ c : ZMod p,
        E ((a / c)⁻¹) * (1 : DirichletCharacter ℂ p) c * F c⁻¹ * ψ a := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro c hc
      rw [inv_div]
      have hp : (1 : DirichletCharacter ℂ p) a * ψ a = ψ a := by
        rw [← MulChar.mul_apply, one_mul]
      calc
        _ = E (c / a) * (1 : DirichletCharacter ℂ p) c * F c⁻¹ *
            ((1 : DirichletCharacter ℂ p) a * ψ a) := by ring
        _ = _ := by rw [hp]
    _ = _ := by
      rw [ratio_sum_factorization ψ (fun z => E z⁻¹) (fun z => F z⁻¹), inverse_character_sum, inverse_character_sum]

/-- When all three frequencies are principal increments, the affine character kernel depends only on the field residues. -/
theorem affineKernel_increments (χ : DirichletCharacter ℂ (p ^ 2))
    (M₁ M₂ : ZMod p) (t u : ZMod (p ^ 2)) :
    affineKernel χ (principalIncrement p M₁) (principalIncrement p M₂) 1 t u =
      principalAddChar χ (M₂ * (reduction p u / reduction p t)) *
        principalAddChar χ (-M₁ * (reduction p u)⁻¹) *
        (1 : DirichletCharacter ℂ p) (reduction p t) * (1 : DirichletCharacter ℂ p) (reduction p u) := by
  unfold affineKernel
  rw [principalIncrement_mul]
  simp only [one_mul, add_zero]
  rw [mul_comm (principalIncrement p M₂) u, mul_increment]
  have hn : -principalIncrement p M₁ + u = u + principalIncrement p (-M₁) := by rw [map_neg]; ring
  rw [hn]
  calc
    _ = (χ (t + principalIncrement p (reduction p u * M₂)) * χ⁻¹ t) *
        (χ (u + principalIncrement p (-M₁)) * χ⁻¹ u) := by ring
    _ = _ := by
      rw [character_increment_ratio, character_increment_ratio]
      rw [show (reduction p u * M₂) / reduction p t = M₂ * (reduction p u / reduction p t) by ring]
      simp only [div_eq_mul_inv]
      ring

/-- Exact p² intermediate-conductor evaluation of the all-divisible frequency branch. -/
theorem Hhat_m_increments (ψ : DirichletCharacter ℂ p) (hψ : ψ.IsPrimitive)
    (χ : DirichletCharacter ℂ (p ^ 2)) (M₁ M₂ M₃ : ZMod p) :
    Hhat (inducedAux ψ) χ (principalIncrement p M₁) (principalIncrement p M₂) (principalIncrement p M₃) 1 =
      (p : ℂ) ^ 3 * gaussSum ψ⁻¹ ZMod.stdAddChar * ψ M₃ *
        principalGauss χ ψ⁻¹ M₂ * principalGauss χ ψ⁻¹ (-M₁) := by
  rw [Hhat_eq_auxFourier]
  simp only [Nat.cast_one, affineKernel_increments]
  simp_rw [mul_comm (principalIncrement p M₃), mul_increment, auxFourier_increment ψ hψ]
  have hdouble : (∑ t : ZMod (p ^ 2), ∑ u : ZMod (p ^ 2),
      principalAddChar χ (M₂ * (reduction p u / reduction p t)) *
        principalAddChar χ (-M₁ * (reduction p u)⁻¹) *
        (1 : DirichletCharacter ℂ p) (reduction p t) * (1 : DirichletCharacter ℂ p) (reduction p u) *
        ((p : ℂ) * gaussSum ψ⁻¹ ZMod.stdAddChar * ψ (reduction p t * M₃))) =
      (p : ℂ) ^ 3 * gaussSum ψ⁻¹ ZMod.stdAddChar * ψ M₃ *
        ∑ a : ZMod p, ∑ c : ZMod p,
          principalAddChar χ (M₂ * (c / a)) * principalAddChar χ (-M₁ * c⁻¹) *
            (1 : DirichletCharacter ℂ p) a * (1 : DirichletCharacter ℂ p) c * ψ a := by
    rw [sum_reduction (fun a => ∑ u : ZMod (p ^ 2),
      principalAddChar χ (M₂ * (reduction p u / a)) * principalAddChar χ (-M₁ * (reduction p u)⁻¹) *
        (1 : DirichletCharacter ℂ p) a * (1 : DirichletCharacter ℂ p) (reduction p u) *
        ((p : ℂ) * gaussSum ψ⁻¹ ZMod.stdAddChar * ψ (a * M₃)))]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [sum_reduction (fun c => principalAddChar χ (M₂ * (c / a)) * principalAddChar χ (-M₁ * c⁻¹) *
      (1 : DirichletCharacter ℂ p) a * (1 : DirichletCharacter ℂ p) c *
        ((p : ℂ) * gaussSum ψ⁻¹ ZMod.stdAddChar * ψ (a * M₃)))]
    simp only [Finset.mul_sum, map_mul]
    apply Finset.sum_congr rfl
    intro c hc
    ring
  rw [hdouble, inverse_ratio_sum_factorization ψ (fun x => principalAddChar χ (M₂ * x))
    (fun y => principalAddChar χ (-M₁ * y))]
  dsimp [principalGauss]
  ring

theorem primitive_aux_ne_one (ψ : DirichletCharacter ℂ p) (hψ : ψ.IsPrimitive) : ψ ≠ 1 := by
  intro he
  rw [DirichletCharacter.isPrimitive_def, he, DirichletCharacter.conductor_one] at hψ
  exact (Fact.out : p.Prime).ne_one hψ.symm

theorem inverse_primitive {q : ℕ} (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) : χ⁻¹.IsPrimitive := by
  rwa [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv,
    ← DirichletCharacter.isPrimitive_def]

theorem norm_principalGauss_le (χ : DirichletCharacter ℂ (p ^ 2)) (hχ : χ.IsPrimitive)
    (ψ : DirichletCharacter ℂ p) (hψ : ψ.IsPrimitive) (a : ZMod p) :
    ‖principalGauss χ ψ a‖ ≤ Real.sqrt p := by
  by_cases ha : a = 0
  · rw [ha, principalGauss_zero χ ψ (primitive_aux_ne_one ψ hψ), norm_zero]
    exact Real.sqrt_nonneg _
  · exact le_of_eq (norm_principalGauss χ hχ ψ hψ a ha)

theorem pow_mul_sqrt (n : ℕ) : (p : ℝ) ^ n * Real.sqrt p = (p : ℝ) ^ ((n : ℝ) + 1 / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add (by exact_mod_cast (Fact.out : p.Prime).pos)]

/-- Sharp p^(7/2) upper bound in the complementary-modulus branch, including its zero case. -/
theorem norm_Hhat_r_increment_le (ψ : DirichletCharacter ℂ p) (hψ : ψ.IsPrimitive)
    (χ : DirichletCharacter ℂ (p ^ 2)) (hχ : χ.IsPrimitive) (R : ZMod p) (r : ℕ)
    (hr : (r : ZMod (p ^ 2)) = principalIncrement p R) :
    ‖Hhat (inducedAux ψ) χ 1 1 1 r‖ ≤ (p : ℝ) ^ (7 / 2 : ℝ) := by
  have hneg : ‖χ (-1)‖ = 1 := by simpa using DirichletCharacter.unit_norm_eq_one χ (-1 : (ZMod (p ^ 2))ˣ)
  rw [Hhat_r_increment ψ hψ χ R r hr]
  simp only [norm_mul, norm_pow, Complex.norm_natCast, norm_gaussSum_eq_sqrt ψ⁻¹ (inverse_primitive ψ hψ), hneg, mul_one]
  rw [norm_principalGauss χ hχ ψ hψ 1 one_ne_zero]
  calc
    _ ≤ (p : ℝ) ^ 2 * Real.sqrt p * Real.sqrt p * Real.sqrt p := by
      exact mul_le_mul_of_nonneg_left (norm_principalGauss_le χ hχ ψ hψ (-R)) (by positivity)
    _ = (p : ℝ) ^ 3 * Real.sqrt p := by
      have hs : Real.sqrt (p : ℝ) * Real.sqrt p = (p : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg p)
      calc
        _ = (p : ℝ) ^ 2 * (Real.sqrt p * Real.sqrt p) * Real.sqrt p := by ring
        _ = _ := by rw [hs]; ring
    _ = _ := by rw [pow_mul_sqrt]; norm_num

/-- Divisibility by p² forces zero in the complementary-modulus branch. -/
theorem Hhat_r_zero (ψ : DirichletCharacter ℂ p) (hψ : ψ.IsPrimitive)
    (χ : DirichletCharacter ℂ (p ^ 2)) (r : ℕ) (hr : (r : ZMod (p ^ 2)) = 0) :
    Hhat (inducedAux ψ) χ 1 1 1 r = 0 := by
  rw [Hhat_r_increment ψ hψ χ 0 r (by simpa only [map_zero] using hr), neg_zero,
    principalGauss_zero χ ψ (primitive_aux_ne_one ψ hψ), mul_zero]

/-- Sharp p^(9/2) bound when all three frequencies lie in the principal increment ideal. -/
theorem norm_Hhat_m_increments_le (ψ : DirichletCharacter ℂ p) (hψ : ψ.IsPrimitive)
    (χ : DirichletCharacter ℂ (p ^ 2)) (hχ : χ.IsPrimitive) (M₁ M₂ M₃ : ZMod p) :
    ‖Hhat (inducedAux ψ) χ (principalIncrement p M₁) (principalIncrement p M₂) (principalIncrement p M₃) 1‖ ≤
      (p : ℝ) ^ (9 / 2 : ℝ) := by
  rw [Hhat_m_increments ψ hψ χ M₁ M₂ M₃]
  simp only [norm_mul, norm_pow, Complex.norm_natCast, norm_gaussSum_eq_sqrt ψ⁻¹ (inverse_primitive ψ hψ)]
  calc
    _ ≤ (p : ℝ) ^ 3 * Real.sqrt p * 1 * Real.sqrt p * Real.sqrt p := by
      gcongr
      · exact ψ.norm_le_one M₃
      · exact norm_principalGauss_le χ hχ ψ⁻¹ (inverse_primitive ψ hψ) M₂
      · exact norm_principalGauss_le χ hχ ψ⁻¹ (inverse_primitive ψ hψ) (-M₁)
    _ = (p : ℝ) ^ 4 * Real.sqrt p := by
      have hs : Real.sqrt (p : ℝ) * Real.sqrt p = (p : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg p)
      calc
        _ = (p : ℝ) ^ 3 * (Real.sqrt p * Real.sqrt p) * Real.sqrt p := by ring
        _ = _ := by rw [hs]; ring
    _ = _ := by rw [pow_mul_sqrt]; norm_num

/-- Any zero principal frequency annihilates the all-divisible frequency branch. -/
theorem Hhat_m_increments_zero (ψ : DirichletCharacter ℂ p) (hψ : ψ.IsPrimitive)
    (χ : DirichletCharacter ℂ (p ^ 2)) (M₁ M₂ M₃ : ZMod p)
    (hM : M₁ = 0 ∨ M₂ = 0 ∨ M₃ = 0) :
    Hhat (inducedAux ψ) χ (principalIncrement p M₁) (principalIncrement p M₂) (principalIncrement p M₃) 1 = 0 := by
  rw [Hhat_m_increments ψ hψ χ M₁ M₂ M₃]
  rcases hM with h | h | h
  · rw [h, neg_zero, principalGauss_zero χ ψ⁻¹ (primitive_aux_ne_one ψ⁻¹ (inverse_primitive ψ hψ)), mul_zero]
  · rw [h, principalGauss_zero χ ψ⁻¹ (primitive_aux_ne_one ψ⁻¹ (inverse_primitive ψ hψ)), mul_zero, zero_mul]
  · rw [h, MulChar.map_zero, mul_zero, zero_mul, zero_mul]

/-- Every element whose reduction is zero is a principal increment. -/
theorem exists_increment (x : ZMod (p ^ 2)) (hx : reduction p x = 0) :
    ∃ a : ZMod p, x = principalIncrement p a := by
  obtain ⟨⟨a, b⟩, he⟩ := (digitsEquiv (p := p)).surjective x
  change liftDigit a + principalIncrement p b = x at he
  have ha := congrArg (reduction p) he
  simp only [map_add, reduction_liftDigit, reduction_increment, add_zero, hx] at ha
  refine ⟨b, ?_⟩
  simpa only [ha, liftDigit, ZMod.val_zero, Nat.cast_zero, zero_add] using he.symm

/-- Interchanging the first two frequencies inverts the main character. -/
theorem H_swap12 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (m₁ m₂ m₃ : ZMod q) (r : ℕ) : H χ m₁ m₂ m₃ r = H χ⁻¹ m₂ m₁ m₃ r := by
  unfold H
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro u hu
  simp only [inv_inv]
  rw [show -m₂ * u - m₁ * t + (r : ZMod q) * t * u =
    -m₁ * t - m₂ * u + (r : ZMod q) * u * t by ring]
  ring

theorem Hhat_swap12 {q : ℕ} [NeZero q] (ψ χ : DirichletCharacter ℂ q)
    (m₁ m₂ m₃ : ZMod q) (r : ℕ) : Hhat ψ χ m₁ m₂ m₃ r = Hhat ψ χ⁻¹ m₂ m₁ m₃ r := by
  unfold Hhat multiplicativeFourier
  simp_rw [H_swap12 χ]

/-- A nonunit second frequency and a unit third frequency force termwise zero. -/
theorem Hhat_zero_of_m₂_nonunit_m₃_unit (ψ : DirichletCharacter ℂ p)
    (χ : DirichletCharacter ℂ (p ^ 2)) (m₁ m₂ m₃ : ZMod (p ^ 2)) (r : ℕ)
    (h₂ : reduction p m₂ = 0) (h₃ : reduction p m₃ ≠ 0) :
    Hhat (inducedAux ψ) χ m₁ m₂ m₃ r = 0 := by
  rw [Hhat_eq_auxFourier]
  apply Finset.sum_eq_zero
  intro t ht
  apply Finset.sum_eq_zero
  intro u hu
  by_cases hz : reduction p t = 0
  · have hk : χ (t + m₂ * u) = 0 := character_eq_zero_of_reduction_eq_zero χ (by simp [hz, h₂])
    simp only [affineKernel, hk, zero_mul]
  · rw [auxFourier_eq_zero ψ _ (by simpa only [map_mul] using mul_ne_zero h₃ hz), mul_zero]

/-- If r and the product of the first two frequencies are nonunits, every kernel term vanishes. -/
theorem Hhat_zero_of_r_m₁m₂ (ψ : DirichletCharacter ℂ p)
    (χ : DirichletCharacter ℂ (p ^ 2)) (m₁ m₂ m₃ : ZMod (p ^ 2)) (r : ℕ)
    (hr : reduction p (r : ZMod (p ^ 2)) = 0) (hm : reduction p (m₁ * m₂) = 0) :
    Hhat (inducedAux ψ) χ m₁ m₂ m₃ r = 0 := by
  rw [Hhat_eq_auxFourier]
  apply Finset.sum_eq_zero
  intro t ht
  apply Finset.sum_eq_zero
  intro u hu
  have hk : χ⁻¹ ((r : ZMod (p ^ 2)) * t + m₁ * m₂) = 0 :=
    character_eq_zero_of_reduction_eq_zero χ⁻¹ (by rw [map_add, map_mul, hr, hm, zero_mul, zero_add])
  simp only [affineKernel, hk, mul_zero, zero_mul]

/-- If r and the third frequency are nonunits, primitive cancellation in the high digit of t applies. -/
theorem Hhat_zero_of_r_m₃ (ψ : DirichletCharacter ℂ p)
    (χ : DirichletCharacter ℂ (p ^ 2)) (hχ : χ.IsPrimitive)
    (m₁ m₂ m₃ : ZMod (p ^ 2)) (r : ℕ)
    (hr : reduction p (r : ZMod (p ^ 2)) = 0) (hm : reduction p m₃ = 0) :
    Hhat (inducedAux ψ) χ m₁ m₂ m₃ r = 0 := by
  rw [Hhat_eq_auxFourier, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro u hu
  rw [sum_digits]
  apply Finset.sum_eq_zero
  intro a ha
  have hrb (b : ZMod p) : (r : ZMod (p ^ 2)) * principalIncrement p b = 0 := by
    rw [mul_increment, hr, zero_mul, map_zero]
  have hmb (b : ZMod p) : m₃ * principalIncrement p b = 0 := by
    rw [mul_increment, hm, zero_mul, map_zero]
  simp only [affineKernel, mul_add, hrb, hmb, add_zero]
  have he (b : ZMod p) : liftDigit a + principalIncrement p b + m₂ * u =
      (liftDigit a + m₂ * u) + principalIncrement p b := by ring
  simp_rw [he]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
    sum_character_increment χ hχ, zero_mul, zero_mul, zero_mul, zero_mul]

/-- Common p-divisibility of r and the frequency product annihilates the intermediate coefficient. -/
theorem Hhat_zero_of_common_divisibility (ψ : DirichletCharacter ℂ p)
    (χ : DirichletCharacter ℂ (p ^ 2)) (hχ : χ.IsPrimitive)
    (m₁ m₂ m₃ : ZMod (p ^ 2)) (r : ℕ)
    (hr : reduction p (r : ZMod (p ^ 2)) = 0) (hm : reduction p (m₁ * m₂ * m₃) = 0) :
    Hhat (inducedAux ψ) χ m₁ m₂ m₃ r = 0 := by
  rw [map_mul] at hm
  rcases mul_eq_zero.mp hm with h | h
  · exact Hhat_zero_of_r_m₁m₂ ψ χ m₁ m₂ m₃ r hr h
  · exact Hhat_zero_of_r_m₃ ψ χ hχ m₁ m₂ m₃ r hr h

/-- The inverse character restricts to the negative principal-unit additive character. -/
theorem principalAddChar_inverse (χ : DirichletCharacter ℂ (p ^ 2)) (a : ZMod p) :
    principalAddChar χ⁻¹ a = principalAddChar χ (-a) := by
  rw [AddChar.map_neg_eq_inv]
  change χ⁻¹ (principalUnit p a) = (χ (principalUnit p a))⁻¹
  exact MulChar.inv_apply_eq_inv' _ _

/-- Different base residues make the primitive two-character fiber correlation vanish. -/
theorem sum_character_ratio_increment (χ : DirichletCharacter ℂ (p ^ 2)) (hχ : χ.IsPrimitive)
    (z w : ZMod (p ^ 2)) (hzw : reduction p z ≠ reduction p w) :
    (∑ b : ZMod p, χ (z + principalIncrement p b) * χ⁻¹ (w + principalIncrement p b)) = 0 := by
  by_cases hz : reduction p z = 0
  · apply Finset.sum_eq_zero
    intro b hb
    rw [character_eq_zero_of_reduction_eq_zero χ (by simp [hz]), zero_mul]
  by_cases hw : reduction p w = 0
  · apply Finset.sum_eq_zero
    intro b hb
    rw [character_eq_zero_of_reduction_eq_zero χ⁻¹ (by simp [hw]), mul_zero]
  obtain ⟨A, hA, hpar⟩ := principal_parameter χ hχ
  simp_rw [character_shift χ z hz, character_shift χ⁻¹ w hw, principalAddChar_inverse]
  have he (b : ZMod p) :
      (χ z * principalAddChar χ (b / reduction p z)) *
        (χ⁻¹ w * principalAddChar χ (-(b / reduction p w))) =
      (χ z * χ⁻¹ w) * ZMod.stdAddChar ((A * ((reduction p z)⁻¹ - (reduction p w)⁻¹)) * b) := by
    rw [show (χ z * principalAddChar χ (b / reduction p z)) *
        (χ⁻¹ w * principalAddChar χ (-(b / reduction p w))) =
      (χ z * χ⁻¹ w) * (principalAddChar χ (b / reduction p z) *
        principalAddChar χ (-(b / reduction p w))) by ring,
      ← AddChar.map_add_eq_mul, hpar]
    congr 2
    ring
  simp_rw [he]
  rw [← Finset.mul_sum, PrimeSquare.stdAddChar_sum,
    ite_eq_right (mul_ne_zero hA (sub_ne_zero.mpr (inv_injective.ne hzw))), mul_zero]

/-- With unit m₂, high-digit t cancellation annihilates every residue-weighted affine sum. -/
theorem sum_affineKernel_of_m₂_unit (χ : DirichletCharacter ℂ (p ^ 2)) (hχ : χ.IsPrimitive)
    (m₁ m₂ : ZMod (p ^ 2)) (h₂ : reduction p m₂ ≠ 0) (F : ZMod p → ℂ) :
    (∑ t : ZMod (p ^ 2), ∑ u : ZMod (p ^ 2), affineKernel χ m₁ m₂ 1 t u * F (reduction p t)) = 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro u hu
  by_cases hum : reduction p u = reduction p m₁
  · have hz : χ (-m₁ + u) = 0 := character_eq_zero_of_reduction_eq_zero χ (by simp [hum])
    simp only [affineKernel, one_mul, hz, mul_zero, zero_mul, Finset.sum_const_zero]
  · rw [sum_digits]
    apply Finset.sum_eq_zero
    intro a ha
    simp only [affineKernel, one_mul, map_add, reduction_liftDigit, reduction_increment, add_zero]
    have he (b : ZMod p) (v : ZMod (p ^ 2)) :
        liftDigit a + principalIncrement p b + v = (liftDigit a + v) + principalIncrement p b := by ring
    simp_rw [he]
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
    have hne : reduction p (liftDigit a + m₂ * u) ≠ reduction p (liftDigit a + m₁ * m₂) := by
      simp only [map_add, reduction_liftDigit, map_mul, ne_eq, add_right_inj]
      intro heq
      apply hum
      apply mul_left_cancel₀ h₂
      simpa only [mul_comm (reduction p m₁)] using heq
    rw [sum_character_ratio_increment χ hχ _ _ hne, zero_mul, zero_mul, zero_mul]

/-- A principal third frequency and a unit second frequency give zero. -/
theorem Hhat_zero_of_m₂_unit_m₃_nonunit (ψ : DirichletCharacter ℂ p) (hψ : ψ.IsPrimitive)
    (χ : DirichletCharacter ℂ (p ^ 2)) (hχ : χ.IsPrimitive)
    (m₁ m₂ m₃ : ZMod (p ^ 2)) (h₂ : reduction p m₂ ≠ 0) (h₃ : reduction p m₃ = 0) :
    Hhat (inducedAux ψ) χ m₁ m₂ m₃ 1 = 0 := by
  obtain ⟨M₃, rfl⟩ := exists_increment m₃ h₃
  rw [Hhat_eq_auxFourier]
  simp only [Nat.cast_one]
  simp_rw [mul_comm (principalIncrement p M₃), mul_increment, auxFourier_increment ψ hψ]
  exact sum_affineKernel_of_m₂_unit χ hχ m₁ m₂ h₂
    (fun a => (p : ℂ) * gaussSum ψ⁻¹ ZMod.stdAddChar * ψ (a * M₃))

/-- On the nonunit frequency-product locus, nonzero coefficients have all three frequencies nonunit. -/
theorem Hhat_nonzero_reductions (ψ : DirichletCharacter ℂ p) (hψ : ψ.IsPrimitive)
    (χ : DirichletCharacter ℂ (p ^ 2)) (hχ : χ.IsPrimitive)
    (m₁ m₂ m₃ : ZMod (p ^ 2)) (hm : reduction p (m₁ * m₂ * m₃) = 0)
    (hn : Hhat (inducedAux ψ) χ m₁ m₂ m₃ 1 ≠ 0) :
    reduction p m₁ = 0 ∧ reduction p m₂ = 0 ∧ reduction p m₃ = 0 := by
  have h₃ : reduction p m₃ = 0 := by
    by_contra h₃
    have hp12 : reduction p m₁ * reduction p m₂ = 0 := by
      have hm' : (reduction p m₁ * reduction p m₂) * reduction p m₃ = 0 := by
        simpa only [map_mul] using hm
      exact (mul_eq_zero.mp hm').resolve_right h₃
    rcases mul_eq_zero.mp hp12 with h₁ | h₂
    · apply hn
      rw [Hhat_swap12]
      exact Hhat_zero_of_m₂_nonunit_m₃_unit ψ χ⁻¹ m₂ m₁ m₃ 1 h₁ h₃
    · exact hn (Hhat_zero_of_m₂_nonunit_m₃_unit ψ χ m₁ m₂ m₃ 1 h₂ h₃)
  have h₂ : reduction p m₂ = 0 := by
    by_contra h₂
    exact hn (Hhat_zero_of_m₂_unit_m₃_nonunit ψ hψ χ hχ m₁ m₂ m₃ h₂ h₃)
  have h₁ : reduction p m₁ = 0 := by
    by_contra h₁
    apply hn
    rw [Hhat_swap12]
    exact Hhat_zero_of_m₂_unit_m₃_nonunit ψ hψ χ⁻¹ (inverse_primitive χ hχ) m₂ m₁ m₃ h₁ h₃
  exact ⟨h₁, h₂, h₃⟩

/-- Nonzero coefficients require nonzero principal increments in each frequency. -/
theorem Hhat_frequency_support (ψ : DirichletCharacter ℂ p) (hψ : ψ.IsPrimitive)
    (χ : DirichletCharacter ℂ (p ^ 2)) (hχ : χ.IsPrimitive)
    (m₁ m₂ m₃ : ZMod (p ^ 2)) (hm : reduction p (m₁ * m₂ * m₃) = 0)
    (hn : Hhat (inducedAux ψ) χ m₁ m₂ m₃ 1 ≠ 0) :
    (reduction p m₁ = 0 ∧ m₁ ≠ 0) ∧ (reduction p m₂ = 0 ∧ m₂ ≠ 0) ∧
      (reduction p m₃ = 0 ∧ m₃ ≠ 0) := by
  obtain ⟨h₁, h₂, h₃⟩ := Hhat_nonzero_reductions ψ hψ χ hχ m₁ m₂ m₃ hm hn
  obtain ⟨M₁, rfl⟩ := exists_increment m₁ h₁
  obtain ⟨M₂, rfl⟩ := exists_increment m₂ h₂
  obtain ⟨M₃, rfl⟩ := exists_increment m₃ h₃
  have hz : ¬ (M₁ = 0 ∨ M₂ = 0 ∨ M₃ = 0) := fun h => hn (Hhat_m_increments_zero ψ hψ χ M₁ M₂ M₃ h)
  have hinc (a : ZMod p) (h : a ≠ 0) : principalIncrement p a ≠ 0 := by
    intro ha
    apply h
    exact (increment_injective (p := p)) (by simpa only [map_zero] using ha)
  exact ⟨⟨h₁, hinc M₁ (fun h => hz (Or.inl h))⟩,
    ⟨h₂, hinc M₂ (fun h => hz (Or.inr (Or.inl h)))⟩,
    ⟨h₃, hinc M₃ (fun h => hz (Or.inr (Or.inr h)))⟩⟩

/-- The full nonunit frequency-product branch satisfies the sharp p^(9/2) bound. -/
theorem norm_Hhat_frequency_product_le (ψ : DirichletCharacter ℂ p) (hψ : ψ.IsPrimitive)
    (χ : DirichletCharacter ℂ (p ^ 2)) (hχ : χ.IsPrimitive)
    (m₁ m₂ m₃ : ZMod (p ^ 2)) (hm : reduction p (m₁ * m₂ * m₃) = 0) :
    ‖Hhat (inducedAux ψ) χ m₁ m₂ m₃ 1‖ ≤ (p : ℝ) ^ (9 / 2 : ℝ) := by
  by_cases hn : Hhat (inducedAux ψ) χ m₁ m₂ m₃ 1 = 0
  · rw [hn, norm_zero]
    positivity
  obtain ⟨h₁, h₂, h₃⟩ := Hhat_nonzero_reductions ψ hψ χ hχ m₁ m₂ m₃ hm hn
  obtain ⟨M₁, rfl⟩ := exists_increment m₁ h₁
  obtain ⟨M₂, rfl⟩ := exists_increment m₂ h₂
  obtain ⟨M₃, rfl⟩ := exists_increment m₃ h₃
  exact norm_Hhat_m_increments_le ψ hψ χ hχ M₁ M₂ M₃

/-- Reduction of a natural number detects divisibility by p. -/
theorem reduction_natCast_eq_zero_iff (n : ℕ) :
    reduction p (n : ZMod (p ^ 2)) = 0 ↔ p ∣ n := by
  rw [map_natCast]
  exact ZMod.natCast_eq_zero_iff n p

/-- The complementary-modulus estimate in the natural-number variables of the paper. -/
theorem norm_Hhat_r_dvd_le (ψ : DirichletCharacter ℂ p) (hψ : ψ.IsPrimitive)
    (χ : DirichletCharacter ℂ (p ^ 2)) (hχ : χ.IsPrimitive) (r : ℕ) (hr : p ∣ r) :
    ‖Hhat (inducedAux ψ) χ 1 1 1 r‖ ≤ (p : ℝ) ^ (7 / 2 : ℝ) := by
  obtain ⟨R, hR⟩ := exists_increment (r : ZMod (p ^ 2)) ((reduction_natCast_eq_zero_iff r).mpr hr)
  exact norm_Hhat_r_increment_le ψ hψ χ hχ R r hR

/-- The complementary-modulus branch vanishes unless p divides r exactly once. -/
theorem Hhat_r_support (ψ : DirichletCharacter ℂ p) (hψ : ψ.IsPrimitive)
    (χ : DirichletCharacter ℂ (p ^ 2)) (r : ℕ) (hr : p ∣ r)
    (hn : Hhat (inducedAux ψ) χ 1 1 1 r ≠ 0) : p ∣ r ∧ ¬ p ^ 2 ∣ r := by
  refine ⟨hr, fun h => hn (Hhat_r_zero ψ hψ χ r ?_)⟩
  exact (ZMod.natCast_eq_zero_iff r (p ^ 2)).mpr h

/-- The frequency bound in the natural-number variables of the paper. -/
theorem norm_Hhat_nat_frequencies_le (ψ : DirichletCharacter ℂ p) (hψ : ψ.IsPrimitive)
    (χ : DirichletCharacter ℂ (p ^ 2)) (hχ : χ.IsPrimitive)
    (m₁ m₂ m₃ : ℕ) (hm : p ∣ m₁ * m₂ * m₃) :
    ‖Hhat (inducedAux ψ) χ m₁ m₂ m₃ 1‖ ≤ (p : ℝ) ^ (9 / 2 : ℝ) := by
  apply norm_Hhat_frequency_product_le ψ hψ χ hχ
  simpa only [Nat.cast_mul] using (reduction_natCast_eq_zero_iff (m₁ * m₂ * m₃)).mpr hm

/-- Nonzero natural frequency coefficients require valuation exactly one in every frequency. -/
theorem Hhat_nat_frequency_support (ψ : DirichletCharacter ℂ p) (hψ : ψ.IsPrimitive)
    (χ : DirichletCharacter ℂ (p ^ 2)) (hχ : χ.IsPrimitive)
    (m₁ m₂ m₃ : ℕ) (hm : p ∣ m₁ * m₂ * m₃)
    (hn : Hhat (inducedAux ψ) χ m₁ m₂ m₃ 1 ≠ 0) :
    (p ∣ m₁ ∧ ¬ p ^ 2 ∣ m₁) ∧ (p ∣ m₂ ∧ ¬ p ^ 2 ∣ m₂) ∧ (p ∣ m₃ ∧ ¬ p ^ 2 ∣ m₃) := by
  have h := Hhat_frequency_support ψ hψ χ hχ m₁ m₂ m₃
    (by simpa only [Nat.cast_mul] using (reduction_natCast_eq_zero_iff (m₁ * m₂ * m₃)).mpr hm) hn
  simpa only [reduction_natCast_eq_zero_iff, ne_eq, ZMod.natCast_eq_zero_iff] using h

/-- The common-divisibility zero branch in natural-number variables. -/
theorem Hhat_nat_common_divisibility_zero (ψ : DirichletCharacter ℂ p)
    (χ : DirichletCharacter ℂ (p ^ 2)) (hχ : χ.IsPrimitive)
    (m₁ m₂ m₃ r : ℕ) (hr : p ∣ r) (hm : p ∣ m₁ * m₂ * m₃) :
    Hhat (inducedAux ψ) χ m₁ m₂ m₃ r = 0 := by
  apply Hhat_zero_of_common_divisibility ψ χ hχ _ _ _ r ((reduction_natCast_eq_zero_iff r).mpr hr)
  simpa only [Nat.cast_mul] using (reduction_natCast_eq_zero_iff (m₁ * m₂ * m₃)).mpr hm

/-- The actual intermediate-conductor local double sum of Annals Conjecture 6.6, equation (6.4), specialized to k=2,j=1. -/
def intermediateLocalSum (ψ : DirichletCharacter ℂ p) (χ : DirichletCharacter ℂ (p ^ 2)) : ℂ :=
  ∑ u : ZMod p, ∑ y : ZMod p,
    ψ (u * y) * χ (1 + principalIncrement p y) * χ (1 - principalIncrement p u) *
      χ⁻¹ (1 + principalIncrement p u * principalIncrement p y)

/-- At p² the mixed principal increments vanish, and the actual local sum separates into two Gauss sums. -/
theorem intermediateLocalSum_factorization (ψ : DirichletCharacter ℂ p)
    (χ : DirichletCharacter ℂ (p ^ 2)) :
    intermediateLocalSum ψ χ = principalGauss χ ψ 1 * principalGauss χ ψ (-1) := by
  unfold intermediateLocalSum principalGauss
  simp only [principalIncrement_mul, add_zero, map_one, mul_one, map_mul, one_mul]
  have hp (a : ZMod p) : χ (1 + principalIncrement p a) = principalAddChar χ a := rfl
  have hn (a : ZMod p) : χ (1 - principalIncrement p a) = principalAddChar χ (-a) := by
    change χ (1 - principalIncrement p a) = χ (1 + principalIncrement p (-a))
    rw [map_neg, sub_eq_add_neg]
  simp_rw [hp, hn]
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro y hy
  simp only [neg_one_mul]
  ring

/-- Exact p norm in Annals Conjecture 6.6 for the prime-square intermediate-conductor case. -/
theorem norm_intermediateLocalSum (ψ : DirichletCharacter ℂ p) (hψ : ψ.IsPrimitive)
    (χ : DirichletCharacter ℂ (p ^ 2)) (hχ : χ.IsPrimitive) :
    ‖intermediateLocalSum ψ χ‖ = (p : ℝ) := by
  rw [intermediateLocalSum_factorization, norm_mul,
    norm_principalGauss χ hχ ψ hψ 1 one_ne_zero,
    norm_principalGauss χ hχ ψ hψ (-1) (neg_ne_zero.mpr one_ne_zero)]
  exact Real.mul_self_sqrt (Nat.cast_nonneg p)

end DirichletWeylBound.CompleteCharacterSumIntermediate
