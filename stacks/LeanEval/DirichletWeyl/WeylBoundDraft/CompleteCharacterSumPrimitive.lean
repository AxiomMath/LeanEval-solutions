module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompleteCharacterSumFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompleteCharacterSumTrivial
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeSquareSum

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.CompleteCharacterSumPrimitive

open Complex CompleteCharacterSumH CompleteCharacterSumFourier CompleteCharacterSumTrivial
  CompleteCharacterSumEvaluation

/-- Primitive Fourier reciprocity exchanges the two affine frequencies. -/
theorem affine_fourier_reciprocity {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (a b r : ZMod q) :
    (∑ t : ZMod q, χ t * χ⁻¹ (r * t + b) * ZMod.stdAddChar (a * t)) =
      ∑ x : ZMod q, χ x * χ⁻¹ (r * x + a) * ZMod.stdAddChar (b * x) := by
  apply mul_left_cancel₀ (primitive_gauss_ne_zero χ hχ)
  calc
    _ = ∑ t : ZMod q, χ t * ZMod.stdAddChar (a * t) *
        ∑ x : ZMod q, χ x * ZMod.stdAddChar ((r * t + b) * x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      rw [primitive_positive_fourier χ hχ]
      ring
    _ = ∑ x : ZMod q, χ x * ZMod.stdAddChar (b * x) *
        ∑ t : ZMod q, χ t * ZMod.stdAddChar ((r * x + a) * t) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro t ht
      rw [show (r * t + b) * x = r * x * t + b * x by ring,
        show (r * x + a) * t = a * t + r * x * t by ring]
      simp only [AddChar.map_add_eq_mul]
      ring
    _ = _ := by
      simp_rw [primitive_positive_fourier χ hχ]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      ring

/-- The first two frequencies exchange upon inverting the main character. -/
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

/-- Exact H symmetry in its last two frequencies, for an arbitrary complementary modulus. -/
theorem H_swap23 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (m₁ m₂ m₃ : ZMod q) (r : ℕ) : H χ m₁ m₂ m₃ r = H χ m₁ m₃ m₂ r := by
  rw [H, H_eq_affine_sum]
  apply Finset.sum_congr rfl
  intro u hu
  calc
    _ = (χ⁻¹ u * χ (-m₁ + (r : ZMod q) * u) * ZMod.stdAddChar (-m₂ * m₃ * u)) *
        ∑ t : ZMod q, χ t * χ⁻¹ ((r : ZMod q) * t + -m₂) *
          ZMod.stdAddChar ((m₃ * (-m₁ + (r : ZMod q) * u)) * t) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      rw [show m₃ * (-m₁ * t - m₂ * u + (r : ZMod q) * u * t) =
        -m₂ * m₃ * u + (m₃ * (-m₁ + (r : ZMod q) * u)) * t by ring,
        AddChar.map_add_eq_mul, add_comm (-m₂)]
      ring
    _ = _ := by
      rw [affine_fourier_reciprocity χ hχ]
      rw [← Equiv.sum_comp ((Equiv.neg (ZMod q)).trans (Equiv.addRight (-m₃ * u)))]
      simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      have h₁ : -t + -m₃ * u = (-1) * (t + m₃ * u) := by ring
      have h₂ : (r : ZMod q) * (-t + -m₃ * u) + m₃ * (-m₁ + (r : ZMod q) * u) =
        (-1) * ((r : ZMod q) * t + m₁ * m₃) := by ring
      rw [h₂, h₁, map_mul χ, map_mul χ⁻¹]
      have hc : χ (-1) * χ⁻¹ (-1) = 1 := by
        rw [character_mul_inverse, MulChar.one_apply (isUnit_one.neg)]
      have he : ZMod.stdAddChar (-m₂ * m₃ * u) *
          ZMod.stdAddChar (-m₂ * ((-1) * (t + m₃ * u))) = ZMod.stdAddChar (m₂ * t) := by
        rw [← AddChar.map_add_eq_mul]
        congr 1
        ring
      calc
        _ = (χ (-1) * χ⁻¹ (-1)) *
          (χ (t + m₃ * u) * χ⁻¹ ((r : ZMod q) * t + m₁ * m₃) * χ⁻¹ u * χ (-m₁ + (r : ZMod q) * u)) *
          (ZMod.stdAddChar (-m₂ * m₃ * u) * ZMod.stdAddChar (-m₂ * ((-1) * (t + m₃ * u)))) := by ring
        _ = _ := by rw [hc, he, one_mul]

/-- Moving a unit multiplier between the second and third frequencies preserves H. -/
theorem H_move_unit {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (m₁ m₂ m₃ : ZMod q) (r : ℕ) (v : (ZMod q)ˣ) :
    H χ m₁ (m₂ * (v : ZMod q)) m₃ r = H χ m₁ m₂ (m₃ * (v : ZMod q)) r := by
  rw [H, H]
  apply Finset.sum_congr rfl
  intro u hu
  rw [← Equiv.sum_comp (Units.mulLeft v)]
  simp only [Units.mulLeft_apply]
  apply Finset.sum_congr rfl
  intro t ht
  have ha : -(m₂ * (v : ZMod q)) + (r : ZMod q) * ((v : ZMod q) * t) =
      (v : ZMod q) * (-m₂ + (r : ZMod q) * t) := by ring
  have he : m₃ * (-m₁ * ((v : ZMod q) * t) - m₂ * (v : ZMod q) * u +
      (r : ZMod q) * u * ((v : ZMod q) * t)) =
      m₃ * (v : ZMod q) * (-m₁ * t - m₂ * u + (r : ZMod q) * u * t) := by ring
  rw [ha, he, map_mul, map_mul]
  have hc : χ (v : ZMod q) * χ⁻¹ (v : ZMod q) = 1 := by
    rw [character_mul_inverse, MulChar.one_apply_coe]
  calc
    _ = (χ (v : ZMod q) * χ⁻¹ (v : ZMod q)) *
      (χ t * χ⁻¹ u * χ⁻¹ (-m₂ + (r : ZMod q) * t) * χ (-m₁ + (r : ZMod q) * u) *
        ZMod.stdAddChar (m₃ * (v : ZMod q) * (-m₁ * t - m₂ * u + (r : ZMod q) * u * t))) := by ring
    _ = _ := by rw [hc, one_mul]

theorem Hhat_swap12 {q : ℕ} [NeZero q] (ψ χ : DirichletCharacter ℂ q)
    (m₁ m₂ m₃ : ZMod q) (r : ℕ) : Hhat ψ χ m₁ m₂ m₃ r = Hhat ψ χ⁻¹ m₂ m₁ m₃ r := by
  unfold Hhat multiplicativeFourier
  simp_rw [H_swap12 χ]

/-- The exact Fourier coefficient inherits symmetry in its last two frequencies. -/
theorem Hhat_swap23 {q : ℕ} [NeZero q] (ψ χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (m₁ m₂ m₃ : ZMod q) (r : ℕ) : Hhat ψ χ m₁ m₂ m₃ r = Hhat ψ χ m₁ m₃ m₂ r := by
  unfold Hhat
  rw [multiplicativeFourier_eq_sum_units, multiplicativeFourier_eq_sum_units]
  apply Finset.sum_congr rfl
  intro v hv
  rw [H_swap23 χ hχ, H_move_unit]

/-- A primitive character is orthogonal to any weight factoring through multiplication by a nonunit. -/
theorem primitive_weighted_nonunit_sum {q : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) (r : ZMod q) (hr : ¬ IsUnit r)
    (F : ZMod q → ℂ) : (∑ u : ZMod q, ψ u * F (r * u)) = 0 := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne q) : (q : ℂ) ≠ 0)
  rw [mul_zero]
  have hF (a : ZMod q) : (q : ℂ) * F a = ∑ v : ZMod q, ZMod.dft F v * ZMod.stdAddChar (v * a) := by
    have h := congrFun (ZMod.dft_dft F) (-a)
    rw [ZMod.dft_apply] at h
    simp only [neg_neg, smul_eq_mul, mul_neg] at h
    simpa only [mul_comm] using h.symm
  calc
    _ = ∑ u : ZMod q, ψ u * ((q : ℂ) * F (r * u)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      ring
    _ = ∑ v : ZMod q, ZMod.dft F v * ∑ u : ZMod q, ψ u * ZMod.stdAddChar ((v * r) * u) := by
      simp_rw [hF]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v hv
      apply Finset.sum_congr rfl
      intro u hu
      rw [mul_assoc v r u]
      ring
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      rw [primitive_positive_fourier ψ hψ, ψ⁻¹.map_nonunit (fun h => hr (IsUnit.mul_iff.mp h).2), mul_zero, mul_zero]

/-- Unit rescaling in the affine variable exposes the auxiliary character in the other variable. -/
theorem affineKernel_unit_rescale {q : ℕ} (ψ χ : DirichletCharacter ℂ q)
    (m₁ m₂ m₃ r t : ZMod q) (u : (ZMod q)ˣ) :
    affineKernel χ m₁ m₂ r ((u : ZMod q) * t) (u : ZMod q) * ψ (m₃ * ((u : ZMod q) * t)) =
      (χ (t + m₂) * ψ (m₃ * t)) *
        (ψ (u : ZMod q) * (χ⁻¹ ((r * (u : ZMod q)) * t + m₁ * m₂) * χ (-m₁ + r * (u : ZMod q)))) := by
  unfold affineKernel
  rw [show (u : ZMod q) * t + m₂ * (u : ZMod q) = (u : ZMod q) * (t + m₂) by ring,
    show m₃ * ((u : ZMod q) * t) = (u : ZMod q) * (m₃ * t) by ring,
    map_mul χ, map_mul ψ]
  have hc : χ (u : ZMod q) * χ⁻¹ (u : ZMod q) = 1 := by
    rw [character_mul_inverse, MulChar.one_apply_coe]
  rw [← mul_assoc r (u : ZMod q) t]
  calc
    _ = (χ (u : ZMod q) * χ⁻¹ (u : ZMod q)) *
      ((χ (t + m₂) * ψ (m₃ * t)) * (ψ (u : ZMod q) *
        (χ⁻¹ ((r * (u : ZMod q)) * t + m₁ * m₂) * χ (-m₁ + r * (u : ZMod q))))) := by ring
    _ = _ := by rw [hc, one_mul]

/-- Exact alternate primitive Hhat expansion adapted to cancellation along multiplication fibers. -/
theorem Hhat_eq_fiber_sum {q : ℕ} [NeZero q]
    (ψ χ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive)
    (m₁ m₂ m₃ : ZMod q) (r : ℕ) :
    Hhat ψ χ m₁ m₂ m₃ r = gaussSum ψ⁻¹ ZMod.stdAddChar *
      ∑ t : ZMod q, (χ (t + m₂) * ψ (m₃ * t)) *
        ∑ u : ZMod q, ψ u * (χ⁻¹ (((r : ZMod q) * u) * t + m₁ * m₂) * χ (-m₁ + (r : ZMod q) * u)) := by
  rw [Hhat_eq_gaussSum_affine ψ χ hψ]
  change _ * weightedAffineSum χ m₁ m₂ (r : ZMod q) (fun t => ψ (m₃ * t)) = _
  rw [weightedAffineSum_eq_units]
  congr 1
  calc
    _ = ∑ u : (ZMod q)ˣ, ∑ t : ZMod q, (χ (t + m₂) * ψ (m₃ * t)) *
        (ψ (u : ZMod q) * (χ⁻¹ (((r : ZMod q) * (u : ZMod q)) * t + m₁ * m₂) * χ (-m₁ + (r : ZMod q) * (u : ZMod q)))) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [← Equiv.sum_comp (Units.mulLeft u)]
      simp only [Units.mulLeft_apply, affineKernel_unit_rescale]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t ht
      rw [← Finset.mul_sum]
      congr 1
      apply sum_units_eq_sum (fun u : ZMod q => ψ u *
        (χ⁻¹ (((r : ZMod q) * u) * t + m₁ * m₂) * χ (-m₁ + (r : ZMod q) * u)))
      intro u hu
      rw [ψ.map_nonunit hu, zero_mul]

/-- Every nonunit complementary modulus annihilates the primitive auxiliary coefficient. -/
theorem Hhat_zero_of_r_nonunit {q : ℕ} [NeZero q]
    (ψ χ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive)
    (m₁ m₂ m₃ : ZMod q) (r : ℕ) (hr : ¬ IsUnit (r : ZMod q)) :
    Hhat ψ χ m₁ m₂ m₃ r = 0 := by
  rw [Hhat_eq_fiber_sum ψ χ hψ]
  have hz (t : ZMod q) : (∑ u : ZMod q, ψ u *
      (χ⁻¹ (((r : ZMod q) * u) * t + m₁ * m₂) * χ (-m₁ + (r : ZMod q) * u))) = 0 :=
    primitive_weighted_nonunit_sum ψ hψ (r : ZMod q) hr
      (fun a => χ⁻¹ (a * t + m₁ * m₂) * χ (-m₁ + a))
  simp only [hz, mul_zero, Finset.sum_const_zero]

/-- A nonunit third frequency annihilates the primitive auxiliary coefficient. -/
theorem Hhat_zero_of_m₃_nonunit {q : ℕ} [NeZero q]
    (ψ χ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive)
    (m₁ m₂ m₃ : ZMod q) (r : ℕ) (h₃ : ¬ IsUnit m₃) :
    Hhat ψ χ m₁ m₂ m₃ r = 0 := by
  rw [Hhat_eq_gaussSum_affine ψ χ hψ]
  have hz (t : ZMod q) : ψ (m₃ * t) = 0 := ψ.map_nonunit (fun h => h₃ (IsUnit.mul_iff.mp h).1)
  simp only [hz, mul_zero, Finset.sum_const_zero]

/-- A nonunit second frequency annihilates the coefficient by the exact frequency symmetry. -/
theorem Hhat_zero_of_m₂_nonunit {q : ℕ} [NeZero q]
    (ψ χ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) (hχ : χ.IsPrimitive)
    (m₁ m₂ m₃ : ZMod q) (r : ℕ) (h₂ : ¬ IsUnit m₂) :
    Hhat ψ χ m₁ m₂ m₃ r = 0 := by
  rw [Hhat_swap23 ψ χ hχ]
  exact Hhat_zero_of_m₃_nonunit ψ χ hψ m₁ m₃ m₂ r h₂

/-- A nonunit first frequency annihilates the coefficient after inverting the primitive main character. -/
theorem Hhat_zero_of_m₁_nonunit {q : ℕ} [NeZero q]
    (ψ χ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) (hχ : χ.IsPrimitive)
    (m₁ m₂ m₃ : ZMod q) (r : ℕ) (h₁ : ¬ IsUnit m₁) :
    Hhat ψ χ m₁ m₂ m₃ r = 0 := by
  have hi : χ⁻¹.IsPrimitive := by
    rwa [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv,
      ← DirichletCharacter.isPrimitive_def]
  rw [Hhat_swap12]
  exact Hhat_zero_of_m₂_nonunit ψ χ⁻¹ hψ hi m₂ m₁ m₃ r h₁

/-- Primitive auxiliary and main characters force complete unit support, for arbitrary nonzero modulus. -/
theorem Hhat_support {q : ℕ} [NeZero q]
    (ψ χ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) (hχ : χ.IsPrimitive)
    (m₁ m₂ m₃ : ZMod q) (r : ℕ) (hn : Hhat ψ χ m₁ m₂ m₃ r ≠ 0) :
    IsUnit (m₁ * m₂ * m₃ * (r : ZMod q)) := by
  have h₁ : IsUnit m₁ := by by_contra h; exact hn (Hhat_zero_of_m₁_nonunit ψ χ hψ hχ m₁ m₂ m₃ r h)
  have h₂ : IsUnit m₂ := by by_contra h; exact hn (Hhat_zero_of_m₂_nonunit ψ χ hψ hχ m₁ m₂ m₃ r h)
  have h₃ : IsUnit m₃ := by by_contra h; exact hn (Hhat_zero_of_m₃_nonunit ψ χ hψ m₁ m₂ m₃ r h)
  have hr : IsUnit (r : ZMod q) := by by_contra h; exact hn (Hhat_zero_of_r_nonunit ψ χ hψ m₁ m₂ m₃ r h)
  exact ((h₁.mul h₂).mul h₃).mul hr

/-- Natural-number form of Lemma 6.4 support, valid for every nonzero modulus. -/
theorem Hhat_nat_support {q : ℕ} [NeZero q]
    (ψ χ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) (hχ : χ.IsPrimitive)
    (m₁ m₂ m₃ r : ℕ) (hn : Hhat ψ χ m₁ m₂ m₃ r ≠ 0) :
    Nat.Coprime (m₁ * m₂ * m₃ * r) q := by
  apply (ZMod.isUnit_iff_coprime (m₁ * m₂ * m₃ * r) q).mp
  simpa only [Nat.cast_mul] using Hhat_support ψ χ hψ hχ m₁ m₂ m₃ r hn

/-- Primitive Hhat depends multiplicatively on its third frequency. -/
theorem Hhat_third_frequency {q : ℕ} [NeZero q]
    (ψ χ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive)
    (m₁ m₂ m₃ : ZMod q) (r : ℕ) :
    Hhat ψ χ m₁ m₂ m₃ r = ψ m₃ * Hhat ψ χ m₁ m₂ 1 r := by
  rw [Hhat_eq_gaussSum_affine ψ χ hψ, Hhat_eq_gaussSum_affine ψ χ hψ]
  simp only [map_mul, one_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro u hu
  ring

/-- Scaling the first two unit frequencies multiplies Hhat by the auxiliary character of their product. -/
theorem Hhat_scale_frequencies {q : ℕ} [NeZero q]
    (ψ χ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive)
    (a b : (ZMod q)ˣ) (m₃ : ZMod q) (r : ℕ) :
    Hhat ψ χ (a : ZMod q) (b : ZMod q) m₃ r =
      ψ ((a : ZMod q) * (b : ZMod q)) * Hhat ψ χ 1 1 m₃ r := by
  rw [Hhat_eq_gaussSum_affine ψ χ hψ, Hhat_eq_gaussSum_affine ψ χ hψ]
  change _ * (∑ t : ZMod q, ∑ u : ZMod q, affineKernel χ a b (r : ZMod q) t u * ψ (m₃ * t)) =
    _ * (_ * (∑ t : ZMod q, ∑ u : ZMod q, affineKernel χ 1 1 (r : ZMod q) t u * ψ (m₃ * t)))
  rw [← Equiv.sum_comp (Units.mulLeft (a * b))]
  simp only [Units.mulLeft_apply, Units.val_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← Equiv.sum_comp (Units.mulLeft a)]
  simp only [Units.mulLeft_apply, affineKernel_scale_frequencies]
  apply Finset.sum_congr rfl
  intro u hu
  rw [show m₃ * ((a : ZMod q) * (b : ZMod q) * t) =
    ((a : ZMod q) * (b : ZMod q)) * (m₃ * t) by ring, map_mul ψ]
  ring

/-- Inverting a unit complementary modulus normalizes the affine kernel. -/
theorem affineKernel_scale_r {q : ℕ} (χ : DirichletCharacter ℂ q)
    (d : (ZMod q)ˣ) (t u : ZMod q) :
    affineKernel χ 1 1 (d : ZMod q) ((↑(d⁻¹) : ZMod q) * t) ((↑(d⁻¹) : ZMod q) * u) =
      affineKernel χ 1 1 1 t u := by
  unfold affineKernel
  simp only [one_mul, mul_one]
  rw [show (↑(d⁻¹) : ZMod q) * t + (↑(d⁻¹) : ZMod q) * u =
    (↑(d⁻¹) : ZMod q) * (t + u) by ring]
  rw [← mul_assoc (d : ZMod q), d.mul_inv, one_mul,
    ← mul_assoc (d : ZMod q), d.mul_inv, one_mul, map_mul χ, map_mul χ⁻¹]
  have hc : χ (↑(d⁻¹) : ZMod q) * χ⁻¹ (↑(d⁻¹) : ZMod q) = 1 := by
    rw [character_mul_inverse, MulChar.one_apply_coe]
  calc
    _ = (χ (↑(d⁻¹) : ZMod q) * χ⁻¹ (↑(d⁻¹) : ZMod q)) *
      (χ (t + u) * χ⁻¹ (t + 1) * χ⁻¹ u * χ (-1 + u)) := by ring
    _ = _ := by rw [hc, one_mul]

/-- Unit complementary-modulus normalization has the reciprocal auxiliary character factor. -/
theorem Hhat_scale_r {q : ℕ} [NeZero q]
    (ψ χ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive)
    (m₃ : ZMod q) (r : ℕ) (d : (ZMod q)ˣ) (hr : (r : ZMod q) = d) :
    Hhat ψ χ 1 1 m₃ r = ψ (↑(d⁻¹) : ZMod q) * Hhat ψ χ 1 1 m₃ 1 := by
  rw [Hhat_eq_gaussSum_affine ψ χ hψ, Hhat_eq_gaussSum_affine ψ χ hψ]
  simp only [Nat.cast_one]
  change gaussSum ψ⁻¹ ZMod.stdAddChar *
    (∑ t : ZMod q, ∑ u : ZMod q, affineKernel χ 1 1 (r : ZMod q) t u * ψ (m₃ * t)) =
    ψ (↑(d⁻¹) : ZMod q) * (gaussSum ψ⁻¹ ZMod.stdAddChar *
      (∑ t : ZMod q, ∑ u : ZMod q, affineKernel χ 1 1 1 t u * ψ (m₃ * t)))
  rw [hr, ← Equiv.sum_comp (Units.mulLeft d⁻¹)]
  simp only [Units.mulLeft_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← Equiv.sum_comp (Units.mulLeft d⁻¹)]
  simp only [Units.mulLeft_apply, affineKernel_scale_r]
  apply Finset.sum_congr rfl
  intro u hu
  rw [show m₃ * ((↑(d⁻¹) : ZMod q) * t) = (↑(d⁻¹) : ZMod q) * (m₃ * t) by ring, map_mul ψ]
  ring

/-- The exact all-unit coefficient is its normalized value times ψ(m1*m2*m3/r). -/
theorem Hhat_all_units {q : ℕ} [NeZero q]
    (ψ χ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive)
    (a b c d : (ZMod q)ˣ) (r : ℕ) (hr : (r : ZMod q) = d) :
    Hhat ψ χ a b c r = ψ (↑(a * b * c * d⁻¹) : ZMod q) * Hhat ψ χ 1 1 1 1 := by
  rw [Hhat_scale_frequencies ψ χ hψ a b, Hhat_scale_r ψ χ hψ c r d hr,
    Hhat_third_frequency ψ χ hψ 1 1 c 1]
  simp only [Units.val_mul, map_mul]
  ring

/-- All-unit frequencies preserve the normalized Hhat norm exactly. -/
theorem norm_Hhat_all_units {q : ℕ} [NeZero q]
    (ψ χ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive)
    (m₁ m₂ m₃ : ZMod q) (r : ℕ) (hu : IsUnit (m₁ * m₂ * m₃ * (r : ZMod q))) :
    ‖Hhat ψ χ m₁ m₂ m₃ r‖ = Real.sqrt q * ‖localCharacterSum χ ψ‖ := by
  rcases IsUnit.mul_iff.mp hu with ⟨h123, hr⟩
  rcases IsUnit.mul_iff.mp h123 with ⟨h12, h₃⟩
  rcases IsUnit.mul_iff.mp h12 with ⟨h₁, h₂⟩
  obtain ⟨a, rfl⟩ := h₁
  obtain ⟨b, rfl⟩ := h₂
  obtain ⟨c, rfl⟩ := h₃
  obtain ⟨d, hd⟩ := hr
  rw [Hhat_all_units ψ χ hψ a b c d r hd.symm, norm_mul,
    DirichletCharacter.unit_norm_eq_one ψ (a * b * c * d⁻¹), one_mul, norm_Hhat_one ψ χ hψ]

/-- Any explicit bound for the normalized local sum transfers uniformly to actual primitive Hhat. -/
theorem norm_Hhat_le_of_local_bound {q : ℕ} [NeZero q]
    (ψ χ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) (hχ : χ.IsPrimitive)
    (C : ℝ) (hC : 0 ≤ C) (hg : ‖localCharacterSum χ ψ‖ ≤ C * (q : ℝ))
    (m₁ m₂ m₃ : ZMod q) (r : ℕ) :
    ‖Hhat ψ χ m₁ m₂ m₃ r‖ ≤ C * (q : ℝ) ^ (3 / 2 : ℝ) := by
  by_cases hu : IsUnit (m₁ * m₂ * m₃ * (r : ZMod q))
  · rw [norm_Hhat_all_units ψ χ hψ m₁ m₂ m₃ r hu]
    calc
      _ ≤ Real.sqrt q * (C * (q : ℝ)) := mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg _)
      _ = C * (q : ℝ) ^ (3 / 2 : ℝ) := by
        have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
        rw [Real.sqrt_eq_rpow]
        rw [show (q : ℝ) ^ ((1 : ℝ) / 2) * (C * (q : ℝ)) =
          C * ((q : ℝ) ^ ((1 : ℝ) / 2) * (q : ℝ) ^ (1 : ℝ)) by rw [Real.rpow_one]; ring,
          ← Real.rpow_add hq]
        norm_num
  · have hz : Hhat ψ χ m₁ m₂ m₃ r = 0 := by
      by_contra hn
      exact hu (Hhat_support ψ χ hψ hχ m₁ m₂ m₃ r hn)
    rw [hz, norm_zero]
    positivity

/-- Actual uniform prime-square primitive-auxiliary bound, consuming the proved local stationary-phase estimate. -/
theorem norm_Hhat_primeSquare_le {p : ℕ} [Fact p.Prime]
    (ψ χ : DirichletCharacter ℂ (p ^ 2)) (hψ : ψ.IsPrimitive) (hχ : χ.IsPrimitive)
    (m₁ m₂ m₃ : ZMod (p ^ 2)) (r : ℕ) :
    ‖Hhat ψ χ m₁ m₂ m₃ r‖ ≤ 2 * (p : ℝ) ^ 3 := by
  by_cases hu : IsUnit (m₁ * m₂ * m₃ * (r : ZMod (p ^ 2)))
  · rw [norm_Hhat_all_units ψ χ hψ m₁ m₂ m₃ r hu]
    have hs : Real.sqrt ((p ^ 2 : ℕ) : ℝ) = (p : ℝ) := by
      rw [Nat.cast_pow, Real.sqrt_sq_eq_abs, abs_of_nonneg (Nat.cast_nonneg p)]
    rw [hs]
    calc
      _ ≤ (p : ℝ) * (2 * (p : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (PrimeSquare.norm_localCharacterSum_le_twice_prime_sq χ ψ hχ) (Nat.cast_nonneg p)
      _ = _ := by ring
  · have hz : Hhat ψ χ m₁ m₂ m₃ r = 0 := by
      by_contra hn
      exact hu (Hhat_support ψ χ hψ hχ m₁ m₂ m₃ r hn)
    rw [hz, norm_zero]
    positivity

/-- Even moduli have identically zero primitive-auxiliary Hhat. -/
theorem Hhat_zero_of_even {q : ℕ} [NeZero q] (hq : 2 ∣ q)
    (ψ χ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) (hχ : χ.IsPrimitive)
    (m₁ m₂ m₃ : ZMod q) (r : ℕ) : Hhat ψ χ m₁ m₂ m₃ r = 0 := by
  by_cases hu : IsUnit (m₁ * m₂ * m₃ * (r : ZMod q))
  · apply norm_eq_zero.mp
    rw [norm_Hhat_all_units ψ χ hψ m₁ m₂ m₃ r hu,
      localCharacterSum_eq_zero_of_even hq χ ψ, norm_zero, mul_zero]
  · by_contra hn
    exact hu (Hhat_support ψ χ hψ hχ m₁ m₂ m₃ r hn)

end DirichletWeylBound.CompleteCharacterSumPrimitive
