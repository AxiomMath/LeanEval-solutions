module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompleteCharacterSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompleteCharacterSumEvaluation
public import LeanEval.DirichletWeyl.WeylBoundDraft.RootNumber
public import Mathlib.Tactic.FieldSimp
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.CompleteCharacterSumH

open Complex CompleteCharacterSum CompleteCharacterSumEvaluation

/-- Multiplication by `r` embeds residues modulo `q` into the complementary reduction kernel. -/
def inflate {q : ℕ} (r : ℕ) (u : ZMod q) : ZMod (q * r) := (r : ZMod (q * r)) * (u.val : ZMod (q * r))

/-- Parametrization of the support condition `m+y ≡ 0 mod r`. -/
def shiftedResidue {q : ℕ} (r : ℕ) (m : ZMod (q * r)) (u : ZMod q) : ZMod (q * r) :=
  -m + inflate r u

theorem inflate_val {q r : ℕ} [NeZero q] [NeZero r] (u : ZMod q) :
    (inflate r u).val = r * u.val := by
  unfold inflate
  rw [← Nat.cast_mul]
  apply ZMod.val_natCast_of_lt
  simpa only [Nat.mul_comm q r] using Nat.mul_lt_mul_of_pos_left u.val_lt (NeZero.pos r)

theorem inflate_quotient {q r : ℕ} [NeZero q] [NeZero r] (u : ZMod q) :
    (((inflate r u).val / r : ℕ) : ZMod q) = u := by
  rw [inflate_val, Nat.mul_div_cancel_left _ (NeZero.pos r), ZMod.natCast_zmod_val]

theorem toComplement_inflate {q r : ℕ} (u : ZMod q) :
    toComplement q r (inflate r u) = 0 := by
  simp only [inflate, map_mul, map_natCast, ZMod.natCast_self, zero_mul]

theorem toModulus_inflate {q r : ℕ} [NeZero q] (u : ZMod q) :
    toModulus q r (inflate r u) = (r : ZMod q) * u := by
  simp only [inflate, map_mul, map_natCast, ZMod.natCast_zmod_val]

theorem add_shiftedResidue {q r : ℕ} (m : ZMod (q * r)) (u : ZMod q) :
    m + shiftedResidue r m u = inflate r u := by
  simp only [shiftedResidue, add_neg_cancel_left]

/-- Every supported residue has exactly one quotient parameter modulo `q`. -/
def supportEquiv {q r : ℕ} [NeZero q] [NeZero r] (m : ZMod (q * r)) :
    ZMod q ≃ {y : ZMod (q * r) // toComplement q r (m + y) = 0} where
  toFun u := ⟨shiftedResidue r m u, by rw [add_shiftedResidue, toComplement_inflate]⟩
  invFun y := (((m + y.1).val / r : ℕ) : ZMod q)
  left_inv u := by
    change (((m + shiftedResidue r m u).val / r : ℕ) : ZMod q) = u
    rw [add_shiftedResidue, inflate_quotient]
  right_inv y := by
    apply Subtype.ext
    change -m + inflate r (((m + y.1).val / r : ℕ) : ZMod q) = y.1
    have hlt : (m + y.1).val / r < q := by
      exact (Nat.div_lt_iff_lt_mul (NeZero.pos r)).mpr (m + y.1).val_lt
    have hv : ((((m + y.1).val / r : ℕ) : ZMod q)).val = (m + y.1).val / r :=
      ZMod.val_natCast_of_lt hlt
    rw [inflate, hv, ← frequency_eq_complement_mul_quotient (m + y.1) y.2]
    abel

/-- Weighted Fourier summation collapses exactly onto the supported residue parameters. -/
theorem sum_mul_inducedFourier_shift {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (m : ZMod (q * r)) (A : ZMod (q * r) → ℂ) :
    (∑ y : ZMod (q * r), A y * inducedFourier χ (m + y)) =
      ((r : ℂ) * gaussSum χ ZMod.stdAddChar) *
        ∑ u : ZMod q, A (shiftedResidue r m u) * χ⁻¹ u := by
  classical
  let P (y : ZMod (q * r)) : Prop := toComplement q r (m + y) = 0
  let F (y : ZMod (q * r)) : ℂ := A y * inducedFourier χ (m + y)
  have hzero : (∑ y : {y : ZMod (q * r) // ¬ P y}, F y.1) = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    simp only [F, inducedFourier_eq_zero χ (m + y.1) y.2, mul_zero]
  have hs := Fintype.sum_subtype_add_sum_subtype P F
  rw [hzero, add_zero] at hs
  change (∑ y : ZMod (q * r), F y) = _
  rw [← hs, ← Equiv.sum_comp (supportEquiv m) (fun y => F y.1), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  change A (shiftedResidue r m u) * inducedFourier χ (m + shiftedResidue r m u) = _
  rw [add_shiftedResidue, inflate, inducedFourier_eq_gaussSum χ hχ]
  simp only [map_natCast, ZMod.natCast_zmod_val]
  ring

/-- An element modulo `q*r` is a unit if both of its reductions are units; no coprimality of q and r is required. -/
theorem isUnit_of_reductions {q r : ℕ} [NeZero q] [NeZero r] (y : ZMod (q * r))
    (hq : IsUnit (toModulus q r y)) (hr : IsUnit (toComplement q r y)) : IsUnit y := by
  have hqy : toModulus q r y = (y.val : ZMod q) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val y]
    exact map_natCast _ _
  have hry : toComplement q r y = (y.val : ZMod r) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val y]
    exact map_natCast _ _
  have hc := Nat.coprime_mul_iff_right.mpr
    ⟨(ZMod.isUnit_iff_coprime y.val q).mp (hqy ▸ hq),
      (ZMod.isUnit_iff_coprime y.val r).mp (hry ▸ hr)⟩
  simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime y.val (q * r)).mpr hc

/-- A finite sum supported on units can be summed over the unit group or over all residues. -/
theorem sum_units_eq_sum {M : Type*} [CommMonoid M] [Fintype M] [Fintype Mˣ]
    (F : M → ℂ) (hF : ∀ y, ¬ IsUnit y → F y = 0) :
    (∑ y : Mˣ, F y) = ∑ y : M, F y := by
  classical
  apply Finset.sum_bij_ne_zero (fun (y : Mˣ) _ _ => (y : M))
  · intro y hy hn; exact Finset.mem_univ _
  · intro y hy hn z hz hm he; exact Units.ext he
  · intro y hy hn
    have hu : IsUnit y := by
      by_contra h
      exact hn (hF y h)
    obtain ⟨u, rfl⟩ := hu
    exact ⟨u, Finset.mem_univ _, hn, rfl⟩
  · intro y hy hn; rfl

/-- Under the support coprimality condition, the character-Fourier product vanishes at every nonunit. -/
theorem character_fourier_vanishes_nonunit {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (m y : ZMod (q * r))
    (hm : IsUnit (toComplement q r m)) (hy : ¬ IsUnit y) :
    χ (toModulus q r y) * inducedFourier χ (m + y) = 0 := by
  by_cases hs : toComplement q r (m + y) = 0
  · have hry : toComplement q r y = -toComplement q r m := by
      apply eq_neg_of_add_eq_zero_right
      simpa only [map_add] using hs
    have hqy : ¬ IsUnit (toModulus q r y) := by
      intro h
      exact hy (isUnit_of_reductions y h (by rw [hry]; exact hm.neg))
    rw [χ.map_nonunit hqy, zero_mul]
  · rw [inducedFourier_eq_zero χ (m + y) hs, mul_zero]

/-- The exact two-variable H sum from the checked Annals formula, with its phase reduced to modulus q. -/
def H {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (m₁ m₂ m₃ : ZMod q) (r : ℕ) : ℂ :=
  ∑ u : ZMod q, ∑ t : ZMod q,
    χ t * χ⁻¹ u * χ⁻¹ (-m₂ + (r : ZMod q) * t) * χ (-m₁ + (r : ZMod q) * u) *
      ZMod.stdAddChar (m₃ * (-m₁ * t - m₂ * u + (r : ZMod q) * u * t))

/-- The two shifted support coordinates split the phase into a constant and the H phase. -/
theorem shifted_phase {q r : ℕ} [NeZero q] [NeZero r]
    (m₁ m₂ m₃ : ZMod (q * r)) (u t : ZMod q) :
    ZMod.stdAddChar (m₃ * shiftedResidue r m₁ u * shiftedResidue r m₂ t) =
      ZMod.stdAddChar (m₁ * m₂ * m₃) *
        ZMod.stdAddChar (toModulus q r m₃ *
          (-toModulus q r m₁ * t - toModulus q r m₂ * u + (r : ZMod q) * u * t)) := by
  have he : m₃ * shiftedResidue r m₁ u * shiftedResidue r m₂ t =
      m₁ * m₂ * m₃ + (r : ZMod (q * r)) *
        (m₃ * (-m₁ * (t.val : ZMod (q * r)) - m₂ * (u.val : ZMod (q * r)) +
          (r : ZMod (q * r)) * (u.val : ZMod (q * r)) * (t.val : ZMod (q * r)))) := by
    unfold shiftedResidue inflate
    ring
  rw [he, AddChar.map_add_eq_mul, stdAddChar_complement_mul]
  simp only [map_mul, map_sub, map_neg, map_add, map_natCast, ZMod.natCast_zmod_val]

/-- The composite-modulus primitive Gauss product, including its parity sign. -/
theorem gaussSum_mul_inverse {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar = (q : ℂ) * χ (-1) := by
  have hs : χ (-1) * χ (-1) = 1 := by rw [← map_mul]; simp
  have hstar : star (gaussSum χ ZMod.stdAddChar) =
      χ (-1) * gaussSum χ⁻¹ ZMod.stdAddChar := by
    rw [star_gaussSum_eq, AddChar.inv_mulShift, ← Units.coe_neg_one, gaussSum_mulShift_eq]
    simp
  have hg := gaussSum_mul_star_eq_modulus χ hχ
  rw [hstar] at hg
  calc
    _ = (gaussSum χ ZMod.stdAddChar * (χ (-1) * gaussSum χ⁻¹ ZMod.stdAddChar)) * χ (-1) := by
      calc
        _ = (gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar) * (χ (-1) * χ (-1)) := by rw [hs, mul_one]
        _ = _ := by ring
    _ = _ := by rw [hg]

/-- After scaling the third variable by the unit y, its inverse in the phase cancels. -/
theorem scaled_summand {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (m₂ m₃ : ZMod (q * r))
    (y : (ZMod (q * r))ˣ) (x z : ZMod (q * r)) :
    starRingEnd ℂ (χ (toModulus q r (x * ((y : ZMod (q * r)) * z)))) *
        χ (toModulus q r (y : ZMod (q * r))) ^ 2 *
        ZMod.stdAddChar (m₂ * x + m₃ * ((y : ZMod (q * r)) * z) +
          x * ((y : ZMod (q * r)) * z) * (↑(y⁻¹) : ZMod (q * r))) =
      (χ (toModulus q r (y : ZMod (q * r))) * χ⁻¹ (toModulus q r z) *
        ZMod.stdAddChar (m₃ * (y : ZMod (q * r)) * z)) *
        (χ⁻¹ (toModulus q r x) * ZMod.stdAddChar ((m₂ + z) * x)) := by
  have he : m₂ * x + m₃ * ((y : ZMod (q * r)) * z) +
      x * ((y : ZMod (q * r)) * z) * (↑(y⁻¹) : ZMod (q * r)) =
      m₃ * (y : ZMod (q * r)) * z + (m₂ + z) * x := by
    have hy : (y : ZMod (q * r)) * (↑(y⁻¹) : ZMod (q * r)) = 1 := y.mul_inv
    calc
      _ = m₃ * (y : ZMod (q * r)) * z + m₂ * x + x * z *
          ((y : ZMod (q * r)) * (↑(y⁻¹) : ZMod (q * r))) := by ring
      _ = _ := by rw [hy]; ring
  have hn : χ (toModulus q r (y : ZMod (q * r))) ≠ 0 :=
    MulChar.apply_ne_zero_iff.mpr (y.isUnit.map (toModulus q r))
  change star (χ (toModulus q r (x * ((y : ZMod (q * r)) * z)))) * _ * _ = _
  rw [MulChar.star_apply', he, AddChar.map_add_eq_mul]
  simp only [map_mul]
  rw [MulChar.inv_apply_eq_inv' χ (toModulus q r (y : ZMod (q * r)))]
  field_simp

/-- The actual complete sum as a product of two induced Fourier transforms. -/
theorem completeSum_eq_double_fourier {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (m₁ m₂ m₃ : ZMod (q * r)) :
    completeSum χ m₁ m₂ m₃ = (((q * r : ℕ) : ℂ) ^ (3 : ℕ))⁻¹ *
      ∑ y : (ZMod (q * r))ˣ, ∑ z : ZMod (q * r),
        (χ (toModulus q r (y : ZMod (q * r))) * χ⁻¹ (toModulus q r z) *
          ZMod.stdAddChar (m₃ * (y : ZMod (q * r)) * z)) *
          inducedFourier χ (m₁ + (y : ZMod (q * r))) * inducedFourier (χ⁻¹ : DirichletCharacter ℂ q) (m₂ + z) := by
  rw [completeSum_eq_partial_fourier]
  congr 1
  apply Finset.sum_congr rfl
  intro y hy
  rw [Finset.sum_comm]
  rw [← Equiv.sum_comp (Units.mulLeft y)]
  simp only [Units.mulLeft_apply]
  apply Finset.sum_congr rfl
  intro z hz
  conv_rhs => arg 2; unfold inducedFourier
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [scaled_summand]
  ring

/-- Character zero permits replacing units by all residues once the first frequency is a unit modulo r. -/
theorem completeSum_eq_double_fourier_all {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (m₁ m₂ m₃ : ZMod (q * r))
    (hm : IsUnit (toComplement q r m₁)) :
    completeSum χ m₁ m₂ m₃ = (((q * r : ℕ) : ℂ) ^ (3 : ℕ))⁻¹ *
      ∑ y : ZMod (q * r), ∑ z : ZMod (q * r),
        (χ (toModulus q r y) * χ⁻¹ (toModulus q r z) *
          ZMod.stdAddChar (m₃ * y * z)) *
          inducedFourier χ (m₁ + y) * inducedFourier (χ⁻¹ : DirichletCharacter ℂ q) (m₂ + z) := by
  rw [completeSum_eq_double_fourier]
  congr 1
  apply sum_units_eq_sum (fun y : ZMod (q * r) => ∑ z : ZMod (q * r),
    (χ (toModulus q r y) * χ⁻¹ (toModulus q r z) * ZMod.stdAddChar (m₃ * y * z)) *
      inducedFourier χ (m₁ + y) * inducedFourier (χ⁻¹ : DirichletCharacter ℂ q) (m₂ + z))
  intro y hy
  apply Finset.sum_eq_zero
  intro z hz
  calc
    _ = (χ (toModulus q r y) * inducedFourier χ (m₁ + y)) *
        (χ⁻¹ (toModulus q r z) * ZMod.stdAddChar (m₃ * y * z) *
          inducedFourier (χ⁻¹ : DirichletCharacter ℂ q) (m₂ + z)) := by ring
    _ = 0 := by rw [character_fourier_vanishes_nonunit χ m₁ y hm hy, zero_mul]

/-- Two weighted primitive Fourier sums collapse to their supported quotient coordinates. -/
theorem double_fourier_collapse {q r : ℕ} [NeZero q] [NeZero r]
    (χ ψ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive)
    (m₁ m₂ : ZMod (q * r)) (B : ZMod (q * r) → ZMod (q * r) → ℂ) :
    (∑ y : ZMod (q * r), ∑ z : ZMod (q * r),
      B y z * inducedFourier χ (m₁ + y) * inducedFourier ψ (m₂ + z)) =
    ((r : ℂ) * gaussSum χ ZMod.stdAddChar) * ((r : ℂ) * gaussSum ψ ZMod.stdAddChar) *
      ∑ u : ZMod q, ∑ t : ZMod q,
        B (shiftedResidue r m₁ u) (shiftedResidue r m₂ t) * χ⁻¹ u * ψ⁻¹ t := by
  calc
    _ = ∑ y : ZMod (q * r),
        (∑ z : ZMod (q * r), B y z * inducedFourier ψ (m₂ + z)) *
          inducedFourier χ (m₁ + y) := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro z hz
      ring
    _ = ((r : ℂ) * gaussSum χ ZMod.stdAddChar) *
        ∑ u : ZMod q, (∑ z : ZMod (q * r),
          B (shiftedResidue r m₁ u) z * inducedFourier ψ (m₂ + z)) * χ⁻¹ u :=
      sum_mul_inducedFourier_shift χ hχ m₁ _
    _ = _ := by
      conv_rhs => rw [mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      rw [sum_mul_inducedFourier_shift ψ hψ m₂]
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t ht
      ring

/-- Evaluation before cancelling the normalizing Gauss factors. -/
theorem completeSum_eq_H_gauss {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (m₁ m₂ m₃ : ZMod (q * r)) (hm : IsUnit (toComplement q r m₁)) :
    completeSum χ m₁ m₂ m₃ = (((q * r : ℕ) : ℂ) ^ (3 : ℕ))⁻¹ *
      (((r : ℂ) * gaussSum χ ZMod.stdAddChar) * ((r : ℂ) * gaussSum χ⁻¹ ZMod.stdAddChar)) *
      ZMod.stdAddChar (m₁ * m₂ * m₃) *
      H χ (toModulus q r m₁) (toModulus q r m₂) (toModulus q r m₃) r := by
  have hi : χ⁻¹.IsPrimitive := by
    rwa [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv,
      ← DirichletCharacter.isPrimitive_def]
  rw [completeSum_eq_double_fourier_all χ m₁ m₂ m₃ hm,
    double_fourier_collapse χ χ⁻¹ hχ hi]
  simp only [inv_inv]
  rw [← mul_assoc]
  conv_rhs => rw [mul_assoc]
  congr 1
  rw [H, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [shifted_phase]
  simp only [shiftedResidue, map_add, map_neg, toModulus_inflate]
  ring

/-- Exact H factorization for a first frequency invertible modulo the complementary modulus. -/
theorem H_eq_completeSum {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (m₁ m₂ m₃ : ZMod (q * r)) (hm : IsUnit (toComplement q r m₁)) :
    H χ (toModulus q r m₁) (toModulus q r m₂) (toModulus q r m₃) r =
      ((q * r : ℕ) : ℂ) * (q : ℂ) * completeSum χ m₁ m₂ m₃ *
        ZMod.stdAddChar (-m₁ * m₂ * m₃) * χ (-1) := by
  rw [completeSum_eq_H_gauss χ hχ m₁ m₂ m₃ hm]
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have hs : χ (-1) * χ (-1) = 1 := by rw [← map_mul]; simp
  have he : ZMod.stdAddChar (m₁ * m₂ * m₃) * ZMod.stdAddChar (-m₁ * m₂ * m₃) = 1 := by
    rw [← AddChar.map_add_eq_mul]
    have hz : m₁ * m₂ * m₃ + -m₁ * m₂ * m₃ = 0 := by ring
    rw [hz, AddChar.map_zero_eq_one]
  have hg : ((r : ℂ) * gaussSum χ ZMod.stdAddChar) * ((r : ℂ) * gaussSum χ⁻¹ ZMod.stdAddChar) =
      (r : ℂ) ^ 2 * ((q : ℂ) * χ (-1)) := by
    rw [← gaussSum_mul_inverse χ hχ]
    ring
  rw [hg, Nat.cast_mul]
  calc
    _ = H χ (toModulus q r m₁) (toModulus q r m₂) (toModulus q r m₃) r *
        (ZMod.stdAddChar (m₁ * m₂ * m₃) * ZMod.stdAddChar (-m₁ * m₂ * m₃)) *
        (χ (-1) * χ (-1)) := by rw [he, hs, mul_one, mul_one]
    _ = _ := by field_simp

/-- Formula (5.3), with its support indicator, for arbitrary residue frequencies. -/
theorem indicator_H_eq_completeSum {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (m₁ m₂ m₃ : ZMod (q * r)) :
    (if IsUnit (toComplement q r m₁) then
      H χ (toModulus q r m₁) (toModulus q r m₂) (toModulus q r m₃) r else 0) =
      ((q * r : ℕ) : ℂ) * (q : ℂ) * completeSum χ m₁ m₂ m₃ *
        ZMod.stdAddChar (-m₁ * m₂ * m₃) * χ (-1) := by
  classical
  by_cases hm : IsUnit (toComplement q r m₁)
  · rw [ite_eq_left hm]
    exact H_eq_completeSum χ hχ m₁ m₂ m₃ hm
  · rw [ite_eq_right hm, completeSum_eq_zero_of_not_isUnit χ m₁ m₂ m₃ hm]
    simp only [mul_zero, zero_mul]

/-- Exact signed Annals (5.3): the support uses gcd(|m₁|,r), including all signs and zero. -/
theorem indicator_H_int_eq_completeSum {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (m₁ m₂ m₃ : ℤ) :
    (if Nat.Coprime m₁.natAbs r then H χ m₁ m₂ m₃ r else 0) =
      ((q * r : ℕ) : ℂ) * (q : ℂ) *
        completeSum χ (m₁ : ZMod (q * r)) m₂ m₃ *
        ZMod.stdAddChar ((-m₁ * m₂ * m₃ : ℤ) : ZMod (q * r)) * χ (-1) := by
  simpa only [map_intCast, isUnit_intCast_iff_natAbs_coprime, Int.cast_mul, Int.cast_neg] using
    indicator_H_eq_completeSum χ hχ (m₁ : ZMod (q * r)) m₂ m₃

end DirichletWeylBound.CompleteCharacterSumH
