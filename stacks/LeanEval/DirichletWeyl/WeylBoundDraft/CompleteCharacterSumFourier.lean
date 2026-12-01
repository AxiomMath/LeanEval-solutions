module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompleteCharacterSumH
public import LeanEval.DirichletWeyl.WeylBoundDraft.LocalCharacterSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharacterMoments

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.CompleteCharacterSumFourier

open Complex CompleteCharacterSumH CompleteCharacterSumEvaluation

/-- Multiplicative Fourier coefficient with the conjugated character convention. -/
def multiplicativeFourier {q : ℕ} [NeZero q] (f : ZMod q → ℂ)
    (ψ : DirichletCharacter ℂ q) : ℂ := ∑ v : ZMod q, f v * ψ⁻¹ v

/-- The inverse-character convention is literally complex conjugation, including nonunits. -/
theorem multiplicativeFourier_eq_conj_sum {q : ℕ} [NeZero q]
    (f : ZMod q → ℂ) (ψ : DirichletCharacter ℂ q) :
    multiplicativeFourier f ψ = ∑ v : ZMod q, f v * starRingEnd ℂ (ψ v) := by
  unfold multiplicativeFourier
  apply Finset.sum_congr rfl
  intro v hv
  change _ = f v * star (ψ v)
  rw [MulChar.star_apply']

/-- Character zero identifies the residue sum with the sum on the unit group. -/
theorem multiplicativeFourier_eq_sum_units {q : ℕ} [NeZero q]
    (f : ZMod q → ℂ) (ψ : DirichletCharacter ℂ q) :
    multiplicativeFourier f ψ = ∑ v : (ZMod q)ˣ, f v * ψ⁻¹ (v : ZMod q) := by
  symm
  apply sum_units_eq_sum (fun v : ZMod q => f v * ψ⁻¹ v)
  intro v hv
  rw [(ψ⁻¹).map_nonunit hv, mul_zero]

/-- Genuine character orthogonality recovers every function at a unit argument. -/
theorem multiplicativeFourier_inversion {q : ℕ} [NeZero q]
    (f : ZMod q → ℂ) (w : (ZMod q)ˣ) :
    f w = (q.totient : ℂ)⁻¹ *
      ∑ ψ : DirichletCharacter ℂ q, multiplicativeFourier f ψ * ψ (w : ZMod q) := by
  classical
  have hφ : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (ne_of_gt (Nat.totient_pos.mpr (NeZero.pos q)))
  have hs : (∑ ψ : DirichletCharacter ℂ q, multiplicativeFourier f ψ * ψ (w : ZMod q)) =
      (q.totient : ℂ) * f w := by
    simp_rw [multiplicativeFourier_eq_sum_units, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ v : (ZMod q)ˣ, f v *
          ∑ ψ : DirichletCharacter ℂ q,
            ψ (w : ZMod q) * starRingEnd ℂ (ψ (v : ZMod q)) := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ψ hψ
        change _ = f v * (ψ (w : ZMod q) * star (ψ (v : ZMod q)))
        rw [MulChar.star_apply']
        ring
      _ = _ := by simp [CharacterMoments.unit_orthogonality, mul_comm]
  rw [hs, ← mul_assoc, inv_mul_cancel₀ hφ, one_mul]

/-- The exact coefficient in Annals (5.12), using the proved H definition. -/
def Hhat {q : ℕ} [NeZero q] (ψ χ : DirichletCharacter ℂ q)
    (m₁ m₂ m₃ : ZMod q) (r : ℕ) : ℂ :=
  multiplicativeFourier (fun v => H χ m₁ m₂ (m₃ * v) r) ψ

/-- Formula (5.11), with a unit frequency. -/
theorem Hhat_inversion {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (m₁ m₂ m₃ : ZMod q) (r : ℕ) (w : (ZMod q)ˣ) :
    H χ m₁ m₂ (m₃ * (w : ZMod q)) r = (q.totient : ℂ)⁻¹ *
      ∑ ψ : DirichletCharacter ℂ q, Hhat ψ χ m₁ m₂ m₃ r * ψ (w : ZMod q) :=
  multiplicativeFourier_inversion (fun v => H χ m₁ m₂ (m₃ * v) r) w

/-- Primitive auxiliary-character evaluation directly from the original H double sum. -/
theorem Hhat_eq_gaussSum_double_sum {q : ℕ} [NeZero q]
    (ψ χ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive)
    (m₁ m₂ m₃ : ZMod q) (r : ℕ) :
    Hhat ψ χ m₁ m₂ m₃ r = gaussSum ψ⁻¹ ZMod.stdAddChar *
      ∑ u : ZMod q, ∑ t : ZMod q,
        (χ t * χ⁻¹ u * χ⁻¹ (-m₂ + (r : ZMod q) * t) * χ (-m₁ + (r : ZMod q) * u)) *
          ψ (m₃ * (-m₁ * t - m₂ * u + (r : ZMod q) * u * t)) := by
  have hi : ψ⁻¹.IsPrimitive := by
    rwa [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv,
      ← DirichletCharacter.isPrimitive_def]
  unfold Hhat multiplicativeFourier H
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  let A : ℂ := χ t * χ⁻¹ u * χ⁻¹ (-m₂ + (r : ZMod q) * t) * χ (-m₁ + (r : ZMod q) * u)
  let b : ZMod q := m₃ * (-m₁ * t - m₂ * u + (r : ZMod q) * u * t)
  calc
    _ = A * ∑ v : ZMod q, ψ⁻¹ v * ZMod.stdAddChar (b * v) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      have he : m₃ * v * (-m₁ * t - m₂ * u + (r : ZMod q) * u * t) = b * v := by dsimp [b]; ring
      rw [he]
      dsimp [A]
      ring
    _ = _ := by
      rw [primitive_positive_fourier ψ⁻¹ hi, inv_inv]
      ring

/-- Shifting both original H variables by one produces the exact local character sum (1.9). -/
theorem shifted_double_sum_eq_localCharacterSum {q : ℕ} [NeZero q]
    (χ ψ : DirichletCharacter ℂ q) :
    (∑ u : ZMod q, ∑ t : ZMod q,
      (χ t * χ⁻¹ u * χ⁻¹ (-1 + t) * χ (-1 + u)) * ψ (-t - u + u * t)) =
      localCharacterSum χ ψ := by
  rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod q))]
  simp only [Equiv.coe_addRight]
  unfold localCharacterSum
  apply Finset.sum_congr rfl
  intro u hu
  rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod q))]
  simp only [Equiv.coe_addRight]
  apply Finset.sum_congr rfl
  intro t ht
  have h₁ : -(t + 1) - (u + 1) + (u + 1) * (t + 1) = t * u - 1 := by ring
  rw [h₁]
  have ht1 : (-1 : ZMod q) + (t + 1) = t := by ring
  have hu1 : (-1 : ZMod q) + (u + 1) = u := by ring
  rw [ht1, hu1]
  change _ = χ u * star (χ (u + 1)) * star (χ t) * χ (t + 1) * ψ (t * u - 1)
  rw [MulChar.star_apply', MulChar.star_apply']
  ring

/-- Exact normalized formula (6.3); it holds for every positive modulus and arbitrary χ. -/
theorem Hhat_one_eq_gaussSum_localCharacterSum {q : ℕ} [NeZero q]
    (ψ χ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) :
    Hhat ψ χ 1 1 1 1 = gaussSum ψ⁻¹ ZMod.stdAddChar * localCharacterSum χ ψ := by
  rw [Hhat_eq_gaussSum_double_sum ψ χ hψ]
  simp only [Nat.cast_one, one_mul, neg_one_mul]
  rw [shifted_double_sum_eq_localCharacterSum]

/-- Affine reindexing of H: formula (5.5), with nonunit rows killed by character zero. -/
theorem H_eq_affine_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (m₁ m₂ m₃ : ZMod q) (r : ℕ) :
    H χ m₁ m₂ m₃ r = ∑ u : ZMod q, ∑ t : ZMod q,
      χ (t + m₂ * u) * χ⁻¹ ((r : ZMod q) * t + m₁ * m₂) *
        χ⁻¹ u * χ (-m₁ + (r : ZMod q) * u) * ZMod.stdAddChar (m₃ * t) := by
  unfold H
  apply Finset.sum_congr rfl
  intro u hu
  by_cases hunit : IsUnit (-m₁ + (r : ZMod q) * u)
  · obtain ⟨a, ha⟩ := hunit
    let e : ZMod q ≃ ZMod q := (Units.mulLeft a).trans (Equiv.addRight (-m₂ * u))
    let F : ZMod q → ℂ := fun t => χ (t + m₂ * u) * χ⁻¹ ((r : ZMod q) * t + m₁ * m₂) *
      χ⁻¹ u * χ (-m₁ + (r : ZMod q) * u) * ZMod.stdAddChar (m₃ * t)
    have he (t : ZMod q) : e t = (-m₁ + (r : ZMod q) * u) * t - m₂ * u := by
      change (a : ZMod q) * t + -m₂ * u = _
      rw [ha]
      ring
    have hn : χ (-m₁ + (r : ZMod q) * u) ≠ 0 := MulChar.apply_ne_zero_iff.mpr ⟨a, ha⟩
    calc
      _ = ∑ t : ZMod q, F (e t) := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [he]
        dsimp only [F]
        have h₁ : ((-m₁ + (r : ZMod q) * u) * t - m₂ * u) + m₂ * u =
            (-m₁ + (r : ZMod q) * u) * t := by ring
        have h₂ : (r : ZMod q) * ((-m₁ + (r : ZMod q) * u) * t - m₂ * u) + m₁ * m₂ =
            (-m₁ + (r : ZMod q) * u) * (-m₂ + (r : ZMod q) * t) := by ring
        have h₃ : (-m₁ + (r : ZMod q) * u) * t - m₂ * u =
            -m₁ * t - m₂ * u + (r : ZMod q) * u * t := by ring
        rw [h₁, h₂, h₃]
        simp only [map_mul]
        rw [MulChar.inv_apply_eq_inv' χ (-m₁ + (r : ZMod q) * u)]
        field_simp
      _ = _ := Equiv.sum_comp e F
  · simp only [χ.map_nonunit hunit, mul_zero, zero_mul, Finset.sum_const_zero]

/-- Exact expanded multiplicative transform from Annals (5.13). -/
theorem Hhat_eq_triple_sum {q : ℕ} [NeZero q] (ψ χ : DirichletCharacter ℂ q)
    (m₁ m₂ m₃ : ZMod q) (r : ℕ) :
    Hhat ψ χ m₁ m₂ m₃ r = ∑ t : ZMod q, ∑ u : ZMod q, ∑ v : ZMod q,
      χ (t + m₂ * u) * χ⁻¹ ((r : ZMod q) * t + m₁ * m₂) *
        χ⁻¹ u * χ (-m₁ + (r : ZMod q) * u) * ZMod.stdAddChar (m₃ * v * t) * ψ⁻¹ v := by
  unfold Hhat multiplicativeFourier
  simp_rw [H_eq_affine_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Primitive auxiliary-character evaluation in the exact affine coordinates used in Section 6. -/
theorem Hhat_eq_gaussSum_affine {q : ℕ} [NeZero q]
    (ψ χ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive)
    (m₁ m₂ m₃ : ZMod q) (r : ℕ) :
    Hhat ψ χ m₁ m₂ m₃ r = gaussSum ψ⁻¹ ZMod.stdAddChar *
      ∑ t : ZMod q, ∑ u : ZMod q,
        (χ (t + m₂ * u) * χ⁻¹ ((r : ZMod q) * t + m₁ * m₂) *
          χ⁻¹ u * χ (-m₁ + (r : ZMod q) * u)) * ψ (m₃ * t) := by
  have hi : ψ⁻¹.IsPrimitive := by
    rwa [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv,
      ← DirichletCharacter.isPrimitive_def]
  rw [Hhat_eq_triple_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  let A : ℂ := χ (t + m₂ * u) * χ⁻¹ ((r : ZMod q) * t + m₁ * m₂) *
    χ⁻¹ u * χ (-m₁ + (r : ZMod q) * u)
  calc
    _ = A * ∑ v : ZMod q, ψ⁻¹ v * ZMod.stdAddChar ((m₃ * t) * v) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      rw [show m₃ * v * t = m₃ * t * v by ring]
      dsimp [A]
      ring
    _ = _ := by rw [primitive_positive_fourier ψ⁻¹ hi, inv_inv]; ring

/-- The normalized Fourier coefficient inherits the local-sum bound with exactly sqrt(q). -/
theorem norm_Hhat_one {q : ℕ} [NeZero q]
    (ψ χ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) :
    ‖Hhat ψ χ 1 1 1 1‖ = Real.sqrt q * ‖localCharacterSum χ ψ‖ := by
  have hi : ψ⁻¹.IsPrimitive := by
    rwa [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv,
      ← DirichletCharacter.isPrimitive_def]
  rw [Hhat_one_eq_gaussSum_localCharacterSum ψ χ hψ, norm_mul, norm_gaussSum_eq_sqrt ψ⁻¹ hi]

/-- The even normalized local Fourier coefficient vanishes. -/
theorem Hhat_one_eq_zero_of_even {q : ℕ} [NeZero q] (hq : 2 ∣ q)
    (ψ χ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) : Hhat ψ χ 1 1 1 1 = 0 := by
  rw [Hhat_one_eq_gaussSum_localCharacterSum ψ χ hψ,
    localCharacterSum_eq_zero_of_even hq χ ψ, mul_zero]

end DirichletWeylBound.CompleteCharacterSumFourier
