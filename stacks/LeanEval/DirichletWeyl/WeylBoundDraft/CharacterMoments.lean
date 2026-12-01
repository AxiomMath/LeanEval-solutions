module

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.CharacterMoments

open Complex

variable {q : ℕ} [NeZero q]

noncomputable def characterSum (χ : DirichletCharacter ℂ q) (a : (ZMod q)ˣ → ℂ) : ℂ :=
  ∑ u : (ZMod q)ˣ, a u * χ (u : ZMod q)

noncomputable def mulConvolution (a b : (ZMod q)ˣ → ℂ) (u : (ZMod q)ˣ) : ℂ :=
  ∑ v : (ZMod q)ˣ, a v * b (v⁻¹ * u)

omit [NeZero q] in
theorem conj_char_unit (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) :
    starRingEnd ℂ (χ (u : ZMod q)) = χ ((u : ZMod q)⁻¹) := by
  change star (χ (u : ZMod q)) = _
  rw [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]

/-- Orthogonality with unit indices, in the order used by the moment expansion. -/
theorem unit_orthogonality (u v : (ZMod q)ˣ) :
    (∑ χ : DirichletCharacter ℂ q, χ (u : ZMod q) * starRingEnd ℂ (χ (v : ZMod q))) =
      if u = v then (q.totient : ℂ) else 0 := by
  classical
  simp_rw [conj_char_unit]
  have he : (∑ χ : DirichletCharacter ℂ q, χ (u : ZMod q) * χ ((v : ZMod q)⁻¹)) =
      ∑ χ : DirichletCharacter ℂ q, χ ((v : ZMod q)⁻¹) * χ (u : ZMod q) := by
    apply Finset.sum_congr rfl
    intro χ hχ
    ring
  rw [he]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ v.isUnit]
  simp only [Units.val_inj, eq_comm]

/-- The polarized finite character identity. -/
theorem character_inner_identity (a b : (ZMod q)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, characterSum χ a * starRingEnd ℂ (characterSum χ b)) =
      (q.totient : ℂ) * ∑ u : (ZMod q)ˣ, a u * starRingEnd ℂ (b u) := by
  classical
  unfold characterSum
  simp only [map_sum, map_mul]
  calc
    _ = ∑ χ : DirichletCharacter ℂ q, ∑ u : (ZMod q)ˣ, ∑ v : (ZMod q)ˣ,
        (a u * χ (u : ZMod q)) * (starRingEnd ℂ (b v) * starRingEnd ℂ (χ (v : ZMod q))) := by
      apply Finset.sum_congr rfl
      intro χ hχ
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.mul_sum]
    _ = ∑ u : (ZMod q)ˣ, ∑ v : (ZMod q)ˣ,
        a u * starRingEnd ℂ (b v) *
          (∑ χ : DirichletCharacter ℂ q, χ (u : ZMod q) * starRingEnd ℂ (χ (v : ZMod q))) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v hv
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ hχ
      ring
    _ = ∑ u : (ZMod q)ˣ, (q.totient : ℂ) * (a u * starRingEnd ℂ (b u)) := by
      apply Finset.sum_congr rfl
      intro u hu
      simp only [unit_orthogonality]
      simp
      ring
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- Parseval for all Dirichlet characters of an arbitrary nonzero modulus. -/
theorem character_parseval (a : (ZMod q)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖characterSum χ a‖ ^ 2) =
      (q.totient : ℝ) * ∑ u : (ZMod q)ˣ, ‖a u‖ ^ 2 := by
  have h := character_inner_identity a a
  simp only [Complex.mul_conj'] at h
  exact_mod_cast h

/-- Multiplicative convolution diagonalizes under each character sum. -/
theorem characterSum_convolution (χ : DirichletCharacter ℂ q) (a b : (ZMod q)ˣ → ℂ) :
    characterSum χ (mulConvolution a b) = characterSum χ a * characterSum χ b := by
  classical
  unfold characterSum mulConvolution
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  rw [← Equiv.sum_comp (Equiv.mulLeft v) (fun u : (ZMod q)ˣ =>
    a v * b (v⁻¹ * u) * χ (u : ZMod q))]
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left, Units.val_mul, map_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  ring

/-- The exact fourth moment is the second moment of multiplicative convolution. -/
theorem character_fourth_identity (a : (ZMod q)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖characterSum χ a‖ ^ 4) =
      (q.totient : ℝ) * ∑ u : (ZMod q)ˣ, ‖mulConvolution a a u‖ ^ 2 := by
  have h := character_parseval (mulConvolution a a)
  simp only [characterSum_convolution, norm_mul] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro χ hχ
  ring

end DirichletWeylBound.CharacterMoments
