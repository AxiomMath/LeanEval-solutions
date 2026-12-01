module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.OrthMinus
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.OrthNorm

/-!
# The similitude `D_μ` of the minus model (node `lf-autform`)

`D_μ` multiplies the `x`-coordinates of the hyperbolic part by `μ` and acts on the anisotropic plane
by the matrix `[[u, -c v], [v, u + b v]]` with `u² + b u v + c v² = μ`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.AutForm

open Matrix CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
open CFSG.ComponentClassification.CatalogueBOrthogonalPointData

noncomputable section

variable {n : ℕ} (hn1 : 1 ≤ n) {K : Type} [Field K] (b c : K)

/-- The linear map `D_μ` (for given `u v` with `u² + b u v + c v² = μ`). -/
@[expose] def minusDl (μ u v : K) : (Fin (2 * n) → K) →ₗ[K] (Fin (2 * n) → K) where
  toFun w a :=
    if a = mT0 n hn1 then u * w (mT0 n hn1) - c * v * w (mT1 n hn1)
    else if a = mT1 n hn1 then v * w (mT0 n hn1) + (u + b * v) * w (mT1 n hn1)
    else if a ∈ Set.range (mE n hn1) then μ * w a else w a
  map_add' x y := by
    funext a
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' t x := by
    funext a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

theorem minusDl_mE (μ u v : K) (w : Fin (2 * n) → K) (i : Fin (n - 1)) :
    minusDl hn1 b c μ u v w (mE n hn1 i) = μ * w (mE n hn1 i) := by
  simp [minusDl, mE_ne_mT0 hn1 i, mE_ne_mT1 hn1 i]

theorem minusDl_mF (μ u v : K) (w : Fin (2 * n) → K) (i : Fin (n - 1)) :
    minusDl hn1 b c μ u v w (mF n hn1 i) = w (mF n hn1 i) := by
  simp [minusDl, mF_ne_mT0 hn1 i, mF_ne_mT1 hn1 i, fun x => mE_ne_mF hn1 x i]

theorem minusDl_mT0 (μ u v : K) (w : Fin (2 * n) → K) :
    minusDl hn1 b c μ u v w (mT0 n hn1) = u * w (mT0 n hn1) - c * v * w (mT1 n hn1) := by
  simp [minusDl]

theorem minusDl_mT1 (μ u v : K) (w : Fin (2 * n) → K) :
    minusDl hn1 b c μ u v w (mT1 n hn1) = v * w (mT0 n hn1) + (u + b * v) * w (mT1 n hn1) := by
  simp [minusDl, (mT0_ne_mT1 hn1).symm]

theorem minusDl_quad (μ u v : K) (huv : u ^ 2 + b * u * v + c * v ^ 2 = μ)
    (w : Fin (2 * n) → K) :
    coordinateQuadMinus n K hn1 b c (minusDl hn1 b c μ u v w) =
      μ * coordinateQuadMinus n K hn1 b c w := by
  rw [minusQuad_apply, minusQuad_apply, minusDl_mT0, minusDl_mT1]
  conv_rhs => rw [mul_add, Finset.mul_sum]
  have h : ∀ i : Fin (n - 1), minusDl hn1 b c μ u v w (mE n hn1 i) *
      minusDl hn1 b c μ u v w (mF n hn1 i) = μ * (w (mE n hn1 i) * w (mF n hn1 i)) := by
    intro i; rw [minusDl_mE, minusDl_mF]; ring
  rw [Finset.sum_congr rfl fun i _ => h i]
  congr 1
  rw [← huv]; ring

theorem minusDl_support (μ u v : K) (j i : Fin (2 * n))
    (h : minusDl hn1 b c μ u v (Pi.single j 1) i ≠ 0) :
    i = j ∨ ((i = mT0 n hn1 ∨ i = mT1 n hn1) ∧ (j = mT0 n hn1 ∨ j = mT1 n hn1)) := by
  by_contra hcon
  apply h
  have hcon' : i ≠ j ∧ ((i = mT0 n hn1 ∨ i = mT1 n hn1) → ¬(j = mT0 n hn1 ∨ j = mT1 n hn1)) := by
    refine ⟨fun hij => hcon (Or.inl hij), fun hi hj => hcon (Or.inr ⟨hi, hj⟩)⟩
  simp only [minusDl, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hi0 : i = mT0 n hn1
  · have hj := hcon'.2 (Or.inl hi0)
    push Not at hj
    have e0 : (Pi.single j (1 : K) : Fin (2 * n) → K) (mT0 n hn1) = 0 :=
      Pi.single_eq_of_ne (Ne.symm hj.1) _
    have e1 : (Pi.single j (1 : K) : Fin (2 * n) → K) (mT1 n hn1) = 0 :=
      Pi.single_eq_of_ne (Ne.symm hj.2) _
    simp [hi0, e0, e1]
  by_cases hi1 : i = mT1 n hn1
  · have hj := hcon'.2 (Or.inr hi1)
    push Not at hj
    have e0 : (Pi.single j (1 : K) : Fin (2 * n) → K) (mT0 n hn1) = 0 :=
      Pi.single_eq_of_ne (Ne.symm hj.1) _
    have e1 : (Pi.single j (1 : K) : Fin (2 * n) → K) (mT1 n hn1) = 0 :=
      Pi.single_eq_of_ne (Ne.symm hj.2) _
    simp [hi1, hi0, e0, e1]
  · have hij : (Pi.single j (1 : K) : Fin (2 * n) → K) i = 0 := Pi.single_eq_of_ne hcon'.1 _
    simp [hi0, hi1, hij]


theorem minusDl_injective [Finite K] (μ u v : K) (hμ : μ ≠ 0)
    (huv : u ^ 2 + b * u * v + c * v ^ 2 = μ) : Function.Injective (minusDl hn1 b c μ u v) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  have hcoord : ∀ a, minusDl hn1 b c μ u v w a = 0 := fun a => by rw [hw]; rfl
  have h0 := hcoord (mT0 n hn1)
  have h1 := hcoord (mT1 n hn1)
  rw [minusDl_mT0] at h0
  rw [minusDl_mT1] at h1
  have e0 : μ * w (mT0 n hn1) = 0 := by
    rw [← huv]; linear_combination (u + b * v) * h0 + c * v * h1
  have e1 : μ * w (mT1 n hn1) = 0 := by
    rw [← huv]; linear_combination (-v) * h0 + u * h1
  have w0 : w (mT0 n hn1) = 0 := (mul_eq_zero.1 e0).resolve_left hμ
  have w1 : w (mT1 n hn1) = 0 := (mul_eq_zero.1 e1).resolve_left hμ
  funext a
  obtain ⟨x, rfl⟩ := (minusIndexEquiv n hn1).surjective a
  rcases x with i | i | k
  · have := hcoord (mE n hn1 i)
    rw [minusDl_mE] at this
    exact (mul_eq_zero.1 this).resolve_left hμ
  · have := hcoord (mF n hn1 i)
    rw [minusDl_mF] at this
    exact this
  · fin_cases k
    · exact w0
    · exact w1

/-- The similitude `D_μ` as an element of `GL`. -/
@[expose] def minusD [Finite K] (μ u v : K) (hμ : μ ≠ 0)
    (huv : u ^ 2 + b * u * v + c * v ^ 2 = μ) : GL (Fin (2 * n)) K :=
  matrixLinearIso.symm (LinearEquiv.ofInjectiveEndo (minusDl hn1 b c μ u v)
    (minusDl_injective hn1 b c μ u v hμ huv))

theorem minusD_mulVec [Finite K] (μ u v : K) (hμ : μ ≠ 0)
    (huv : u ^ 2 + b * u * v + c * v ^ 2 = μ) (w : Fin (2 * n) → K) :
    (minusD hn1 b c μ u v hμ huv).val *ᵥ w = minusDl hn1 b c μ u v w := by
  have h := matrixLinearEquiv_apply (minusD hn1 b c μ u v hμ huv) w
  rw [← h]
  change matrixLinearIso (matrixLinearIso.symm _) w = _
  rw [MulEquiv.apply_symm_apply]
  rfl

end

end NikolovSegal.Quasisimple.LargeField.AutForm
