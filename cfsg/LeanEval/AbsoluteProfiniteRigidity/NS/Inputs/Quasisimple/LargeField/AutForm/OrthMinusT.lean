module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.OrthMinus
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.OrthMinusD

/-!
# The tail map `T_{r,i}` of the minus model (node `lf-autform`)

`T` is the identity on the hyperbolic part and acts on the anisotropic plane by `[[1, r], [0, i]]`;
it intertwines the field twist `σ` of the form (`q_{b,c} ∘ M = q_{σb,σc}`).
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.AutForm

open Matrix CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
open CFSG.ComponentClassification.CatalogueBOrthogonalPointData

noncomputable section

variable {n : ℕ} (hn1 : 1 ≤ n) {K : Type} [Field K] (b c : K)

@[expose] def minusTl (r i : K) : (Fin (2 * n) → K) →ₗ[K] (Fin (2 * n) → K) where
  toFun w a :=
    if a = mT0 n hn1 then w (mT0 n hn1) + r * w (mT1 n hn1)
    else if a = mT1 n hn1 then i * w (mT1 n hn1) else w a
  map_add' x y := by
    funext a
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' t x := by
    funext a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

theorem minusTl_mE (r i : K) (w : Fin (2 * n) → K) (j : Fin (n - 1)) :
    minusTl hn1 r i w (mE n hn1 j) = w (mE n hn1 j) := by
  simp [minusTl, mE_ne_mT0 hn1 j, mE_ne_mT1 hn1 j]

theorem minusTl_mF (r i : K) (w : Fin (2 * n) → K) (j : Fin (n - 1)) :
    minusTl hn1 r i w (mF n hn1 j) = w (mF n hn1 j) := by
  simp [minusTl, mF_ne_mT0 hn1 j, mF_ne_mT1 hn1 j]

theorem minusTl_mT0 (r i : K) (w : Fin (2 * n) → K) :
    minusTl hn1 r i w (mT0 n hn1) = w (mT0 n hn1) + r * w (mT1 n hn1) := by
  simp [minusTl]

theorem minusTl_mT1 (r i : K) (w : Fin (2 * n) → K) :
    minusTl hn1 r i w (mT1 n hn1) = i * w (mT1 n hn1) := by
  simp [minusTl, (mT0_ne_mT1 hn1).symm]

theorem minusTl_quad (r i : K) (w : Fin (2 * n) → K) :
    coordinateQuadMinus n K hn1 b c (minusTl hn1 r i w) =
      ∑ j : Fin (n - 1), w (mE n hn1 j) * w (mF n hn1 j) +
        ((w (mT0 n hn1) + r * w (mT1 n hn1)) ^ 2 +
          b * (w (mT0 n hn1) + r * w (mT1 n hn1)) * (i * w (mT1 n hn1)) +
          c * (i * w (mT1 n hn1)) ^ 2) := by
  rw [minusQuad_apply, minusTl_mT0, minusTl_mT1]
  simp only [minusTl_mE, minusTl_mF]

theorem minusTl_support (r i : K) (j a : Fin (2 * n))
    (h : minusTl hn1 r i (Pi.single j 1) a ≠ 0) :
    a = j ∨ ((a = mT0 n hn1 ∨ a = mT1 n hn1) ∧ (j = mT0 n hn1 ∨ j = mT1 n hn1)) := by
  by_contra hcon
  apply h
  have hcon' : a ≠ j ∧ ((a = mT0 n hn1 ∨ a = mT1 n hn1) →
      ¬(j = mT0 n hn1 ∨ j = mT1 n hn1)) :=
    ⟨fun hij => hcon (Or.inl hij), fun hi hj => hcon (Or.inr ⟨hi, hj⟩)⟩
  simp only [minusTl, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hi0 : a = mT0 n hn1
  · have hj := hcon'.2 (Or.inl hi0)
    push Not at hj
    have e0 : (Pi.single j (1 : K) : Fin (2 * n) → K) (mT0 n hn1) = 0 :=
      Pi.single_eq_of_ne (Ne.symm hj.1) _
    have e1 : (Pi.single j (1 : K) : Fin (2 * n) → K) (mT1 n hn1) = 0 :=
      Pi.single_eq_of_ne (Ne.symm hj.2) _
    simp [hi0, e0, e1]
  by_cases hi1 : a = mT1 n hn1
  · have hj := hcon'.2 (Or.inr hi1)
    push Not at hj
    have e1 : (Pi.single j (1 : K) : Fin (2 * n) → K) (mT1 n hn1) = 0 :=
      Pi.single_eq_of_ne (Ne.symm hj.2) _
    simp [hi1, hi0, e1, (mT0_ne_mT1 hn1).symm]
  · have hij : (Pi.single j (1 : K) : Fin (2 * n) → K) a = 0 := Pi.single_eq_of_ne hcon'.1 _
    simp [hi0, hi1, hij]

theorem minusTl_injective (r i : K) (hi : i ≠ 0) : Function.Injective (minusTl hn1 r i) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  have hcoord : ∀ a, minusTl hn1 r i w a = 0 := fun a => by rw [hw]; rfl
  have h0 := hcoord (mT0 n hn1)
  have h1 := hcoord (mT1 n hn1)
  rw [minusTl_mT0] at h0
  rw [minusTl_mT1] at h1
  have w1 : w (mT1 n hn1) = 0 := (mul_eq_zero.1 h1).resolve_left hi
  have w0 : w (mT0 n hn1) = 0 := by rw [w1] at h0; simpa using h0
  funext a
  obtain ⟨x, rfl⟩ := (minusIndexEquiv n hn1).surjective a
  rcases x with j | j | k
  · have := hcoord (mE n hn1 j)
    rwa [minusTl_mE] at this
  · have := hcoord (mF n hn1 j)
    rwa [minusTl_mF] at this
  · fin_cases k
    · exact w0
    · exact w1

@[expose] def minusT [Finite K] (r i : K) (hi : i ≠ 0) : GL (Fin (2 * n)) K :=
  matrixLinearIso.symm (LinearEquiv.ofInjectiveEndo (minusTl hn1 r i)
    (minusTl_injective hn1 r i hi))

theorem minusT_mulVec [Finite K] (r i : K) (hi : i ≠ 0) (w : Fin (2 * n) → K) :
    (minusT hn1 r i hi).val *ᵥ w = minusTl hn1 r i w := by
  have h := matrixLinearEquiv_apply (minusT hn1 r i hi) w
  rw [← h]
  change matrixLinearIso (matrixLinearIso.symm _) w = _
  rw [MulEquiv.apply_symm_apply]
  rfl

end

end NikolovSegal.Quasisimple.LargeField.AutForm
