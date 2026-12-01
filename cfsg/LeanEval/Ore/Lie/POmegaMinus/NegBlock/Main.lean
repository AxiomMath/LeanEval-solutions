module

import TauCeti.Algebra.Group.Units.Basic

public import LeanEval.Ore.Lie.POmegaMinus.NegBlock.NoEig
public import LeanEval.Ore.Lie.POmegaMinus.NegBlock.PhiEmb
public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.StepGen
public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.Induction

/-!
# The Levi block `-1` (odd characteristic): `zlow · emb(-1) · zup` is a commutator in `Ω_{m+1}`
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix TauCeti QuadraticMap CliffordAlgebra CFSG.ClassicalGroups.Orthogonal
  CFSG.ClassicalInvolution CFSG.LieType.Universal.Spin CFSG.LeanEval.Ore.SU3
open scoped commutatorElement

variable {K : Type} [Field K] {b c : K}

theorem root_contra (h2 : (2 : K) ≠ 0) (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (e : K)
    (he : e * e = b ^ 2 - 4 * c) : False := by
  apply hbc ((-b + e) / 2)
  field_simp
  linear_combination he

theorem unit_sq_ne_one (u : Kˣ) (h1 : u ≠ 1) (h2 : u ≠ -1) : (u : K) * (u : K) ≠ 1 := by
  intro h
  have : ((u : K) - 1) * ((u : K) + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h | h
  · exact h1 (Units.ext (by rw [Units.val_one]; linear_combination h))
  · exact h2 (Units.ext (by rw [Units.val_neg, Units.val_one]; linear_combination h))

theorem negBlock_odd [Finite K] (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (h2 : (2 : K) ≠ 0)
    (m : ℕ) (hm : 1 ≤ m) (hq : 4 * m + 6 ≤ Nat.card K)
    {w₁ w₂ : Idx (m + 1) → K} (h₁ : IsW w₁) (h₂ : IsW w₂)
    (hneg : (-1 : GL (Idx m) K) ∈ OmegaM m K b c) :
    IsCommIn (OmegaM (m + 1) K b c) (zlow b c w₁ h₁ * embGL0 m K (-1) * zup b c w₂ h₂) := by
  classical
  haveI : Invertible (2 : K) := invertibleOfNonzero h2
  have hsq := neg_isSquare_of_mem_omega h2 hbc hm hneg
  have hEven : Even m := by
    rcases Nat.even_or_odd m with h | h
    · exact h
    · exfalso
      rw [h.neg_one_pow] at hsq
      obtain ⟨e, he⟩ := hsq
      exact root_contra h2 hbc e (by linear_combination -he)
  obtain ⟨k, rfl⟩ := hEven
  rw [Even.neg_one_pow (⟨k, rfl⟩ : Even (k + k)), one_mul] at hsq
  obtain ⟨d, hdd0⟩ := hsq
  have hdd : d * d = 4 * c - b ^ 2 := hdd0.symm
  have h4c : 4 * c - b ^ 2 ≠ 0 := by
    intro h
    apply hbc (-b / 2)
    field_simp
    linear_combination h
  have hd : d ≠ 0 := by
    rintro rfl
    exact h4c (by rw [← hdd]; ring)
  have hnsq : ∀ r : K, r * r ≠ -1 := by
    intro r hr
    exact root_contra h2 hbc (r * d) (by linear_combination (d * d) * hr - hdd)
  have hjm : 0 < k + k := by omega
  set j0 : Fin (k + k) := ⟨0, hjm⟩ with hj0
  have hxI : (xG k hd hdd : GL (Idx (k + k)) K) ∈ Iso (k + k) K b c :=
    iso_of_isoG' b c (xG_mem hd hdd)
  have hy'G : (yG k b * cG k j0 : GL (Idx (k + k)) K) ∈ IsoG (Q (k + k) K b c) :=
    (IsoG _).mul_mem yG_mem (cG_mem j0)
  have hy'I : (yG k b * cG k j0 : GL (Idx (k + k)) K) ∈ Iso (k + k) K b c :=
    iso_of_isoG' b c hy'G
  have hs : (qs (k + k) K b c).Nondegenerate := nondegenerate_quadMinus_of_finite (k + k + 1) K hbc
  set Φx := detSpinorNorm hs ⟨toLinEquiv (Idx (k + k)) K (xG k hd hdd), iso_mem_og b c hxI⟩ with hΦx
  set Φy := detSpinorNorm hs ⟨toLinEquiv (Idx (k + k)) K (yG k b * cG k j0), iso_mem_og b c hy'I⟩
    with hΦy
  have hdetx : Φx.1 = 1 := by
    apply Units.ext
    rw [hΦx, detSpinorNorm_apply]
    show ((orthogonalDet (qs (k + k) K b c) _ : Kˣ) : K) = ((1 : Kˣ) : K)
    rw [orthogonalDet_toLin, coe_xG, det_xM hd hdd, Units.val_one]
  have hdety : Φy.1 = 1 := by
    apply Units.ext
    rw [hΦy, detSpinorNorm_apply]
    show ((orthogonalDet (qs (k + k) K b c) _ : Kˣ) : K) = ((1 : Kˣ) : K)
    rw [orthogonalDet_toLin, Units.val_mul, coe_yG, coe_cG, Matrix.det_mul, det_yM, det_cM,
      Units.val_one]
    norm_num
  have hcard : 4 < Nat.card K - 1 := by omega
  obtain ⟨α, hαF, hαcl⟩ := exists_unit_class Φx.2⁻¹ ({1, -1} : Finset Kˣ)
    (by
      have : ({1, -1} : Finset Kˣ).card ≤ 2 := Finset.card_le_two
      omega)
  obtain ⟨τ, -, hτcl⟩ := exists_unit_class Φy.2⁻¹ (∅ : Finset Kˣ) (by simp; omega)
  have hα1 : α ≠ 1 := fun h => hαF (by simp [h])
  have hα2 : α ≠ -1 := fun h => hαF (by simp [h])
  have hcl : squareClassHom α * Φx.2 = 1 := by rw [hαcl, inv_mul_cancel]
  have hcl' : squareClassHom τ * Φy.2 = 1 := by rw [hτcl, inv_mul_cancel]
  have hhΩ := mem_omega_Dt_emb hbc (by omega) (xG k hd hdd) hxI α hdetx hcl
  have hkΩ := mem_omega_Dt_emb hbc (by omega) (yG k b * cG k j0) hy'I τ hdety hcl'
  have n1 : NoEig ((xG k hd hdd : GL (Idx (k + k)) K) : Matrix (Idx (k + k)) (Idx (k + k)) K)
      (α : K) :=
    noEig_xM hd hdd hnsq (α : K) (unit_sq_ne_one α hα1 hα2)
  have n2 : NoEig ((xG k hd hdd : GL (Idx (k + k)) K) : Matrix (Idx (k + k)) (Idx (k + k)) K)
      ((α⁻¹ : Kˣ) : K) :=
    noEig_xM hd hdd hnsq _ (unit_sq_ne_one α⁻¹ (by simpa using hα1) (by
      intro h; apply hα2; simpa using congrArg (fun z => z⁻¹) h))
  obtain ⟨β, hβ⟩ := exists_ne_one_unit (K := K) (by omega)
  have := step_comm_gen b c β hβ (xG k hd hdd) (yG k b * cG k j0) (xG_mem hd hdd) hy'G α τ hhΩ hkΩ
    n1 n2 h₁ h₂
  rw [comm_x_y' hd hdd j0] at this
  exact this

end CFSG.LeanEval.Ore.OmegaMinus
