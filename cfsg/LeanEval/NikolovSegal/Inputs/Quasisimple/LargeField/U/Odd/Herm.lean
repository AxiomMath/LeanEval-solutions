module

public import Mathlib
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.U.Odd.Heis
public import CFSG.ClassicalGroups.Unitary.Form

/-!
# Hermitian half-solutions (node `lfUO-herm`)

If `B* = B` there is `S` with `S + S* = B`; moreover for `z ≠ 0` and a compatible `y` one can
prescribe `S z = y`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.UO

open NikolovSegal.Quasisimple.Width.SU CFSG.ClassicalGroups.Unitary
open Matrix hiding J

variable {F : Type*} [Field F] {σ : F ≃+* F} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exists_half (hσ : IsUnitaryInvolution σ) [LinearOrder ι] (B : Matrix ι ι F)
    (hB : cj σ B = B) : ∃ S : Matrix ι ι F, S + cj σ S = B := by
  have hB' : ∀ i j, σ (B j i) = B i j := fun i j => by
    have := congrFun (congrFun hB i) j
    simpa using this
  have hd : ∀ i, ∃ c : F, c + σ c = B i i := fun i => hσ.trace_surj _ (hB' i i)
  choose c hc using hd
  refine ⟨Matrix.of fun i j => if i < j then B i j else if i = j then c i else 0, ?_⟩
  ext i j
  simp only [Matrix.add_apply, cj_apply, Matrix.of_apply]
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.not_gt, h.ne', hB']
  · subst h; simp [hc]
  · simp [h, h.not_gt, h.ne, h.ne', hB']

theorem dot_cj (hσ : IsUnitaryInvolution σ) (S : Matrix ι ι F) (z : ι → F) :
    ∑ i, σ (z i) * ((cj σ S) *ᵥ z) i = σ (∑ i, σ (z i) * (S *ᵥ z) i) := by
  simp only [Matrix.mulVec, dotProduct, cj_apply, map_sum, map_mul, hσ.invol, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

theorem exists_herm_solve (hσ : IsUnitaryInvolution σ) [LinearOrder ι] (z y : ι → F) (hz : z ≠ 0)
    (B : Matrix ι ι F) (hB : cj σ B = B)
    (hc : (∑ i, σ (z i) * y i) + σ (∑ i, σ (z i) * y i) = ∑ i, σ (z i) * (B *ᵥ z) i) :
    ∃ S : Matrix ι ι F, S + cj σ S = B ∧ S *ᵥ z = y := by
  obtain ⟨S₀, hS₀⟩ := exists_half hσ B hB
  obtain ⟨j0, hj0⟩ : ∃ j0, z j0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (funext h)
  set lam : ι → F := fun j => if j = j0 then (z j0)⁻¹ else 0 with hlam
  have hlz : ∑ j, lam j * z j = 1 := by
    simp [hlam, Finset.sum_ite_eq', hj0]
  set r : ι → F := y - S₀ *ᵥ z with hr
  set ζ : F := ∑ i, σ (z i) * r i with hζ
  have hζs : σ ζ = - ζ := by
    have h1 : ∑ i, σ (z i) * (S₀ *ᵥ z) i + σ (∑ i, σ (z i) * (S₀ *ᵥ z) i) =
        ∑ i, σ (z i) * (B *ᵥ z) i := by
      rw [← hS₀, ← dot_cj hσ, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [Matrix.add_mulVec, Pi.add_apply]; ring
    have : σ ζ + ζ = 0 := by
      rw [hζ, hr]
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, map_sub]
      linear_combination hc - h1
    linear_combination this
  let R : Matrix ι ι F := Matrix.of fun i j => r i * lam j - σ (lam i) * σ (r j) + (-ζ) * σ (lam i)
      * lam j
  refine ⟨S₀ + R, ?_, ?_⟩
  · have : R + cj σ R = 0 := by
      ext i j
      simp only [R, Matrix.add_apply, cj_apply, Matrix.of_apply, Matrix.zero_apply, map_add,
          map_sub,
        map_mul, hσ.invol, map_neg, hζs]
      ring
    rw [cj_add, ← add_assoc, add_assoc S₀, add_comm R, ← add_assoc, hS₀, add_assoc, this, add_zero]
  · have hRz : R *ᵥ z = r := by
      ext i
      simp only [R, Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul, sub_mul,
          Finset.sum_add_distrib,
        Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      have h2 : ∑ j, σ (r j) * z j = σ ζ := by
        rw [hζ]; simp [map_sum, map_mul, hσ.invol, mul_comm]
      have h3 : ∑ j, lam j * z j = 1 := hlz
      rw [h3, h2, hζs]
      ring
    rw [Matrix.add_mulVec, hRz, hr]
    abel
end NikolovSegal.Quasisimple.LargeField.UO
