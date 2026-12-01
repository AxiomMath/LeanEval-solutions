module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.ForMathlib.AddCharSum

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# A Jacobi-type sum over an affine hyperplane

For a finite field `F` of odd characteristic, `ι` a nonempty finite type of even cardinality and
nonzero coefficients `c : ι → F`, the sum `∑_{y, ∑ c_i y_i = 1} ∏ χ(y_i)` of the quadratic character
`χ` is nonzero.  Proof: additive-character expansion of the hyperplane indicator and the Gauss sum
identity `G² = χ(-1) q`.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The quadratic character of `F` with complex values. -/
noncomputable def quadCharC (F : Type*) [Field F] [Fintype F] [DecidableEq F] : MulChar F ℂ :=
  (quadraticChar F).ringHomComp (Int.castRingHom ℂ)

theorem quadCharC_apply (a : F) : quadCharC F a = (quadraticChar F a : ℂ) := by simp [quadCharC]

theorem quadCharC_isQuadratic : (quadCharC F).IsQuadratic := by
  intro a
  rcases quadraticChar_isQuadratic F a with h | h | h <;> simp [quadCharC_apply, h]

/-- The complex quadratic character is nontrivial in odd characteristic. -/
theorem quadCharC_ne_one (hF : ringChar F ≠ 2) : quadCharC F ≠ 1 := by
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hF
  intro h
  have h1 := congrArg (fun χ : MulChar F ℂ => χ (a : F)) h
  simp only [quadCharC_apply, MulChar.one_apply a.isUnit, ha] at h1
  norm_num at h1

theorem quadCharC_sq {a : F} (ha : a ≠ 0) : quadCharC F a ^ 2 = 1 := by
  rw [quadCharC_apply]
  exact_mod_cast quadraticChar_sq_one ha

/-- The Jacobi-type sum of `∏ χ(yᵢ)` over the affine hyperplane `∑ cᵢ yᵢ = 1` (all `cᵢ ≠ 0`, an even number of coordinates, `χ` quadratic) is nonzero; this gives the nonvanishing of the top Betti contribution (Sawin–Shusterman §2). -/
theorem jacobiHyperplaneSum_ne_zero (hF : ringChar F ≠ 2) {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (hι : Even (Fintype.card ι)) (c : ι → F) (hc : ∀ i, c i ≠ 0) :
    ∑ y ∈ univ.filter (fun y : ι → F => ∑ i, c i * y i = 1), ∏ i, quadCharC F (y i) ≠ 0 := by
  set χ := quadCharC F with hχ
  have hχ1 : χ ≠ 1 := quadCharC_ne_one hF
  have hχ2 : χ.IsQuadratic := quadCharC_isQuadratic
  obtain ⟨ψ, hψ1⟩ : ∃ ψ : AddChar F ℂ, ψ 1 ≠ 1 :=
    (AddChar.exists_apply_ne_zero (a := (1 : F))).2 one_ne_zero
  have hψ : ψ.IsPrimitive := by
    intro a ha h
    have := congrArg (fun φ : AddChar F ℂ => φ a⁻¹) h
    simp only [AddChar.mulShift_apply, mul_inv_cancel₀ ha, AddChar.one_apply] at this
    exact hψ1 this
  set G := gaussSum χ ψ with hG
  have hG2 : G ^ 2 = χ (-1) * Fintype.card F := gaussSum_sq hχ1 hχ2 hψ
  have hGne : G ≠ 0 := by
    intro h0
    rw [h0] at hG2
    have : (χ (-1)) ≠ 0 := by
      rw [hχ, quadCharC_apply]
      have := quadraticChar_dichotomy (F := F) (a := -1) (neg_ne_zero.2 one_ne_zero)
      rcases this with h | h <;> simp [h]
    have hq : (Fintype.card F : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp at hG2
    tauto
  -- expansion of the indicator
  have key : (Fintype.card F : ℂ) * ∑ y ∈ univ.filter (fun y : ι → F => ∑ i, c i * y i = 1),
      ∏ i, χ (y i) = ∑ a : F, ψ (-a) * ∏ i, gaussSum χ (ψ.mulShift (a * c i)) := by
    have h1 : ∀ y : ι → F, (Fintype.card F : ℂ) * (if ∑ i, c i * y i = 1 then (1 : ℂ) else 0) =
        ∑ a : F, ψ (a * ((∑ i, c i * y i) - 1)) := by
      intro y
      rw [AddChar.sum_mulShift _ hψ]
      by_cases h : ∑ i, c i * y i = 1
      · simp [h]
      · rw [if_neg h, if_neg (sub_ne_zero.2 h)]; simp
    calc (Fintype.card F : ℂ) * ∑ y ∈ univ.filter (fun y : ι → F => ∑ i, c i * y i = 1),
          ∏ i, χ (y i)
        = ∑ y : ι → F, (Fintype.card F : ℂ) * (if ∑ i, c i * y i = 1 then (1 : ℂ) else 0) *
            ∏ i, χ (y i) := by
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun y _ => ?_
          split_ifs <;> simp
      _ = ∑ y : ι → F, ∑ a : F, ψ (-a) * ∏ i, (χ (y i) * ψ (a * c i * y i)) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [h1, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          have : ∏ i, ψ (a * c i * y i) = ψ (a * ∑ i, c i * y i) := by
            rw [Finset.mul_sum, AddChar.map_sum_eq_prod]
            exact Finset.prod_congr rfl fun i _ => by rw [mul_assoc]
          rw [Finset.prod_mul_distrib, this, show a * (∑ i, c i * y i - 1) =
            a * ∑ i, c i * y i + -a by ring, AddChar.map_add_eq_mul]
          ring
      _ = ∑ a : F, ψ (-a) * ∏ i, gaussSum χ (ψ.mulShift (a * c i)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          have : ∏ i, gaussSum χ (ψ.mulShift (a * c i)) =
              ∑ y : ι → F, ∏ i, (χ (y i) * ψ (a * c i * y i)) := by
            have : ∀ i, gaussSum χ (ψ.mulShift (a * c i)) = ∑ x : F, χ x * ψ (a * c i * x) := by
              intro i
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [AddChar.mulShift_apply]
            simp_rw [this]
            rw [Finset.prod_univ_sum]
            simp [Fintype.piFinset_univ]
          rw [this]
  have hterm : ∀ a : F, a ≠ 0 → ψ (-a) * ∏ i, gaussSum χ (ψ.mulShift (a * c i)) =
      ψ (-a) * (G ^ Fintype.card ι * ∏ i, χ (c i)) := by
    intro a ha
    congr 1
    have : ∀ i, gaussSum χ (ψ.mulShift (a * c i)) = χ a * χ (c i) * G := by
      intro i
      have hu := gaussSum_mulShift_eq χ ψ (Units.mk0 (a * c i) (mul_ne_zero ha (hc i)))
      simp only [Units.val_mk0] at hu
      rw [hu, hχ2.inv, map_mul]
    simp_rw [this]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_univ]
    obtain ⟨m, hm⟩ := hι
    have : χ a ^ Fintype.card ι = 1 := by
      rw [hm, ← two_mul, pow_mul, quadCharC_sq ha, one_pow]
    rw [this]; ring
  have hzero : ∏ i, gaussSum χ (ψ.mulShift (0 * c i)) = 0 := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [zero_mul, gaussSum, AddChar.mulShift_apply, mul_zero, AddChar.map_zero_eq_one,
      mul_one]
    exact MulChar.sum_eq_zero_of_ne_one hχ1
  have hsumψ : ∑ a : F, ψ (-a) = 0 := by
    rw [Fintype.sum_equiv (Equiv.neg F) (fun a => ψ (-a)) (fun a => ψ a) (fun a => rfl)]
    exact AddChar.sum_eq_zero_of_ne_one (fun h => hψ1 (by rw [h]; rfl))
  have hrhs : ∑ a : F, ψ (-a) * ∏ i, gaussSum χ (ψ.mulShift (a * c i)) =
      -(G ^ Fintype.card ι * ∏ i, χ (c i)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), hzero, mul_zero, zero_add,
      Finset.sum_congr rfl (fun a ha => hterm a (Finset.ne_of_mem_erase ha)), ← Finset.sum_mul]
    have : ∑ a ∈ univ.erase (0 : F), ψ (-a) = -1 := by
      have := Finset.add_sum_erase univ (fun a : F => ψ (-a)) (Finset.mem_univ (0 : F))
      rw [hsumψ] at this
      rw [neg_zero, AddChar.map_zero_eq_one] at this
      linear_combination this
    rw [this]; ring
  intro hJ
  rw [hJ, mul_zero, hrhs] at key
  have hP : ∏ i, χ (c i) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    rw [hχ, quadCharC_apply]
    have := quadraticChar_dichotomy (hc i)
    rcases this with h | h <;> simp [h]
  have : G ^ Fintype.card ι * ∏ i, χ (c i) ≠ 0 := mul_ne_zero (pow_ne_zero _ hGne) hP
  exact this (neg_eq_zero.1 key.symm)

end ChowlaAndTwinPrimeOverFqT
