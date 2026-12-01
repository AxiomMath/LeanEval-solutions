module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.ChartIso

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Affine chart of an `𝔽_q`-rational arrangement (task FROB-b)

For linear forms `f i j ∈ 𝔽_q` (`i ≤ r`, `j ≤ t`) with `f 0 ≠ 0`, an invertible matrix `M` over `𝔽_q`
with `ℓ_0 ∘ M = x_0` (`exists_chartMatrix`) gives the affine polynomial
`chartPoly f M = ∏_{i ≥ 1} ℓ_i(M(1, y)) ∈ 𝔽_q[y₁..y_t]`, and for `r + 1` even
(`sum_chi_chartPoly`) the point count of the projective arrangement over any finite extension `E`
is the affine one: `∑_{x ∈ E^{t+1}} χ_E(∏ ℓ_i(x)) = (|E| - 1) ∑_{y ∈ E^t} χ_E(G₀(y))`.
-/

@[expose] public section

namespace ChowlaDraft
namespace LocalModel

open MvPolynomial Matrix

/-- Point count in a chart, over a field `E`: if `c 0 = (1, 0, …, 0)` and `r + 1` is even then the
sum of `χ_E(∏ᵢ ∑ₗ cᵢₗ xₗ)` over `E^{t+1}` is `(|E|-1)` times the affine sum. -/
theorem sum_chi_chart {E : Type*} [Field E] [Fintype E] [DecidableEq E] {t r : ℕ}
    (hr : Even (r + 1)) (c : Fin (r + 1) → Fin (t + 1) → E)
    (hc0 : ∀ l, c 0 l = if l = 0 then 1 else 0) :
    ∑ x : Fin (t + 1) → E, ((quadraticChar E (∏ i, ∑ l, c i l * x l) : ℤ) : ℂ) =
      ((Fintype.card E : ℂ) - 1) * ∑ y : Fin t → E,
        ((quadraticChar E (∏ i : Fin r, (c i.succ 0 + ∑ l : Fin t, c i.succ l.succ * y l)) : ℤ) : ℂ) := by
  classical
  rw [← (Fin.consEquiv (fun _ => E)).sum_comp, Fintype.sum_prod_type]
  have key : ∀ a : E, ∑ y : Fin t → E,
      ((quadraticChar E (∏ i, ∑ l, c i l * (Fin.consEquiv (fun _ => E) (a, y)) l) : ℤ) : ℂ) =
      if a = 0 then 0 else ∑ y : Fin t → E,
        ((quadraticChar E (∏ i : Fin r, (c i.succ 0 + ∑ l : Fin t, c i.succ l.succ * y l)) : ℤ) : ℂ) := by
    intro a
    have hcons : ∀ y : Fin t → E, (Fin.consEquiv (fun _ => E) (a, y)) = Fin.cons a y := fun y => rfl
    have hprod : ∀ y : Fin t → E, ∏ i, ∑ l, c i l * (Fin.consEquiv (fun _ => E) (a, y)) l =
        a * ∏ i : Fin r, (c i.succ 0 * a + ∑ l : Fin t, c i.succ l.succ * y l) := by
      intro y
      rw [Fin.prod_univ_succ]
      congr 1
      · rw [Fin.sum_univ_succ]; simp [hcons, hc0]
      · refine Finset.prod_congr rfl fun i _ => ?_
        rw [Fin.sum_univ_succ]; simp [hcons, mul_comm]
    simp_rw [hprod]
    by_cases ha : a = 0
    · simp [ha]
    · rw [if_neg ha]
      rw [← (Equiv.piCongrRight (fun _ : Fin t => Equiv.mulLeft₀ a ha)).sum_comp]
      refine Finset.sum_congr rfl fun z _ => ?_
      have : (a * ∏ i : Fin r, (c i.succ 0 * a + ∑ l : Fin t, c i.succ l.succ *
          ((Equiv.piCongrRight (fun _ : Fin t => Equiv.mulLeft₀ a ha)) z) l)) =
          a ^ (r + 1) * ∏ i : Fin r, (c i.succ 0 + ∑ l : Fin t, c i.succ l.succ * z l) := by
        have h1 : ∀ i : Fin r, (c i.succ 0 * a + ∑ l : Fin t, c i.succ l.succ *
            ((Equiv.piCongrRight (fun _ : Fin t => Equiv.mulLeft₀ a ha)) z) l) =
            a * (c i.succ 0 + ∑ l : Fin t, c i.succ l.succ * z l) := by
          intro i
          simp only [Equiv.piCongrRight_apply, Equiv.mulLeft₀_apply, Pi.map_apply]
          rw [mul_add, Finset.mul_sum, mul_comm (c i.succ 0) a]
          congr 1
          refine Finset.sum_congr rfl fun l _ => ?_
          ring
        simp_rw [h1]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ]
        ring
      rw [this, map_mul]
      obtain ⟨m, hm⟩ := hr
      have h2 : quadraticChar E (a ^ (r + 1)) = 1 := by
        rw [hm, ← two_mul, pow_mul']
        exact quadraticChar_sq_one' (pow_ne_zero _ ha)
      rw [h2, one_mul]
  simp_rw [key]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have : (Finset.univ.filter fun a : E => ¬a = 0).card = Fintype.card E - 1 := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [Finset.filter_eq' ]
  rw [this, Nat.cast_sub Fintype.card_pos]
  simp

variable {Fq : Type*} [Field Fq] {t r : ℕ}

/-- The affine polynomial `∏_{i ≥ 1} ℓ_i(M (1, y))` of the chart `ℓ_0 ∘ M = x_0`. -/
noncomputable def chartPoly (f : Fin (r + 1) → Fin (t + 1) → Fq)
    (M : Matrix (Fin (t + 1)) (Fin (t + 1)) Fq) : MvPolynomial (Fin t) Fq :=
  ∏ i : Fin r, (C (∑ j, f i.succ j * M j 0) +
    ∑ l : Fin t, C (∑ j, f i.succ j * M j l.succ) * X l)

/-- A nonzero linear form is the first coordinate in a suitable `𝔽_q`-rational basis. -/
theorem exists_chartMatrix (v : Fin (t + 1) → Fq) (hv : v ≠ 0) :
    ∃ M : Matrix (Fin (t + 1)) (Fin (t + 1)) Fq, IsUnit M.det ∧
      ∀ l, ∑ j, v j * M j l = if l = 0 then 1 else 0 := by
  classical
  have hli : LinearIndependent Fq (fun _ : Fin 1 => v) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have : g 0 • v = 0 := by simpa using hg
    rcases smul_eq_zero.1 this with h | h
    · simpa [Subsingleton.elim i 0] using h
    · exact absurd h hv
  obtain ⟨b, hb⟩ := ChowlaDraft.ChartIso.exists_basis_extending (m := 0) (Nat.zero_le t)
    (fun _ : Fin 1 => v) hli
  let Q : Matrix (Fin (t + 1)) (Fin (t + 1)) Fq := (Pi.basisFun Fq (Fin (t + 1))).toMatrix b
  have hQ : IsUnit Q.det := by
    have := (Pi.basisFun Fq (Fin (t + 1))).invertibleToMatrix b
    exact (Matrix.isUnit_det_of_invertible Q)
  refine ⟨(Qᵀ)⁻¹, by simpa [Matrix.det_nonsing_inv, Matrix.det_transpose] using hQ, fun l => ?_⟩
  have hP : Qᵀ * (Qᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (by simpa [Matrix.det_transpose] using hQ)
  have h0 : ∀ j, v j = Qᵀ 0 j := by
    intro j
    have := hb 0
    simp only [Fin.castLE_zero] at this
    simp [Q, Matrix.transpose_apply, Module.Basis.toMatrix_apply, this]
  have := congrFun (congrFun hP 0) l
  simp only [Matrix.mul_apply, Matrix.one_apply] at this
  simp_rw [h0]
  rw [this]
  simp [eq_comm]

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra Fq E]

/-- **Point count in the chart.** -/
theorem sum_chi_chartPoly (hr : Even (r + 1)) (f : Fin (r + 1) → Fin (t + 1) → Fq)
    (M : Matrix (Fin (t + 1)) (Fin (t + 1)) Fq) (hM : IsUnit M.det)
    (hM0 : ∀ l, ∑ j, f 0 j * M j l = if l = 0 then 1 else 0) :
    ∑ x : Fin (t + 1) → E, ((quadraticChar E (∏ i, ∑ j, algebraMap Fq E (f i j) * x j) : ℤ) : ℂ) =
      ((Fintype.card E : ℂ) - 1) * ∑ y : Fin t → E,
        ((quadraticChar E (MvPolynomial.eval y (MvPolynomial.map (algebraMap Fq E)
          (chartPoly f M))) : ℤ) : ℂ) := by
  classical
  set N : Matrix (Fin (t + 1)) (Fin (t + 1)) E := M.map (algebraMap Fq E) with hN
  have hNdet : IsUnit N.det := by
    rw [hN, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hM.map _
  letI := Matrix.invertibleOfIsUnitDet N hNdet
  rw [← (Matrix.toLinearEquiv' N inferInstance).toEquiv.sum_comp]
  set c : Fin (r + 1) → Fin (t + 1) → E := fun i l => algebraMap Fq E (∑ j, f i j * M j l) with hc
  have h1 : ∀ (x' : Fin (t + 1) → E) (i : Fin (r + 1)),
      ∑ j, algebraMap Fq E (f i j) * ((Matrix.toLinearEquiv' N inferInstance).toEquiv x') j =
        ∑ l, c i l * x' l := by
    intro x' i
    have hx : (Matrix.toLinearEquiv' N inferInstance).toEquiv x' = N *ᵥ x' := rfl
    rw [hx]
    simp only [hc, Matrix.mulVec, dotProduct, hN, Matrix.map_apply, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h1]
  rw [sum_chi_chart hr c]
  · congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 3
    simp [chartPoly, hc, MvPolynomial.eval_map, map_prod, map_sum, map_mul, MvPolynomial.eval₂_prod]
  · intro l
    simp only [hc, hM0]
    split_ifs <;> simp

end LocalModel
end ChowlaDraft
