module

public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.Defs
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.BaseAux

public section

namespace CFSG.LeanEval.Ore

open Matrix Polynomial

theorem base_ge4_main (K : Type) [Field K] [Finite K] (h4 : 4 ≤ Nat.card K)
    (A : Matrix (Fin 2) (Fin 2) K) (hA : GoodMat A) (hdet : A.det = 1)
    (ρ κ : Fin 2 → K) (hρ : ρ ≠ 0) (hκ : κ ≠ 0) :
    ∃ (P : (Matrix (Fin 2) (Fin 2) K)ˣ) (l u : K), l ≠ 0 ∧ u ≠ 0 ∧
      A = (P : Matrix (Fin 2) (Fin 2) K) * (!![1, 0; l, 1] * !![1, u; 0, 1]) *
        (↑P⁻¹ : Matrix (Fin 2) (Fin 2) K) ∧
      (ρ ᵥ* (P : Matrix (Fin 2) (Fin 2) K)) 0 ≠ 0 ∧ ((↑P⁻¹ : Matrix (Fin 2) (Fin 2) K) *ᵥ κ) 0 ≠ 0 := by
  classical
  haveI := Fintype.ofFinite K
  have hq : 4 ≤ Fintype.card K := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨hns, hrk⟩ := hA
  have hD1 := det_sub_one_ne_of_rank A hrk
  have hdet' : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact hdet
  have hD1' : (A 0 0 - 1) * (A 1 1 - 1) - A 0 1 * A 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using hD1
  have hu : A 0 0 + A 1 1 - 2 ≠ 0 := by
    intro h; apply hD1'; linear_combination hdet' - h
  -- third bad functional
  set r3 : Fin 2 → K := fun j => -κ 1 * (A - 1) 0 j + κ 0 * (A - 1) 1 j with hr3def
  have hr3 : r3 ≠ 0 := by
    intro h
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    simp [r3, Matrix.one_apply] at e0 e1
    have k0 : κ 0 * ((A 0 0 - 1) * (A 1 1 - 1) - A 0 1 * A 1 0) = 0 := by
      linear_combination (A 0 0 - 1) * e1 - A 0 1 * e0
    have k1 : κ 1 * ((A 0 0 - 1) * (A 1 1 - 1) - A 0 1 * A 1 0) = 0 := by
      linear_combination (-(A 1 1 - 1)) * e0 + A 1 0 * e1
    apply hκ
    ext i; fin_cases i
    · exact (mul_eq_zero.mp k0).resolve_right hD1'
    · exact (mul_eq_zero.mp k1).resolve_right hD1'
  -- eigenvalue bad functionals
  set p : K[X] := X ^ 2 - C (A 0 0 + A 1 1) * X + 1 with hpdef
  have hp0 : p ≠ 0 := by
    intro h
    have := congrArg (fun q => q.coeff 2) h
    simp [p, coeff_X, coeff_one, coeff_C_mul] at this
  have hpdeg : p.natDegree ≤ 2 := by
    rw [hpdef]; compute_degree
  set S : Finset K := p.roots.toFinset with hSdef
  have hS : S.card ≤ 2 :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans hpdeg)
  choose rowf hrowf0 hrowf using exists_eig_row A hns
  let R : Finset (Fin 2 → K) := {ρ, r3} ∪ S.image rowf
  have hR0 : ∀ r ∈ R, r ≠ 0 := by
    intro r hr
    simp only [R, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at hr
    rcases hr with (rfl | rfl) | ⟨l, -, rfl⟩
    · exact hρ
    · exact hr3
    · exact hrowf0 l
  have hRc : R.card ≤ 4 := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : ({ρ, r3} : Finset (Fin 2 → K)).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    have h2 := Finset.card_image_le (s := S) (f := rowf)
    omega
  obtain ⟨y, hy0, hyR⟩ := exists_good_vec hq R hR0 hRc
  have hyρ : ρ ⬝ᵥ y ≠ 0 := hyR ρ (by simp [R])
  have hyr3 : r3 ⬝ᵥ y ≠ 0 := hyR r3 (by simp [R])
  have hy' : y 0 ≠ 0 ∨ y 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hy0; ext i; fin_cases i <;> simp [h.1, h.2]
  have hD : y 0 * (A 1 0 * y 0 + A 1 1 * y 1) - y 1 * (A 0 0 * y 0 + A 0 1 * y 1) ≠ 0 := by
    intro hD
    obtain ⟨l, e0, e1, hl⟩ := eig_of_dep _ _ _ _ _ _ hdet' hy' hD
    have hlS : l ∈ S := by
      rw [hSdef, Multiset.mem_toFinset, mem_roots hp0]
      simp [p, IsRoot.def]
      linear_combination hl
    have hAy : A *ᵥ y = l • y := by
      ext i; fin_cases i
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using e0
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using e1
    exact hyR (rowf l) (by simp only [R]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hlS))
      (hrowf l y hAy)
  set z0 : K := A 0 0 * y 0 + A 0 1 * y 1 - y 0 with hz0
  set z1 : K := A 1 0 * y 0 + A 1 1 * y 1 - y 1 with hz1
  set P : Matrix (Fin 2) (Fin 2) K := !![y 0, z0; y 1, z1] with hP
  have hPdet : P.det ≠ 0 := by
    rw [hP, Matrix.det_fin_two_of]
    intro h; apply hD; linear_combination h
  have hPu : IsUnit P.det := isUnit_iff_ne_zero.mpr hPdet
  have key : A * P = P * (!![1, 0; 1, 1] * !![1, A 0 0 + A 1 1 - 2; 0, 1]) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, z0, z1, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first
        | ring1
        | linear_combination (y 0) * hdet'
        | linear_combination (-(y 0)) * hdet'
        | linear_combination (y 1) * hdet'
        | linear_combination (-(y 1)) * hdet'
  let Pu : (Matrix (Fin 2) (Fin 2) K)ˣ := Matrix.nonsingInvUnit P hPu
  have hPu1 : (↑Pu : Matrix (Fin 2) (Fin 2) K) = P := rfl
  have hPu2 : (↑Pu⁻¹ : Matrix (Fin 2) (Fin 2) K) = P⁻¹ := rfl
  refine ⟨Pu, 1, A 0 0 + A 1 1 - 2, one_ne_zero, hu, ?_, ?_, ?_⟩
  · rw [hPu1, hPu2, ← key, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPu, Matrix.mul_one]
  · rw [hPu1]
    simpa [P, Matrix.vecMul, dotProduct, Fin.sum_univ_two, mul_comm] using hyρ
  · rw [hPu2, Matrix.inv_def, Matrix.adjugate_fin_two]
    have : r3 ⬝ᵥ y = z1 * κ 0 - z0 * κ 1 := by
      simp [r3, dotProduct, Fin.sum_univ_two, Matrix.one_apply, z0, z1]; ring
    rw [this] at hyr3
    simp only [P, Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp [Ring.inverse_eq_inv', Matrix.det_fin_two_of]
    intro h
    have h2 : (y 0 * z1 - z0 * y 1)⁻¹ * (z1 * κ 0 - z0 * κ 1) = 0 := by linear_combination h
    have hne : (y 0 * z1 - z0 * y 1) ≠ 0 := by
      have := hPdet; rwa [hP, Matrix.det_fin_two_of] at this
    exact hyr3 ((mul_eq_zero.mp h2).resolve_left (inv_ne_zero hne))

end CFSG.LeanEval.Ore
