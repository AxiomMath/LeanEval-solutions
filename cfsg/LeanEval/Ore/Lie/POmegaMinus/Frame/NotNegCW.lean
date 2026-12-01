module

public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.PivotInputs
public import Mathlib.FieldTheory.ChevalleyWarning

/-!
# Existence of a nonzero singular vector of `W` orthogonal to a given vector (Chevalley–Warning)
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix MvPolynomial

variable {m : ℕ} {K : Type} [Field K]

/-- The quadratic form as a polynomial. -/
@[expose] noncomputable def Qpoly (m : ℕ) (b c : K) : MvPolynomial (Idx (m + 1)) K :=
  ∑ i : Fin (m + 1), X (.inl i) * X (.inr (.inl i)) + X (.inr (.inr 0)) ^ 2 +
    C b * X (.inr (.inr 0)) * X (.inr (.inr 1)) + C c * X (.inr (.inr 1)) ^ 2

theorem eval_Qpoly (b c : K) (x : Idx (m + 1) → K) :
    eval x (Qpoly m b c) = Q (m + 1) K b c x := by
  simp [Qpoly, Q, CFSG.MatrixModel.minusQuadCore]

theorem td_X_mul_X (i j : Idx (m + 1)) : (X i * X j : MvPolynomial (Idx (m + 1)) K).totalDegree ≤ 2 := by
  refine (totalDegree_mul _ _).trans ?_
  simp [totalDegree_X]

theorem td_C_mul_X (a : K) (i : Idx (m + 1)) :
    (C a * X i : MvPolynomial (Idx (m + 1)) K).totalDegree ≤ 1 := by
  refine (totalDegree_mul _ _).trans ?_
  simp [totalDegree_X]

theorem td_C_mul_X_mul_X (a : K) (i j : Idx (m + 1)) :
    (C a * X i * X j : MvPolynomial (Idx (m + 1)) K).totalDegree ≤ 2 := by
  have h1 := td_C_mul_X (m := m) a i
  have h2 := totalDegree_mul (C a * X i : MvPolynomial (Idx (m + 1)) K) (X j)
  rw [totalDegree_X] at h2
  omega

theorem totalDegree_Qpoly (b c : K) : (Qpoly m b c).totalDegree ≤ 2 := by
  unfold Qpoly
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun i _ => td_X_mul_X _ _)
      · refine (totalDegree_pow _ _).trans ?_
        simp [totalDegree_X]
    · exact td_C_mul_X_mul_X b _ _
  · have h1 := totalDegree_mul (C c : MvPolynomial (Idx (m + 1)) K) (X (.inr (.inr 1)) ^ 2)
    have h2 := totalDegree_pow (X (.inr (.inr 1)) : MvPolynomial (Idx (m + 1)) K) 2
    rw [totalDegree_X] at h2
    rw [totalDegree_C] at h1
    omega

/-- The linear form `x ↦ B(v, x)` as a polynomial. -/
@[expose] noncomputable def Lpoly (b c : K) (v : Idx (m + 1) → K) : MvPolynomial (Idx (m + 1)) K :=
  ∑ i : Fin (m + 1), (C (v (.inl i)) * X (.inr (.inl i)) + C (v (.inr (.inl i))) * X (.inl i)) +
    C (2 * v (.inr (.inr 0)) + b * v (.inr (.inr 1))) * X (.inr (.inr 0)) +
    C (b * v (.inr (.inr 0)) + 2 * c * v (.inr (.inr 1))) * X (.inr (.inr 1))

theorem eval_Lpoly (b c : K) (v x : Idx (m + 1) → K) :
    eval x (Lpoly b c v) = Bf b c v x := by
  simp only [Lpoly, Bf, map_add, map_sum, map_mul, eval_C, eval_X]
  ring

theorem totalDegree_Lpoly (b c : K) (v : Idx (m + 1) → K) : (Lpoly b c v).totalDegree ≤ 1 := by
  unfold Lpoly
  refine (totalDegree_add _ _).trans (max_le ?_ (td_C_mul_X _ _))
  refine (totalDegree_add _ _).trans (max_le ?_ (td_C_mul_X _ _))
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun i _ => ?_)
  exact (totalDegree_add _ _).trans (max_le (td_C_mul_X _ _) (td_C_mul_X _ _))


theorem exists_sing_perp [Finite K] (b c : K) (hm : 1 ≤ m) (v : Idx (m + 1) → K) :
    ∃ w : Idx (m + 1) → K, IsW w ∧ w ≠ 0 ∧ Q (m + 1) K b c w = 0 ∧ Bf b c v w = 0 := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  set p := ringChar K with hp
  haveI : CharP K p := ringChar.charP K
  let f : Fin 4 → MvPolynomial (Idx (m + 1)) K :=
    ![X (.inl 0), X (.inr (.inl 0)), Lpoly b c v, Qpoly m b c]
  have hdeg : ∑ i ∈ Finset.univ, (f i).totalDegree < Fintype.card (Idx (m + 1)) := by
    have h1 := totalDegree_Lpoly b c v
    have h2 := totalDegree_Qpoly (m := m) b c
    simp only [Fin.sum_univ_four, f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      totalDegree_X]
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hdiv := char_dvd_card_solutions_of_sum_lt p hdeg
  have hp0 : p ≠ 0 := by
    rw [hp]; exact CharP.char_ne_zero_of_finite K _
  have hp1 : p ≠ 1 := CharP.char_ne_one K p
  set S := {x : Idx (m + 1) → K // ∀ i ∈ (Finset.univ : Finset (Fin 4)), eval x (f i) = 0} with hS
  have h0 : (0 : Idx (m + 1) → K) ∈ {x : Idx (m + 1) → K | ∀ i ∈ (Finset.univ : Finset (Fin 4)), eval x (f i) = 0} := by
    intro i _
    fin_cases i
    · simp [f]
    · simp [f]
    · show eval 0 (Lpoly b c v) = 0
      rw [eval_Lpoly]; simp [Bf]
    · show eval 0 (Qpoly m b c) = 0
      rw [eval_Qpoly]; simp [Q, CFSG.MatrixModel.minusQuadCore]
  have hdiv' : p ∣ Nat.card S := by
    rw [Nat.card_eq_fintype_card]; convert hdiv
  haveI : Nonempty S := ⟨⟨0, h0⟩⟩
  haveI : Finite S := inferInstance
  have hpos : 0 < Nat.card S := Nat.card_pos
  have hge : p ≤ Nat.card S := Nat.le_of_dvd hpos hdiv'
  have hnt : ∃ x : S, x.1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    haveI : Subsingleton S := ⟨fun x y => Subtype.ext (by rw [hcon x, hcon y])⟩
    have : Nat.card S ≤ 1 := by
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_one_iff_subsingleton.2 inferInstance
    omega
  obtain ⟨⟨x, hx⟩, hx0⟩ := hnt
  refine ⟨x, ⟨?_, ?_⟩, hx0, ?_, ?_⟩
  · simpa [f] using hx 0 (Finset.mem_univ _)
  · simpa [f] using hx 1 (Finset.mem_univ _)
  · simpa [f, eval_Qpoly] using hx 3 (Finset.mem_univ _)
  · simpa [f, eval_Lpoly] using hx 2 (Finset.mem_univ _)

end CFSG.LeanEval.Ore.OmegaMinus
