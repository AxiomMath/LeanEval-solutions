module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.Basic

set_option maxSynthPendingDepth 3

/-!
# Class decomposition: `PMConj` is an equivalence relation, and sums over finite sets with
Popa–Zagier class weights reduce to sums over representatives.
-/

@[expose] public section

namespace RamanujanPetersson

open Finset

section equiv

variable {γ δ : Matrix.SpecialLinearGroup (Fin 2) ℤ}

lemma sl_mul_inv (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    γ.1 * (γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]

lemma sl_inv_mul (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * γ.1 = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]

lemma PMConj.refl (M : Mat2) : PMConj M M := ⟨1, Or.inl (by simp)⟩

lemma sl_conj_inv (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (M : Mat2) :
    γ.1 * ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * M * γ.1) *
      (γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 = M := by
  calc _ = (γ.1 * (γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1) * M *
        (γ.1 * (γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [sl_mul_inv]; simp

lemma PMConj.symm {M N : Mat2} (h : PMConj M N) : PMConj N M := by
  obtain ⟨γ, h | h⟩ := h
  · refine ⟨γ⁻¹, Or.inl ?_⟩
    subst h
    simp only [inv_inv]
    exact (sl_conj_inv γ M).symm
  · refine ⟨γ⁻¹, Or.inr ?_⟩
    subst h
    simp only [inv_inv, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    exact (sl_conj_inv γ M).symm

lemma PMConj.trans {M N P : Mat2} (h1 : PMConj M N) (h2 : PMConj N P) : PMConj M P := by
  obtain ⟨γ, h1⟩ := h1
  obtain ⟨δ, h2⟩ := h2
  have key : ∀ X : Mat2, (δ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 *
      ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * X * γ.1) * δ.1 =
      ((γ * δ)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * X * (γ * δ).1 := by
    intro X
    simp only [mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
  refine ⟨γ * δ, ?_⟩
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> subst h2 <;> subst h1 <;>
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, key, true_or, or_true]

end equiv

open Classical in
lemma sum_zero_classes (n : ℕ) (S : Finset Mat2) (c : Mat2 → ℚ)
    (hS : ∀ M ∈ S, M.det = n)
    (hC : ∀ M₀ : Mat2, M₀.det = n → ∑ M ∈ S with PMConj M₀ M, c M = pzWeight M₀) :
    ∀ (k : ℕ) (P : Mat2 → Prop), (∀ M N, P M → PMConj M N → P N) →
      (∀ M, P M → pzWeight M = 0) → (S.filter P).card = k → ∑ M ∈ S with P M, c M = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro P hP hw hk
    by_cases he : (S.filter P) = ∅
    · rw [he]; simp
    obtain ⟨M₀, hM₀⟩ := Finset.nonempty_iff_ne_empty.2 he
    rw [Finset.mem_filter] at hM₀
    have hsplit := Finset.sum_filter_add_sum_filter_not (S.filter P) (fun M => PMConj M₀ M) c
    have h1 : (S.filter P).filter (fun M => PMConj M₀ M) = S.filter (fun M => PMConj M₀ M) := by
      ext M
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hP M₀ M hM₀.2 h.2⟩, h.2⟩⟩
    rw [h1, hC M₀ (hS M₀ hM₀.1), hw M₀ hM₀.2, zero_add] at hsplit
    rw [← hsplit, Finset.filter_filter]
    convert ih _ ?_ (fun M => P M ∧ ¬ PMConj M₀ M) ?_ ?_ rfl
    · rw [← hk]
      refine Finset.card_lt_card ⟨?_, ?_⟩
      · intro x; simp only [Finset.mem_filter]; tauto
      · intro hsub
        have := hsub (show M₀ ∈ S.filter P from Finset.mem_filter.2 hM₀)
        simp only [Finset.mem_filter] at this
        exact this.2.2 (PMConj.refl M₀)
    · intro M N ⟨hPM, hM⟩ hMN
      exact ⟨hP M N hPM hMN, fun h => hM (h.trans hMN.symm)⟩
    · intro M hM; exact hw M hM.1

open Classical in
/-- Class decomposition. -/
theorem glue_sum (n : ℕ) (S : Finset Mat2) (c : Mat2 → ℚ) (hS : ∀ M ∈ S, M.det = n)
    (hC : ∀ M₀ : Mat2, M₀.det = n → ∑ M ∈ S with PMConj M₀ M, c M = pzWeight M₀)
    (T : Mat2 → Prop) (hT : ∀ M, T M → M.det = n) (hTc : ∀ M N, T M → PMConj M N → T N)
    (R : Finset Mat2) (hR : ∀ r ∈ R, T r)
    (ha : ∀ M, T M → pzWeight M ≠ 0 → ∃ r ∈ R, PMConj r M)
    (hb : ∀ r ∈ R, ∀ r' ∈ R, PMConj r r' → r = r') :
    ∑ M ∈ S with T M, c M = ∑ r ∈ R, pzWeight r := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (S.filter T) (fun M => ∃ r ∈ R, PMConj r M) c
  rw [← hsplit]
  have hB : ∑ M ∈ (S.filter T).filter (fun M => ¬ ∃ r ∈ R, PMConj r M), c M = 0 := by
    rw [Finset.filter_filter]
    convert sum_zero_classes n S c hS hC _ (fun M => T M ∧ ¬ ∃ r ∈ R, PMConj r M) ?_ ?_ rfl
    · rintro M N ⟨hTM, hM⟩ hMN
      exact ⟨hTc M N hTM hMN, fun ⟨r, hr, hrN⟩ => hM ⟨r, hr, hrN.trans hMN.symm⟩⟩
    · rintro M ⟨hTM, hM⟩
      by_contra h
      exact hM (ha M hTM h)
  rw [hB, add_zero]
  have hA : (S.filter T).filter (fun M => ∃ r ∈ R, PMConj r M) =
      R.biUnion (fun r => S.filter (fun M => PMConj r M)) := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨hS', _⟩, r, hr, h⟩; exact ⟨r, hr, hS', h⟩
    · rintro ⟨r, hr, hS', h⟩; exact ⟨⟨hS', hTc r M (hR r hr) h⟩, r, hr, h⟩
  rw [hA, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun r hr => ?_
    exact hC r (hT r (hR r hr))
  · intro r hr r' hr' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_filter]
    intro M _ h1 h2
    exact hne (hb r hr r' hr' (h1.trans h2.symm))

lemma det_conj (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (M : Mat2) :
    ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * M * γ.1).det = M.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
    Matrix.SpecialLinearGroup.det_coe]; simp

lemma trace_conj (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (M : Mat2) :
    ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * M * γ.1).trace = M.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, sl_mul_inv, Matrix.one_mul]

lemma PMConj.det_eq {M N : Mat2} (h : PMConj M N) : N.det = M.det := by
  obtain ⟨γ, h | h⟩ := h <;> subst h
  · exact det_conj γ M
  · rw [Matrix.det_neg, det_conj]; simp

lemma PMConj.trace_natAbs_eq {M N : Mat2} (h : PMConj M N) :
    N.trace.natAbs = M.trace.natAbs := by
  obtain ⟨γ, h | h⟩ := h <;> subst h
  · rw [trace_conj]
  · rw [Matrix.trace_neg, Int.natAbs_neg, trace_conj]


end RamanujanPetersson
