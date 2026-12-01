module

public import LeanEval.Ore.Lie.F4.GaussH2Defs
public import CFSG.Adapters.TauCetiExceptional.MinusculeAdjointY

/-!
# H2′ W4 helpers: coefficients of the universal `y_k(X)` matrix.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.TauCetiBridge.BigCell
  CFSG.TauCetiBridge.Minuscule Polynomial

variable {τ : Tag}

theorem Ay_posEquiv (k : Fin τ.rank) (a l : Label τ) :
    Ay τ k (posEquiv τ a) (posEquiv τ l) = yOp τ ℤ[X] k X (Finsupp.single l 1) a := by
  change natMat τ ℤ[X] (yOp τ ℤ[X] k X) _ _ = _
  rw [natMat_apply_posEquiv]

theorem Fmat_posEquiv {K : Type} [Field K] (k : Fin τ.rank) (a l : Label τ) :
    Fmat τ K k (posEquiv τ a) (posEquiv τ l) =
      (((yOp τ ℤ[X] k X (Finsupp.single l 1) a).coeff 1 : ℤ) : K) := by
  change (((Ay τ k _ _).coeff 1 : ℤ) : K) = _
  rw [Ay_posEquiv]

theorem rootVec_inl {R : Type*} [CommRing R] (β : Fin τ.rank → ℤ) (j : Fin τ.rank) :
    rootVec τ R β (Sum.inl j) = 0 := by
  unfold rootVec; split_ifs <;> simp

open Classical in
theorem rootVec_apply {R : Type*} [CommRing R] (β : Fin τ.rank → ℤ) (a : Label τ) :
    rootVec τ R β a = if ∃ h : IsRoot τ β, a = Sum.inr ⟨β, h⟩ then 1 else 0 := by
  unfold rootVec
  by_cases h : IsRoot τ β
  · rw [dif_pos h, Finsupp.single_apply]
    by_cases ha : a = Sum.inr ⟨β, h⟩
    · simp [ha, h]
    · rw [if_neg (Ne.symm ha), if_neg]; rintro ⟨h', e⟩; exact ha e
  · rw [dif_neg h, if_neg]; · simp
    rintro ⟨h', _⟩; exact h h'

theorem coeff_one_term (c : ℕ) (m : ℕ) (P : Prop) [Decidable P] :
    ((((c : ℤ[X]) * X ^ m) * (if P then 1 else 0) : ℤ[X])).coeff 1 =
      if m = 1 ∧ P then (c : ℤ) else 0 := by
  have e : ((c : ℤ[X]) * X ^ m) = C (c : ℤ) * X ^ m := by simp
  rw [e]
  by_cases hP : P <;> by_cases hm : m = 1 <;> simp [hP, hm, coeff_C_mul_X_pow, eq_comm]

open Classical in
theorem coeff1_yOp_rootVec (k : Fin τ.rank) {β : Fin τ.rank → ℤ} (hβ : IsRoot τ β)
    (h1 : β ≠ Pi.single k 1) (h2 : β ≠ -Pi.single k 1) (a : Label τ) :
    ((yOp τ ℤ[X] k X (rootVec τ ℤ[X] β)) a).coeff 1 =
      if 1 ≤ stringDown τ k β ∧ ∃ h : IsRoot τ (β - Pi.single k 1),
          a = Sum.inr ⟨β - Pi.single k 1, h⟩ then ((stringUp τ k β + 1 : ℕ) : ℤ) else 0 := by
  classical
  rw [yOp_rootVec_of_ne' _ k X hβ h1 h2, Finsupp.finset_sum_apply, finset_sum_coeff]
  simp only [Finsupp.smul_apply, smul_eq_mul, rootVec_apply, coeff_one_term]
  by_cases hd : 1 ≤ stringDown τ k β
  · rw [Finset.sum_eq_single 1]
    · simp [hd, Nat.add_comm]
    · intro m _ hm; simp [hm]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · rw [Finset.sum_eq_zero]
    · simp [hd]
    · intro m hm
      have : m = 0 := by have := Finset.mem_range.1 hm; omega
      simp [this]

end CFSG.LeanEval.Ore.Chev
