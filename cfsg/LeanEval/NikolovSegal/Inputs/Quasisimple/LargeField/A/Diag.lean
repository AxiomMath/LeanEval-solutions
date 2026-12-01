module

public import Mathlib
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.A.Weyl

/-!
# Diagonal elements of `SL_n` and the torus as a product of two Weyl-pair layers
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.A

open Matrix CFSG.ComponentClassification

variable {n : ℕ} {K : Type} [Field K]

/-- A diagonal element of `SL_n`. -/
@[expose] def dsl (a : Fin n → Kˣ) (h : ∏ i, (a i : K) = 1) : SL n K :=
  ⟨Matrix.diagonal fun i => (a i : K), by rw [Matrix.det_diagonal]; exact h⟩

theorem dsl_val (a : Fin n → Kˣ) (h : ∏ i, (a i : K) = 1) :
    ((dsl a h : SL n K) : Matrix (Fin n) (Fin n) K) = Matrix.diagonal fun i => (a i : K) := rfl

theorem dsl_inv_val (a : Fin n → Kˣ) (h : ∏ i, (a i : K) = 1) :
    (((dsl a h)⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K) =
      Matrix.diagonal fun i => (((a i)⁻¹ : Kˣ) : K) := by
  have h1 : (((dsl a h)⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K) *
      Matrix.diagonal (fun i => (a i : K)) = 1 :=
    congrArg Subtype.val (inv_mul_cancel (dsl a h))
  have h2 : Matrix.diagonal (fun i => (a i : K)) * Matrix.diagonal (fun i => (((a i)⁻¹ : Kˣ) : K)) =
      1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; simp
  calc (((dsl a h)⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K)
      = (((dsl a h)⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K) *
          (Matrix.diagonal (fun i => (a i : K)) *
        Matrix.diagonal (fun i => (((a i)⁻¹ : Kˣ) : K))) := by rw [h2, mul_one]
    _ = _ := by rw [← mul_assoc, h1, one_mul]

theorem dsl_conj (a : Fin n → Kˣ) (h : ∏ i, (a i : K) = 1) :
    (MulAut.conj (dsl a h) : MulAut (SL n K)) = slConjD a := by
  ext g : 1
  apply Subtype.ext
  rw [slConjD, CatalogueBHigherLinearAction.slConjugation_matrix, MulAut.conj_apply,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, dsl_inv_val]
  rfl

theorem dsl_conj_mem_Uplus (a : Fin n → Kˣ) (h : ∏ i, (a i : K) = 1) :
    ∀ u ∈ Uplus n K, dsl a h * u * (dsl a h)⁻¹ ∈ Uplus n K := by
  intro u hu
  have := slConjD_mem_Ulay a 1 u hu
  rw [← dsl_conj a h] at this
  simpa [MulAut.conj_apply] using this

theorem dsl_mul (a b : Fin n → Kˣ) (ha : ∏ i, (a i : K) = 1) (hb : ∏ i, (b i : K) = 1)
    (hab : ∏ i, ((a i * b i : Kˣ) : K) = 1) : dsl a ha * dsl b hb = dsl (fun i => a i * b i) hab :=
        by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  simp only [dsl_val, Matrix.diagonal_mul_diagonal, Units.val_mul]

/-- Diagonal entries of the pair-torus layer of an involution. -/
@[expose] def tauD (σ : Equiv.Perm (Fin n)) (c : Fin n → K) : Fin n → K := fun b =>
  if σ b = b then 1 else if b < σ b then c b else (c (σ b))⁻¹

theorem torus_layer {σ : Equiv.Perm (Fin n)} (hσ : ∀ a, σ (σ a) = a) (c : Fin n → K)
    (hc : ∀ a, c a ≠ 0) :
    ((Wsl σ (fun a => -c a) * Wsl σ 1 : SL n K) : Matrix (Fin n) (Fin n) K) =
      Matrix.diagonal (tauD σ c) := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Wsl_val hσ _ (fun a => neg_ne_zero.mpr (hc a)),
    Wsl_val hσ (1 : Fin n → K) (fun a => one_ne_zero), monM_mul]
  ext a b
  have hσσ : (σ * σ) b = b := hσ b
  simp only [monM, Matrix.of_apply, hσσ, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab
    simp only [if_true]
    unfold Wf tauD
    rcases lt_trichotomy a (σ a) with hlt | heq | hgt
    · have h1 : σ a ≠ a := ne_of_gt hlt
      have h2 : ¬ (σ a < σ (σ a)) := by rw [hσ]; exact not_lt.mpr hlt.le
      have h3 : σ (σ a) ≠ σ a := by rw [hσ]; exact ne_of_lt hlt
      simp [h1, h1.symm, h2, h3, hlt, hσ, not_lt.mpr hlt.le]
    · have heq' : σ a = a := heq.symm
      simp [heq']
    · have h1 : σ a ≠ a := ne_of_lt hgt
      have h2 : ¬ (a < σ a) := not_lt.mpr hgt.le
      have h3 : σ (σ a) ≠ σ a := by rw [hσ]; exact ne_of_gt hgt
      have h4 : σ a < σ (σ a) := by rw [hσ]; exact hgt
      have := hc (σ a)
      simp [h1, h1.symm, h2, h3, h4, hσ, this, hgt]
  · simp [hab]

/-- `0↔1, 2↔3, …` -/
@[expose] def parA (n : ℕ) (a : Fin n) : Fin n :=
  if a.val % 2 = 0 then (if h : a.val + 1 < n then ⟨a.val + 1, h⟩ else a)
  else ⟨a.val - 1, by omega⟩

/-- `1↔2, 3↔4, …` (and `0` fixed). -/
@[expose] def parB (n : ℕ) (a : Fin n) : Fin n :=
  if a.val = 0 then a else if a.val % 2 = 1 then (if h : a.val + 1 < n then ⟨a.val + 1, h⟩ else a)
  else ⟨a.val - 1, by omega⟩

theorem parA_invol (a : Fin n) : parA n (parA n a) = a := by
  unfold parA
  by_cases h1 : a.val % 2 = 0
  · by_cases h2 : a.val + 1 < n
    · simp only [h1, h2, if_true, dif_pos]
      apply Fin.ext
      split_ifs <;> simp_all <;> omega
    · simp [h1, h2]
  · simp only [h1, if_false]
    apply Fin.ext
    split_ifs <;> simp_all <;> omega

theorem parB_invol (a : Fin n) : parB n (parB n a) = a := by
  unfold parB
  by_cases h0 : a.val = 0
  · simp [h0]
  · by_cases h1 : a.val % 2 = 1
    · by_cases h2 : a.val + 1 < n
      · simp only [h0, h1, h2, if_true, if_false, dif_pos]
        apply Fin.ext
        split_ifs <;> simp_all <;> omega
      · simp [h0, h1, h2]
    · simp only [h0, h1, if_false]
      apply Fin.ext
      split_ifs <;> simp_all <;> omega

/-- The involution `parA` as a permutation. -/
@[expose] def sigA (n : ℕ) : Equiv.Perm (Fin n) := Function.Involutive.toPerm (parA n) parA_invol

/-- The involution `parB` as a permutation. -/
@[expose] def sigB (n : ℕ) : Equiv.Perm (Fin n) := Function.Involutive.toPerm (parB n) parB_invol

theorem sigA_apply (a : Fin n) : sigA n a = parA n a := rfl
theorem sigB_apply (a : Fin n) : sigB n a = parB n a := rfl

theorem torus_decomp (a : Fin n → Kˣ) (h : ∏ i, (a i : K) = 1) :
    ∃ c : Fin n → K, (∀ i, c i ≠ 0) ∧ ∀ b, (a b : K) = tauD (sigA n) c b * tauD (sigB n) c b := by
  let a' : ℕ → K := fun i => if hi : i < n then (a ⟨i, hi⟩ : K) else 1
  have ha' : ∀ i, a' i ≠ 0 := by
    intro i; simp only [a']; split_ifs
    · exact Units.ne_zero _
    · exact one_ne_zero
  let P : ℕ → K := fun k => ∏ i ∈ Finset.range (k + 1), a' i
  have hP0 : ∀ k, P k ≠ 0 := fun k => Finset.prod_ne_zero_iff.mpr (fun i _ => ha' i)
  have hPs : ∀ k, P (k + 1) = P k * a' (k + 1) := fun k => Finset.prod_range_succ _ _
  have hPn : ∀ m, m + 1 = n → P m = 1 := by
    intro m hm
    show ∏ i ∈ Finset.range (m + 1), a' i = 1
    rw [hm, ← h, ← Fin.prod_univ_eq_prod_range]
    apply Finset.prod_congr rfl
    intro i _
    simp [a', i.isLt]
  refine ⟨fun b => P b.val, fun b => hP0 _, fun b => ?_⟩
  obtain ⟨m, hmn⟩ := b
  have hab : (a ⟨m, hmn⟩ : K) = a' m := by simp [a', hmn]
  rw [hab]
  have hrec : 0 < m → P m = P (m - 1) * a' m := by
    intro hm
    have := hPs (m - 1)
    rwa [show m - 1 + 1 = m by omega] at this
  have hP0' : P 0 = a' 0 := by simp [P]
  have hPm0 := hP0 (m - 1)
  have ham := ha' m
  simp only [tauD, sigA_apply, sigB_apply, parA, parB, Fin.ext_iff, Fin.lt_def]
  by_cases hm0 : m = 0
  · subst hm0
    by_cases hn : 0 + 1 < n
    · simp [hn, hP0']
    · have h1 := hPn 0 (by omega)
      simp [hn]
      rw [← hP0', h1]
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
    by_cases hmod : m % 2 = 0
    · have hmod1 : ¬ (m % 2 = 1) := by omega
      by_cases hn : m + 1 < n
      · simp [hm0, hmod, hmod1, hn]
        have h1' : m - 1 ≠ m := by omega
        have h2' : ¬ m < m - 1 := by omega
        simp only [h1', h2', if_false]
        rw [hrec hmpos]; field_simp
      · have h1 := hPn m (by omega)
        simp [hm0, hmod, hmod1, hn]
        have h1' : m - 1 ≠ m := by omega
        have h2' : ¬ m < m - 1 := by omega
        simp only [h1', h2', if_false]
        have h3 := hrec hmpos; rw [h1] at h3
        field_simp
        linear_combination (-1 : K) * h3
    · have hmod1 : m % 2 = 1 := by omega
      by_cases hn : m + 1 < n
      · simp [hm0, hmod, hmod1, hn]
        have h1' : m - 1 ≠ m := by omega
        have h2' : ¬ m < m - 1 := by omega
        simp only [h1', h2', if_false]
        rw [hrec hmpos]; field_simp
      · have h1 := hPn m (by omega)
        simp [hm0, hmod, hmod1, hn]
        have h1' : m - 1 ≠ m := by omega
        have h2' : ¬ m < m - 1 := by omega
        simp only [h1', h2', if_false]
        have h3 := hrec hmpos; rw [h1] at h3
        field_simp
        linear_combination (-1 : K) * h3

end NikolovSegal.Quasisimple.LargeField.A
