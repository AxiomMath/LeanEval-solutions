module

public import Mathlib
public import CFSG.LieType.Steinberg.Classical.SpinFrame.Unipotent

/-!
# Conjugating a long-root matrix by a coordinate-diagonal matrix (node `om_lf_spinstab`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix

variable {K : Type*} [Field K] {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem mul_single_diag (L : Matrix σ σ K) (a b : σ) (la : K)
    (hc : ∀ r, L r a = if r = a then la else 0) (x : K) :
    L * Matrix.single a b x = Matrix.single a b (la * x) := by
  ext r s
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · simp only [Matrix.single_apply, hc]
    by_cases hr : a = r <;> by_cases hs : b = s <;> simp [hr, hs, eq_comm]
  · intro t _ ht; simp [Matrix.single_apply, Ne.symm ht]
  · simp

theorem single_mul_diag (L : Matrix σ σ K) (a b : σ) (lb : K)
    (hr : ∀ s, L b s = if s = b then lb else 0) (x : K) :
    Matrix.single a b x * L = Matrix.single a b (x * lb) := by
  ext r s
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · simp only [Matrix.single_apply, hr]
    by_cases h1 : a = r <;> by_cases h2 : b = s <;> simp [h1, h2, eq_comm]
  · intro t _ ht; simp [Matrix.single_apply, Ne.symm ht]
  · simp

/-- conjugating `1 + c (E_ab - E_a'b')` by a matrix diagonal on the columns `a, a'` and the rows
`b, b'` -/
theorem mul_root_eq (L : Matrix σ σ K) (a b a' b' : σ) (la la' lb lb' : K)
    (hca : ∀ r, L r a = if r = a then la else 0) (hca' : ∀ r, L r a' = if r = a' then la' else 0)
    (hrb : ∀ s, L b s = if s = b then lb else 0) (hrb' : ∀ s, L b' s = if s = b' then lb' else 0)
    (c c' : K) (h1 : c * la = c' * lb) (h2 : c * la' = c' * lb') :
    L * (1 + (Matrix.single a b c - Matrix.single a' b' c)) =
      (1 + (Matrix.single a b c' - Matrix.single a' b' c')) * L := by
  rw [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, mul_single_diag L a b la hca,
    mul_single_diag L a' b' la' hca', single_mul_diag L a b lb hrb,
        single_mul_diag L a' b' lb' hrb',
    Matrix.mul_one, Matrix.one_mul, mul_comm la c, mul_comm la' c, ← h1, ← h2]

end NikolovSegal.Quasisimple.LargeField.O

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix CFSG.LieType.Steinberg.SpinFrame

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- conjugating a long-root matrix by a matrix that is diagonal on the frame coordinates and
whose diagonal entries pair up to `ν` -/
theorem root_conj (L : Matrix ι ι K) (τ : K ≃+* K) (idx : Fin n → Bool → ι) (lam : Fin n → Bool → K)
    (P : Fin n → Prop)
    (hcol : ∀ i, P i → ∀ s r, L r (idx i s) = if r = idx i s then lam i s else 0)
    (hrow : ∀ i, P i → ∀ s q, L (idx i s) q = if q = idx i s then lam i s else 0) (ν : K)
    (hν0 : ν ≠ 0) (hν : ∀ i, P i → ∀ s, lam i s * lam i (!s) = ν) (i j : Fin n) (hi : P i)
    (hj : P j) (s t : Bool) (c : K) :
    L * (1 + τ c • longMat K idx i j s t) =
      (1 + (ν⁻¹ * lam i s * lam j t * τ c) • longMat K idx i j s t) * L := by
  have key := mul_root_eq L (idx i s) (idx j (!t)) (idx j t) (idx i (!s)) (lam i s) (lam j t)
    (lam j (!t)) (lam i (!s)) (hcol i hi s) (hcol j hj t) (hrow j hj (!t)) (hrow i hi (!s)) (τ c)
    (ν⁻¹ * lam i s * lam j t * τ c) (by
      have := hν j hj t
      field_simp
      linear_combination (-(lam i s * τ c)) * this) (by
      have := hν i hi s
      field_simp
      linear_combination (-(lam j t * τ c)) * this)
  simp only [longMat, smul_sub, Matrix.smul_single, smul_eq_mul, mul_one]
  exact key

theorem mul_single_mono (L : Matrix ι ι K) (a pa b : ι) (la : K)
    (hc : ∀ r, L r a = if r = pa then la else 0) (x : K) :
    L * Matrix.single a b x = Matrix.single pa b (la * x) := by
  ext r s
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · simp only [Matrix.single_apply, hc]
    by_cases hr : pa = r <;> by_cases hs : b = s <;> simp [hr, hs, eq_comm]
  · intro t _ ht; simp [Matrix.single_apply, Ne.symm ht]
  · simp

theorem single_mul_mono (L : Matrix ι ι K) (p q b : ι) (lb : K)
    (hr : ∀ s, L q s = if s = b then lb else 0) (x : K) :
    Matrix.single p q x * L = Matrix.single p b (x * lb) := by
  ext r s
  rw [Matrix.mul_apply, Finset.sum_eq_single q]
  · simp only [Matrix.single_apply, hr]
    by_cases h1 : p = r <;> by_cases h2 : b = s <;> simp [h1, h2, eq_comm]
  · intro t _ ht; simp [Matrix.single_apply, Ne.symm ht]
  · simp

theorem mul_root_eq_mono (L : Matrix ι ι K) (a b a' b' pa pb pa' pb' : ι) (la la' lb lb' : K)
    (hca : ∀ r, L r a = if r = pa then la else 0) (hca' : ∀ r, L r a' = if r = pa' then la' else 0)
    (hrb : ∀ s, L pb s = if s = b then lb else 0) (hrb' : ∀ s, L pb' s = if s = b' then lb' else 0)
    (c c' : K) (h1 : c * la = c' * lb) (h2 : c * la' = c' * lb') :
    L * (1 + (Matrix.single a b c - Matrix.single a' b' c)) =
      (1 + (Matrix.single pa pb c' - Matrix.single pa' pb' c')) * L := by
  rw [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
    mul_single_mono L a pa b la hca, mul_single_mono L a' pa' b' la' hca',
    single_mul_mono L pa pb b lb hrb, single_mul_mono L pa' pb' b' lb' hrb',
    Matrix.mul_one, Matrix.one_mul, mul_comm la c, mul_comm la' c, ← h1, ← h2]

/-- monomial version of `root_conj`: `L` maps the coordinate `idx i s` to `idx i (τ i s)` -/
theorem root_conj_mono (L : Matrix ι ι K) (τ' : K ≃+* K) (idx : Fin n → Bool → ι)
    (lam : Fin n → Bool → K) (fl : Fin n → Bool → Bool) (hfl : ∀ i s, fl i (!s) = !(fl i s))
    (P : Fin n → Prop)
    (hcol : ∀ i, P i → ∀ s r, L r (idx i s) = if r = idx i (fl i s) then lam i s else 0)
    (hrow : ∀ i, P i → ∀ s q, L (idx i (fl i s)) q = if q = idx i s then lam i s else 0) (ν : K)
    (hν0 : ν ≠ 0) (hν : ∀ i, P i → ∀ s, lam i s * lam i (!s) = ν) (i j : Fin n) (hi : P i)
    (hj : P j) (s t : Bool) (c : K) :
    L * (1 + τ' c • longMat K idx i j s t) =
      (1 + (ν⁻¹ * lam i s * lam j t * τ' c) • longMat K idx i j (fl i s) (fl j t)) * L := by
  have key := mul_root_eq_mono L (idx i s) (idx j (!t)) (idx j t) (idx i (!s))
    (idx i (fl i s)) (idx j (fl j (!t))) (idx j (fl j t)) (idx i (fl i (!s))) (lam i s) (lam j t)
    (lam j (!t)) (lam i (!s)) (hcol i hi s) (hcol j hj t) (hrow j hj (!t)) (hrow i hi (!s)) (τ' c)
    (ν⁻¹ * lam i s * lam j t * τ' c) (by
      have := hν j hj t
      field_simp
      linear_combination (-(lam i s * τ' c)) * this) (by
      have := hν i hi s
      field_simp
      linear_combination (-(lam j t * τ' c)) * this)
  simp only [hfl] at key
  simp only [longMat, smul_sub, Matrix.smul_single, smul_eq_mul, mul_one, hfl]
  exact key

end NikolovSegal.Quasisimple.LargeField.O
