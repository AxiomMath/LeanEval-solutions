module

public import LeanEval.Ore.Lie.GLCore.Step
public import LeanEval.Ore.Lie.GLCore.Identity
public import LeanEval.Ore.Lie.GLCore.Split

/-!
# Generic φ-peel induction step

`phiFact_of_splitData`: transport a `PhiFact` for the block form back along `SplitData`
(conjugation and reindexing).  `peel_dvd`, `peel_coprime`: one level of the tower.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Polynomial

variable {K : Type*} [Field K]

theorem phiFact_of_splitData {φ f : K[X]} {d n : ℕ} {A : Matrix (Fin (d + n)) (Fin (d + n)) K}
    {c0 r0 : Fin (d + n) → K} {G : Matrix (Fin n) (Fin n) K → Prop}
    (hs : SplitData d A c0 r0 G)
    (h : ∀ (A12 : Matrix (Fin d) (Fin n) K) (A21 : Matrix (Fin n) (Fin d) K)
      (S : Matrix (Fin n) (Fin n) K), A12 ≠ 0 → A21 ≠ 0 → G S → S.det = A.det →
      ∀ c r : Fin d ⊕ Fin n → K, (fun i => c (Sum.inl i)) ≠ 0 → (fun i => r (Sum.inl i)) ≠ 0 →
        PhiFact φ f (fromBlocks 1 A12 A21 (S + A21 * A12)) c r) :
    PhiFact φ f A c0 r0 := by
  obtain ⟨P, Pi, A12, A21, S, h1, h2, hblk, h12, h21, hc, hr, hG⟩ := hs
  have hPd : P.det * Pi.det = 1 := by rw [← det_mul, h1, det_one]
  have hdet : S.det = A.det := by
    have e1 : (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (P * A * Pi)).det
        = A.det := by
      rw [det_reindex_self, det_mul, det_mul]
      calc P.det * A.det * Pi.det = (P.det * Pi.det) * A.det := by ring
        _ = A.det := by rw [hPd, one_mul]
    haveI : Invertible (1 : Matrix (Fin d) (Fin d) K) := invertibleOne
    rw [hblk, det_fromBlocks₁₁] at e1
    simpa using e1
  have key := h A12 A21 S h12 h21 hG hdet (fun x => (P *ᵥ c0) (finSumFinEquiv x))
    (fun x => (r0 ᵥ* Pi) (finSumFinEquiv x)) hc hr
  rw [← hblk] at key
  have k2 := PhiFact.reindex finSumFinEquiv key
  have e2 : Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (P * A * Pi)) = P * A * Pi := by
    ext i j; simp
  rw [e2] at k2
  have k3 := PhiFact.conj Pi P h2 h1 k2
  have e3 : Pi * (P * A * Pi) * P = A := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul, Matrix.mul_assoc, h2,
      Matrix.mul_one]
  rw [e3] at k3
  have c3 : Pi *ᵥ ((fun x => (P *ᵥ c0) (finSumFinEquiv x)) ∘ finSumFinEquiv.symm) = c0 := by
    have : ((fun x => (P *ᵥ c0) (finSumFinEquiv x)) ∘ finSumFinEquiv.symm) = P *ᵥ c0 := by
      funext x; simp
    rw [this, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  have r3 : ((fun x => (r0 ᵥ* Pi) (finSumFinEquiv x)) ∘ finSumFinEquiv.symm) ᵥ* P = r0 := by
    have : ((fun x => (r0 ᵥ* Pi) (finSumFinEquiv x)) ∘ finSumFinEquiv.symm) = r0 ᵥ* Pi := by
      funext x; simp
    rw [this, Matrix.vecMul_vecMul, h2, Matrix.vecMul_one]
  rwa [c3, r3] at k3


theorem coeff_zero_mul_ne {p q : K[X]} (hp : p.coeff 0 ≠ 0) (hq : q.coeff 0 ≠ 0) :
    (p * q).coeff 0 ≠ 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero] at *
  rw [eval_mul]
  exact mul_ne_zero hp hq

theorem coeff_zero_pow_ne {p : K[X]} (hp : p.coeff 0 ≠ 0) (k : ℕ) : (p ^ k).coeff 0 ≠ 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero] at *
  rw [eval_pow]
  exact pow_ne_zero _ hp

/-- A level of the tower whose Schur complement carries only a `CycFact` for a polynomial
coprime to `φ`. -/
theorem level_coprime {N : ℕ} [Finite K] (G : ∀ n : ℕ, Matrix (Fin n) (Fin n) K → Prop) {φ r : K[X]}
    {d e : ℕ} (hφ : Irreducible φ) (hm : φ.Monic) (h0 : φ.coeff 0 ≠ 0) (hd : φ.natDegree = d)
    (hcop : IsCoprime φ r) (hr : r.Monic) (hre : r.natDegree = e) (hr0 : r.coeff 0 ≠ 0)
    (he : N ≤ e)
    (split : ∀ n, N ≤ n → ∀ A : Matrix (Fin (d + n)) (Fin (d + n)) K, A.det = 1 → G _ A →
      A ≠ 1 → ∀ c0 r0 : Fin (d + n) → K, c0 ≠ 0 → r0 ≠ 0 → SplitData d A c0 r0 (G n))
    (base : ∀ S : Matrix (Fin e) (Fin e) K, S.det = 1 → G e S → CycFact r S)
    (m : ℕ) (hmd : m = d + e) (A : Matrix (Fin m) (Fin m) K) (hA : A.det = 1) (hG : G m A)
    (c0 r0 : Fin m → K) (hc : c0 ≠ 0) (hr' : r0 ≠ 0) :
    PhiFact φ (φ * r) A c0 r0 := by
  subst hmd
  by_cases h1 : A = 1
  · subst h1
    refine phiFact_one hφ (hm.mul hr) ?_ (coeff_zero_mul_ne h0 hr0) (dvd_mul_right _ _) c0 r0 hc hr'
    rw [hm.natDegree_mul hr, hd, hre, Fintype.card_fin]
  · refine phiFact_of_splitData (split e he A hA hG h1 c0 r0 hc hr') ?_
    subst hd
    intro A12 A21 S h12 h21 hGS hdS c r hcr hrr
    exact phiFact_step_coprime hφ hm h0 hcop A12 A21 S (base S (hdS.trans hA) hGS) c r hcr hrr

/-- A level of the tower whose Schur complement carries a `PhiFact` for `f'` with `φ ∣ f'`. -/
theorem level_dvd {N : ℕ} [Finite K] (G : ∀ n : ℕ, Matrix (Fin n) (Fin n) K → Prop) {φ f' : K[X]}
    {d n : ℕ} (hφ : Irreducible φ) (hm : φ.Monic) (h0 : φ.coeff 0 ≠ 0) (hd : φ.natDegree = d)
    (hqd : ¬ (Nat.card K = 2 ∧ d = 2)) (hdvd : φ ∣ f') (hf : f'.Monic)
    (hfn : f'.natDegree = n) (hf0 : f'.coeff 0 ≠ 0) (hn : N ≤ n)
    (split : ∀ n, N ≤ n → ∀ A : Matrix (Fin (d + n)) (Fin (d + n)) K, A.det = 1 → G _ A →
      A ≠ 1 → ∀ c0 r0 : Fin (d + n) → K, c0 ≠ 0 → r0 ≠ 0 → SplitData d A c0 r0 (G n))
    (IH : ∀ S : Matrix (Fin n) (Fin n) K, S.det = 1 → G n S →
      ∀ c r : Fin n → K, c ≠ 0 → r ≠ 0 → PhiFact φ f' S c r)
    (m : ℕ) (hmd : m = d + n) (A : Matrix (Fin m) (Fin m) K) (hA : A.det = 1) (hG : G m A)
    (c0 r0 : Fin m → K) (hc : c0 ≠ 0) (hr' : r0 ≠ 0) :
    PhiFact φ (φ * f') A c0 r0 := by
  subst hmd
  by_cases h1 : A = 1
  · subst h1
    refine phiFact_one hφ (hm.mul hf) ?_ (coeff_zero_mul_ne h0 hf0) (dvd_mul_right _ _) c0 r0 hc hr'
    rw [hm.natDegree_mul hf, hd, hfn, Fintype.card_fin]
  · refine phiFact_of_splitData (split n hn A hA hG h1 c0 r0 hc hr') ?_
    subst hd
    intro A12 A21 S h12 h21 hGS hdS c r hcr hrr
    exact phiFact_step_dvd hφ hm h0 hqd hdvd A12 A21 S h12 h21
      (IH S (hdS.trans hA) hGS) c r hcr hrr

/-- The tower: from a level-1 base, all levels `φ^(a+1) * r`. -/
theorem tower {N : ℕ} [Finite K] (G : ∀ n : ℕ, Matrix (Fin n) (Fin n) K → Prop) {φ r : K[X]}
    {d e : ℕ} (hφ : Irreducible φ) (hm : φ.Monic) (h0 : φ.coeff 0 ≠ 0) (hd : φ.natDegree = d)
    (hqd : ¬ (Nat.card K = 2 ∧ d = 2)) (hr : r.Monic) (hre : r.natDegree = e)
    (hr0 : r.coeff 0 ≠ 0) (hde : N ≤ d + e)
    (split : ∀ n, N ≤ n → ∀ A : Matrix (Fin (d + n)) (Fin (d + n)) K, A.det = 1 → G _ A →
      A ≠ 1 → ∀ c0 r0 : Fin (d + n) → K, c0 ≠ 0 → r0 ≠ 0 → SplitData d A c0 r0 (G n))
    (base : ∀ m, m = d + e → ∀ A : Matrix (Fin m) (Fin m) K, A.det = 1 → G m A →
      ∀ c0 r0 : Fin m → K, c0 ≠ 0 → r0 ≠ 0 → PhiFact φ (φ * r) A c0 r0)
    (a : ℕ) : ∀ m, m = d * (a + 1) + e → ∀ A : Matrix (Fin m) (Fin m) K, A.det = 1 → G m A →
      ∀ c0 r0 : Fin m → K, c0 ≠ 0 → r0 ≠ 0 → PhiFact φ (φ ^ (a + 1) * r) A c0 r0 := by
  induction a with
  | zero =>
    intro m hmd A hA hG c0 r0 hc hr'
    have := base m (by simpa using hmd) A hA hG c0 r0 hc hr'
    simpa using this
  | succ a ih =>
    intro m hmd A hA hG c0 r0 hc hr'
    have hpos : d ≤ d * (a + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos a)
    have hmd' : m = d + (d * (a + 1) + e) := by rw [hmd]; ring
    have hmon : (φ ^ (a + 1) * r).Monic := (hm.pow _).mul hr
    have key := level_dvd G hφ hm h0 hd hqd (f' := φ ^ (a + 1) * r) (n := d * (a + 1) + e)
      (Dvd.dvd.mul_right (dvd_pow_self φ (Nat.succ_ne_zero a)) r) hmon
      (by rw [(hm.pow _).natDegree_mul hr, hm.natDegree_pow, hd, hre]; ring)
      (coeff_zero_mul_ne (coeff_zero_pow_ne h0 _) hr0) (by omega) split
      (fun S hS hGS c r' hc' hr'' => ih _ rfl S hS hGS c r' hc' hr'') m hmd' A hA hG c0 r0 hc hr'
    have : φ ^ (a + 1 + 1) * r = φ * (φ ^ (a + 1) * r) := by ring
    rwa [this]

end CFSG.LeanEval.Ore.GLCore
