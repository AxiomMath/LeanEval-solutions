module

public import LeanEval.Ore.Lie.GLCore.ExcConj
public import LeanEval.Ore.Lie.GLCore.Exceptions
public import LeanEval.Ore.Lie.GLCore.Bridge
public import LeanEval.Ore.Lie.GLCore.Identity
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# `-transvections` factor through every non-"even" characteristic polynomial

If `f` is monic of degree `n` with `f(−X) ≠ (−1)ⁿ f` then every `A` with `rank (A+1) = 1`, `(A+1)² = 0`
satisfies `CycFact f A`.  Construction: `s` cyclic with cyclic vector `x`, basis `bⱼ = sʲ x`,
`S = diag((−1)ʲ)` in this basis; `t = S s S` is conjugate to `s`, `s + t` kills `b₀,…,b_{n-2}`
so has rank `≤ 1`, and it is nonzero exactly when `f` is not "even".  Then `A ~ s t⁻¹`.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Polynomial

variable {K : Type*} [Field K]

/-- coefficients of `f(−X)` -/
theorem coeff_comp_neg_X' (f : K[X]) (i : ℕ) : (f.comp (-X)).coeff i = (-1) ^ i * f.coeff i := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq, mul_add]
  | monomial k a =>
    have : (monomial k a).comp (-X) = monomial k (a * (-1) ^ k) := by
      rw [monomial_comp, neg_pow (X : K[X]) k, ← C_mul_X_pow_eq_monomial]
      simp [mul_assoc, ← C_pow]
    rw [this, coeff_monomial, coeff_monomial]
    split_ifs with h
    · subst h; ring
    · simp

theorem cyc_basis {n : ℕ} [NeZero n] {s : Matrix (Fin n) (Fin n) K} {f : K[X]} (hs : IsCyc s f) :
    ∃ (x : Fin n → K) (B : Module.Basis (Fin n) K (Fin n → K)),
      (∀ j, B j = s ^ (j : ℕ) *ᵥ x) ∧ (∀ P : K[X], aeval s P *ᵥ x = 0 → f ∣ P) := by
  obtain ⟨x, hx1, hx2⟩ := hs.exists_vec
  have hdeg := hs.natDegree_eq
  rw [Fintype.card_fin] at hdeg
  have hli : LinearIndependent K (fun j : Fin n => s ^ (j : ℕ) *ᵥ x) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    set q : K[X] := ∑ i : Fin n, C (c i) * X ^ (i : ℕ) with hq
    have h1 : aeval s q *ᵥ x = 0 := by
      rw [← hc]
      simp only [hq, map_sum, map_mul, aeval_C, aeval_X_pow, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec]
    have h2 := hx1 q h1
    have h3 : q = 0 := by
      refine eq_zero_of_dvd_of_degree_lt h2 ?_
      have : q.degree < (n : WithBot ℕ) := degree_sum_fin_lt c
      rw [degree_eq_natDegree hs.monic.ne_zero, hdeg]
      exact_mod_cast this
    have := congrArg (fun p => p.coeff j) h3
    simp only [hq, finset_sum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at this
    rw [Finset.sum_eq_single j] at this
    · simpa using this
    · intro i _ hij
      have : (j : ℕ) ≠ (i : ℕ) := fun h => hij (Fin.ext h.symm)
      simp [this]
    · simp
  refine ⟨x, basisOfLinearIndependentOfCardEqFinrank hli (by simp), fun j => ?_, hx1⟩
  simp

theorem rank_pos_of_ne_zero' {m : ℕ} (A : Matrix (Fin m) (Fin m) K) (h : A ≠ 0) : 1 ≤ A.rank := by
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  apply h
  have h1 : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 h0
  have h2 : A.mulVecLin = 0 := LinearMap.range_eq_bot.1 h1
  ext i j
  have := congrFun (LinearMap.congr_fun h2 (Pi.single j 1)) i
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using this

theorem exists_pair {n : ℕ} [NeZero n] {f : K[X]} (hf : f.Monic) (hdeg : f.natDegree = n)
    (h2 : (2 : K) ≠ 0) (hnsym : ¬ f.comp (-X) = (-1) ^ n * f) :
    ∃ s S : Matrix (Fin n) (Fin n) K, S * S = 1 ∧ IsCyc s f ∧ (s + S * s * S).rank = 1 := by
  classical
  obtain ⟨s, hs⟩ := exists_isCyc (K := K) (ι := Fin n) hf (by simp [hdeg])
  obtain ⟨x, B, hB, hx1⟩ := cyc_basis hs
  let σ : (Fin n → K) →ₗ[K] (Fin n → K) := B.constr K (fun j => ((-1 : K) ^ (j : ℕ)) • B j)
  have hσ : ∀ j, σ (B j) = ((-1 : K) ^ (j : ℕ)) • B j := fun j => B.constr_basis K _ j
  let S : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' σ
  have hSv : ∀ v, S *ᵥ v = σ v := fun v => LinearMap.toMatrix'_mulVec σ v
  have hSS : S * S = 1 := by
    have : σ ∘ₗ σ = LinearMap.id := by
      refine B.ext fun j => ?_
      simp only [LinearMap.comp_apply, hσ, map_smul, LinearMap.id_apply, smul_smul, ← mul_pow]
      simp
    rw [← LinearMap.toMatrix'_comp, this, LinearMap.toMatrix'_id]
  refine ⟨s, S, hSS, hs, ?_⟩
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let ℓ : Fin n := ⟨n - 1, by omega⟩
  have hsB : ∀ (j : Fin n) (hj : (j : ℕ) + 1 < n), s *ᵥ B j = B ⟨j + 1, hj⟩ := by
    intro j hj
    rw [hB, hB]; simp only
    rw [Matrix.mulVec_mulVec, ← pow_succ']
  have hSB : ∀ j, S *ᵥ B j = ((-1 : K) ^ (j : ℕ)) • B j := fun j => by rw [hSv, hσ]
  set N : Matrix (Fin n) (Fin n) K := s + S * s * S with hN
  have hNv : ∀ v, N *ᵥ v = s *ᵥ v + S *ᵥ (s *ᵥ (S *ᵥ v)) := by
    intro v
    rw [hN, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hNB : ∀ j : Fin n, (j : ℕ) + 1 < n → N *ᵥ B j = 0 := by
    intro j hj
    rw [hNv, hSB, Matrix.mulVec_smul, hsB j hj, Matrix.mulVec_smul, hSB ⟨j + 1, by omega⟩]
    simp only [smul_smul]
    have h1 : ((-1 : K) ^ (j : ℕ)) * ((-1) ^ (j : ℕ)) = 1 := by rw [← mul_pow]; simp
    have : ((-1 : K) ^ (j : ℕ)) * (-1) ^ ((j : ℕ) + 1) = -1 := by
      rw [pow_succ]; linear_combination (-1) * h1
    rw [this]; simp
  have hz : N *ᵥ B ℓ ≠ 0 := by
    intro hz0
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hrel : s *ᵥ B ℓ = -∑ i : Fin n, f.coeff i • B i := by
      have h0 : aeval s f *ᵥ x = 0 := by rw [hs.aeval_eq_zero, Matrix.zero_mulVec]
      rw [aeval_eq_sum_range, hdeg, Finset.sum_range_succ, Matrix.add_mulVec, Matrix.sum_mulVec] at h0
      have hc : f.coeff n = 1 := by rw [← hdeg]; exact hf.coeff_natDegree
      have h1 : s *ᵥ B ℓ = s ^ n *ᵥ x := by
        rw [hB, Matrix.mulVec_mulVec, ← pow_succ']
        congr 2
        show n - 1 + 1 = n
        omega
      rw [h1, eq_neg_iff_add_eq_zero, add_comm]
      rw [hc] at h0
      simp only [Matrix.smul_mulVec, one_smul] at h0
      rw [Finset.sum_range] at h0
      simpa [hB] using h0
    have hSr : S *ᵥ (s *ᵥ B ℓ) = -∑ i : Fin n, (f.coeff i * (-1) ^ (i : ℕ)) • B i := by
      rw [hrel, hSv, map_neg, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hσ, smul_smul]
    have hzz : N *ᵥ B ℓ = -∑ i : Fin n,
        (f.coeff i * (1 + (-1) ^ (n - 1) * (-1) ^ (i : ℕ))) • B i := by
      rw [hNv, hSB ℓ, Matrix.mulVec_smul, Matrix.mulVec_smul, hSr, hrel]
      simp only [smul_neg, ← Finset.smul_sum, ← neg_add', neg_inj]
      have hs1 : ∀ i : Fin n, (f.coeff i * (1 + (-1) ^ (n - 1) * (-1) ^ (i : ℕ))) • B i =
          f.coeff i • B i + ((-1 : K) ^ (n - 1)) • (f.coeff i * (-1) ^ (i : ℕ)) • B i := by
        intro i
        rw [smul_smul, ← add_smul]; congr 1; ring
      simp only [hs1, Finset.sum_add_distrib, ← Finset.smul_sum]
      have hl : ((ℓ : Fin n) : ℕ) = n - 1 := rfl
      rw [hl]; abel
    have hsum : ∑ i : Fin n, (f.coeff i * (1 + (-1) ^ (n - 1) * (-1) ^ (i : ℕ))) • B i = 0 := by
      rw [hz0] at hzz; exact neg_eq_zero.1 hzz.symm
    have hd := Fintype.linearIndependent_iff.1 B.linearIndependent _ hsum
    apply hnsym
    ext k
    rw [coeff_comp_neg_X']
    have hpow : (-1 : K[X]) ^ n = C ((-1 : K) ^ n) := by simp [map_pow]
    rw [hpow, coeff_C_mul]
    rcases lt_trichotomy k n with hk | hk | hk
    · have hdk := hd ⟨k, hk⟩
      simp only at hdk
      by_cases hfk : f.coeff k = 0
      · rw [hfk]; simp
      · have h1 : (1 + (-1 : K) ^ (n - 1) * (-1) ^ k) = 0 := by
          rcases mul_eq_zero.1 hdk with h | h
          · exact absurd h hfk
          · exact h
        have h3 : ((-1 : K) ^ k) = (-1) ^ n := by
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          simp only [Nat.add_sub_cancel] at h1
          have hm : ((-1 : K) ^ m) * ((-1) ^ m) = 1 := by rw [← mul_pow]; simp
          rw [pow_succ]
          linear_combination ((-1 : K) ^ m) * h1 - ((-1 : K) ^ k) * hm
        rw [h3]
    · subst hk; simp [coeff_natDegree] 
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  have hrle : N.rank ≤ 1 := by
    have hsub : LinearMap.range N.mulVecLin ≤ Submodule.span K {N *ᵥ B ℓ} := by
      rintro y ⟨v, rfl⟩
      rw [Matrix.mulVecLin_apply]
      have hv : N *ᵥ v = ∑ j, B.repr v j • (N *ᵥ B j) := by
        have h := map_sum N.mulVecLin (fun j => B.repr v j • B j) Finset.univ
        simpa [Matrix.mulVecLin_apply, B.sum_repr] using h
      rw [hv, Finset.sum_eq_single ℓ]
      · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · intro j _ hj
        have hj' : (j : ℕ) + 1 < n := by
          have : (j : ℕ) ≠ n - 1 := fun h => hj (Fin.ext h)
          have := j.2
          omega
        rw [hNB j hj', smul_zero]
      · simp
    calc N.rank = Module.finrank K (LinearMap.range N.mulVecLin) := rfl
      _ ≤ Module.finrank K (Submodule.span K {N *ᵥ B ℓ}) := Submodule.finrank_mono hsub
      _ ≤ 1 := by
        rw [finrank_span_singleton hz]
  have hNne : N ≠ 0 := fun h => hz (by rw [h, Matrix.zero_mulVec])
  have := rank_pos_of_ne_zero' N hNne
  omega

theorem sq_zero_of_rank_one_det' {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (hr : (A - 1).rank = 1)
    (hd : A.det = 1) : (A - 1) * (A - 1) = 0 := by
  obtain ⟨a, c, -, -, hM⟩ := exists_vecMulVec_of_rank_eq_one (A - 1) hr
  have hA : A = 1 + vecMulVec a c := by rw [← hM]; abel
  have hdet : (1 + vecMulVec a c : Matrix (Fin n) (Fin n) K).det = 1 + c ⬝ᵥ a := by
    rw [Matrix.vecMulVec_eq (Fin 1)]
    exact Matrix.det_one_add_replicateCol_mul_replicateRow a c
  have hca : c ⬝ᵥ a = 0 := by
    rw [hA, hdet] at hd
    linear_combination hd
  rw [hM, Matrix.vecMulVec_mul_vecMulVec, hca]
  simp

/-- **`-transvections` for any non-even `f`.** -/
theorem cycFact_neg_transvection_nonsym {n : ℕ} [NeZero n] (hev : Even n) {f : K[X]} (hf : f.Monic)
    (hdeg : f.natDegree = n) (h0 : f.coeff 0 ≠ 0) (h2 : (2 : K) ≠ 0)
    (hnsym : ¬ f.comp (-X) = (-1) ^ n * f)
    (A : Matrix (Fin n) (Fin n) K) (hA : (A + 1).rank = 1) (hA2 : (A + 1) * (A + 1) = 0) :
    CycFact f A := by
  classical
  obtain ⟨s, S, hSS, hs, hr⟩ := exists_pair hf hdeg h2 hnsym
  set t : Matrix (Fin n) (Fin n) K := S * s * S with ht
  have htc : IsCyc t f := isCyc_conjM S S hSS hSS hs
  have hdets : s.det = (-1) ^ n * f.coeff 0 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, hs.1]; simp
  have hsU : IsUnit s.det := by
    rw [hdets]; exact IsUnit.mul (IsUnit.pow _ isUnit_neg_one) (isUnit_iff_ne_zero.2 h0)
  have hdetS : S.det * S.det = 1 := by rw [← Matrix.det_mul, hSS, Matrix.det_one]
  have hdett : t.det = s.det := by
    rw [ht, Matrix.det_mul, Matrix.det_mul]
    linear_combination s.det * hdetS
  have htU : IsUnit t.det := by rw [hdett]; exact hsU
  have hsi : s * s⁻¹ = 1 := Matrix.mul_nonsing_inv _ hsU
  have hti : t * t⁻¹ = 1 := Matrix.mul_nonsing_inv _ htU
  set P' : Matrix (Fin n) (Fin n) K := s * t⁻¹ with hP'
  have hcyc : CycFact f P' := by
    refine ⟨s, t⁻¹, ?_, hP', hs, ?_⟩
    · rw [Matrix.det_nonsing_inv]; exact (hdett ▸ hsU).ringInverse
    · rw [Matrix.nonsing_inv_nonsing_inv _ htU]; exact htc
  have hP'1 : P' + 1 = (s + t) * t⁻¹ := by
    rw [Matrix.add_mul, hti, hP']
  have hrk : (P' + 1).rank = 1 := by
    rw [hP'1, Matrix.rank_mul_eq_left_of_isUnit_det _ _ ?_]
    · exact hr
    · rw [Matrix.det_nonsing_inv]; exact (htU).ringInverse
  have hdetP' : P'.det = 1 := by
    rw [hP', Matrix.det_mul, Matrix.det_nonsing_inv, hdett]
    exact Ring.mul_inverse_cancel _ hsU
  have hneg1 : ((-P') - 1).rank = 1 := by
    have : -P' - 1 = -(P' + 1) := by abel
    rw [this, rank_neg_aux]; exact hrk
  have hdetn : (-P').det = 1 := by
    rw [Matrix.det_neg, hdetP', Fintype.card_fin, hev.neg_one_pow, one_mul]
  have hsq' := sq_zero_of_rank_one_det' (-P') hneg1 hdetn
  have hnegA : ((-A) - 1).rank = 1 := by
    have : -A - 1 = -(A + 1) := by abel
    rw [this, rank_neg_aux]; exact hA
  have hsqA : ((-A) - 1) * ((-A) - 1) = 0 := by
    have : -A - 1 = -(A + 1) := by abel
    rw [this, Matrix.neg_mul, Matrix.mul_neg, neg_neg]; exact hA2
  obtain ⟨P, Pi, h1, h2', hconj⟩ := transvection_conj hnegA hsqA hneg1 hsq'
  have hP'eq : P' = P * A * Pi := by
    have := hconj
    rw [Matrix.mul_neg, Matrix.neg_mul, neg_inj] at this
    exact this
  have hc := CycFact.conj Pi P h2' h1 hcyc
  have : Pi * P' * P = A := by
    rw [hP'eq]
    calc Pi * (P * A * Pi) * P = (Pi * P) * A * (Pi * P) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [h2', Matrix.one_mul, Matrix.mul_one]
  rwa [this] at hc

end CFSG.LeanEval.Ore.GLCore
