module

public import LeanEval.Ore.Lie.GLCore.BlockPoly
public import LeanEval.Ore.Lie.GLCore.Bridge
public import LeanEval.Ore.Lie.GLCore.ExcConj
public import LeanEval.Ore.Lie.GLCore.ExcStd
public import LeanEval.Ore.Lie.GLCore.Identity

/-!
Transvections over a prime-power characteristic polynomial: `s' = (1 - u w) s` stays cyclic.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Polynomial CFSG.LeanEval.Ore

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem urBlock_add (f : K[X]) (M N1 N2 : Matrix ι ι K) :
    urBlock f M M (N1 + N2) = urBlock f M M N1 + urBlock f M M N2 := by
  simp only [urBlock, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add]

theorem urBlock_smul (f : K[X]) (M N : Matrix ι ι K) (c : K) :
    urBlock f M M (c • N) = c • urBlock f M M N := by
  simp only [urBlock, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, smul_comm c]

theorem pow_sub_eq (M N : Matrix ι ι K) (hN : ∀ j : ℕ, N * M ^ j * N = 0) (k : ℕ) :
    (M - N) ^ k = M ^ k - ∑ i ∈ Finset.range k, M ^ i * N * M ^ (k - 1 - i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Finset.sum_range_succ]
    have h0 : (∑ i ∈ Finset.range k, M ^ i * N * M ^ (k - 1 - i)) * N = 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [show M ^ i * N * M ^ (k - 1 - i) * N = M ^ i * (N * M ^ (k - 1 - i) * N) by
        simp only [Matrix.mul_assoc], hN, Matrix.mul_zero]
    have h1 : (∑ i ∈ Finset.range k, M ^ i * N * M ^ (k - 1 - i)) * M
        = ∑ i ∈ Finset.range k, M ^ i * N * M ^ (k - i) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have : k - i = (k - 1 - i) + 1 := by have := Finset.mem_range.1 hi; omega
      rw [this, pow_succ, Matrix.mul_assoc _ (M ^ (k - 1 - i)) M]
    have e : ∀ i, k + 1 - 1 - i = k - i := fun i => by omega
    simp only [e, Nat.sub_self, pow_zero, Matrix.mul_one]
    rw [sub_mul, mul_sub, mul_sub, h0, sub_zero, h1, pow_succ M k]
    abel

theorem aeval_sub_eq (M N : Matrix ι ι K) (hN : ∀ j : ℕ, N * M ^ j * N = 0) (p : K[X]) :
    aeval (M - N) p = aeval M p - urBlock p M M N := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, urBlock, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_sub_eq M N hN, smul_sub]


theorem commute_aeval' (M : Matrix ι ι K) (p : K[X]) (k : ℕ) :
    aeval M p * M ^ k = M ^ k * aeval M p := by
  have h : aeval M p * M = M * aeval M p := by
    have : aeval M (p * X) = aeval M (X * p) := by rw [mul_comm]
    simpa [map_mul, aeval_X] using this
  exact (Commute.pow_right h k)

/-- the rank-one perturbation attached to a functional `ℓ` -/
def pertN (M Φ : Matrix ι ι K) (u ℓ : ι → K) : Matrix ι ι K :=
  vecMulVec u (((ℓ ᵥ* Φ) ᵥ* M))

theorem pertN_mul_eq_zero (M Φ : Matrix ι ι K) (hc : ∀ k : ℕ, Φ * M ^ k = M ^ k * Φ)
    (u ℓ : ι → K) (B : Matrix ι ι K) (j : ℕ) (hB : Φ * B = 0) :
    pertN M Φ u ℓ * (M ^ j * B) = 0 := by
  unfold pertN
  rw [Matrix.vecMulVec_mul]
  have : ((ℓ ᵥ* Φ) ᵥ* M) ᵥ* (M ^ j * B) = 0 := by
    rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul]
    have : Φ * (M * (M ^ j * B)) = M ^ (j + 1) * (Φ * B) := by
      calc Φ * (M * (M ^ j * B)) = Φ * M ^ (j + 1) * B := by
            rw [pow_succ']; simp only [Matrix.mul_assoc]
        _ = M ^ (j + 1) * (Φ * B) := by rw [hc, Matrix.mul_assoc]
    rw [this, hB, Matrix.mul_zero, Matrix.vecMul_zero]
  rw [this]
  ext i j; simp [vecMulVec_apply]

theorem pertN_sq (M Φ : Matrix ι ι K) (hc : ∀ k : ℕ, Φ * M ^ k = M ^ k * Φ)
    (u ℓ : ι → K) (hu : Φ *ᵥ u = 0) (j : ℕ) :
    pertN M Φ u ℓ * M ^ j * pertN M Φ u ℓ = 0 := by
  have hB : Φ * vecMulVec u (((ℓ ᵥ* Φ) ᵥ* M)) = 0 := by
    rw [Matrix.mul_vecMulVec, hu]; ext i j; simp [vecMulVec_apply]
  have := pertN_mul_eq_zero M Φ hc u ℓ (vecMulVec u (((ℓ ᵥ* Φ) ᵥ* M))) j hB
  unfold pertN at this ⊢
  rw [Matrix.mul_assoc]
  exact this

theorem Phi_mul_urBlock (M Φ : Matrix ι ι K) (hc : ∀ k : ℕ, Φ * M ^ k = M ^ k * Φ)
    (u ℓ : ι → K) (hu : Φ *ᵥ u = 0) (g : K[X]) :
    Φ * urBlock g M M (pertN M Φ u ℓ) = 0 := by
  unfold urBlock
  rw [Matrix.mul_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.mul_sum]
  rw [Finset.sum_eq_zero, smul_zero]
  intro i _
  have h0 : Φ * pertN M Φ u ℓ = 0 := by
    unfold pertN; rw [Matrix.mul_vecMulVec, hu]; ext a b; simp [vecMulVec_apply]
  calc Φ * (M ^ i * pertN M Φ u ℓ * M ^ (k - 1 - i))
      = (Φ * M ^ i) * pertN M Φ u ℓ * M ^ (k - 1 - i) := by simp only [Matrix.mul_assoc]
    _ = M ^ i * (Φ * pertN M Φ u ℓ) * M ^ (k - 1 - i) := by rw [hc]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h0]; simp

theorem urBlock_mul_Phi (M Φ B : Matrix ι ι K) (hc : ∀ k : ℕ, Φ * M ^ k = M ^ k * Φ)
    (u ℓ : ι → K) (hB : Φ * B = 0) (g : K[X]) :
    urBlock g M M (pertN M Φ u ℓ) * B = 0 := by
  unfold urBlock
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Matrix.smul_mul, Finset.sum_mul]
  rw [Finset.sum_eq_zero, smul_zero]
  intro i _
  rw [Matrix.mul_assoc, Matrix.mul_assoc, pertN_mul_eq_zero M Φ hc u ℓ B _ hB]
  simp


theorem pertN_add (M Φ : Matrix ι ι K) (u ℓ₁ ℓ₂ : ι → K) :
    pertN M Φ u (ℓ₁ + ℓ₂) = pertN M Φ u ℓ₁ + pertN M Φ u ℓ₂ := by
  unfold pertN
  rw [Matrix.add_vecMul, Matrix.add_vecMul, Matrix.vecMulVec_add]

theorem pertN_smul (M Φ : Matrix ι ι K) (u ℓ : ι → K) (c : K) :
    pertN M Φ u (c • ℓ) = c • pertN M Φ u ℓ := by
  unfold pertN
  rw [Matrix.smul_vecMul, Matrix.smul_vecMul, Matrix.vecMulVec_smul]

theorem exists_dot_of_linear (f : (ι → K) →ₗ[K] K) : ∃ ℓ : ι → K, ∀ v, f v = ℓ ⬝ᵥ v := by
  refine ⟨fun i => f (Pi.single i 1), fun v => ?_⟩
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (Pi.single i (v i) : ι → K) = v i • Pi.single i 1 := by
    ext j; simp [Pi.single_apply]
  rw [this, map_smul, smul_eq_mul, mul_comm]

theorem exists_pert {φ : K[X]} (hφm : φ.Monic) (hφ : Irreducible φ) {a : ℕ} (ha : 2 ≤ a)
    {M : Matrix ι ι K} (hM : IsCyc M (φ ^ a))
    (hcond : (∃ c : K, c ≠ 0 ∧ c ≠ 1) ∨ 2 ≤ (a - 1) * φ.natDegree) :
    ∃ u w : ι → K, u ≠ 0 ∧ w ≠ 0 ∧ w ⬝ᵥ u = 0 ∧
      IsCyc ((1 - vecMulVec u w) * M) (φ ^ a) := by
  obtain ⟨x0, hann, -⟩ := hM.exists_vec
  have hprime : Prime φ := hφ.prime
  set Φ := aeval M φ with hΦ
  set Φ1 := aeval M (φ ^ (a - 1)) with hΦ1
  have hc : ∀ k : ℕ, Φ * M ^ k = M ^ k * Φ := commute_aeval' M φ
  have hφa : aeval M (φ ^ a) = 0 := hM.aeval_eq_zero
  have hΦΦ1 : Φ * Φ1 = 0 := by
    rw [hΦ, hΦ1, ← map_mul, ← pow_succ', Nat.sub_add_cancel (by omega), hφa]
  set u : ι → K := Φ1 *ᵥ x0 with hu
  have hu0 : u ≠ 0 := by
    intro h0
    have := hann _ h0
    rw [pow_dvd_pow_iff hprime.ne_zero hprime.not_unit] at this
    omega
  have hΦu : Φ *ᵥ u = 0 := by
    rw [hu, Matrix.mulVec_mulVec, hΦΦ1, Matrix.zero_mulVec]
  have hNN : ∀ ℓ, ∀ j : ℕ, pertN M Φ u ℓ * M ^ j * pertN M Φ u ℓ = 0 :=
    fun ℓ j => pertN_sq M Φ hc u ℓ hΦu j
  have hsub : ∀ ℓ p, aeval (M - pertN M Φ u ℓ) p = aeval M p - urBlock p M M (pertN M Φ u ℓ) :=
    fun ℓ p => aeval_sub_eq M _ (hNN ℓ) p
  -- the perturbed matrix is killed by `φ^a`
  have hs1 : ∀ ℓ, aeval (M - pertN M Φ u ℓ) (φ ^ a) = 0 := by
    intro ℓ
    rw [hsub, hφa, zero_sub, neg_eq_zero]
    have : φ ^ a = φ * φ ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
    rw [this, urBlock_mul, ← hΦ, ← hΦ1, Phi_mul_urBlock M Φ hc u ℓ hΦu,
      urBlock_mul_Phi M Φ Φ1 hc u ℓ hΦΦ1, zero_add]
  -- the key quantity
  set Γ : (ι → K) → (ι → K) := fun ℓ => urBlock (φ ^ (a - 1)) M M (pertN M Φ u ℓ) *ᵥ x0 with hΓ
  have hΓadd : ∀ ℓ₁ ℓ₂, Γ (ℓ₁ + ℓ₂) = Γ ℓ₁ + Γ ℓ₂ := by
    intro ℓ₁ ℓ₂
    simp only [hΓ, pertN_add, urBlock_add, Matrix.add_mulVec]
  have hΓsmul : ∀ (c : K) ℓ, Γ (c • ℓ) = c • Γ ℓ := by
    intro c ℓ
    simp only [hΓ, pertN_smul, urBlock_smul, Matrix.smul_mulVec]
  have hs2 : ∀ ℓ, aeval (M - pertN M Φ u ℓ) (φ ^ (a - 1)) *ᵥ x0 = u - Γ ℓ := by
    intro ℓ
    rw [hsub, Matrix.sub_mulVec]
  have hrow : ∀ ℓ x, (ℓ ᵥ* Φ) ⬝ᵥ x = ℓ ⬝ᵥ (Φ *ᵥ x) := fun ℓ x => (Matrix.dotProduct_mulVec _ _ _).symm
  have hΦ0 : Φ ≠ 0 := by
    intro h0
    have := hM.dvd (g := φ) (by rw [← hΦ]; exact h0)
    have := (pow_dvd_pow_iff hprime.ne_zero hprime.not_unit).1 (by simpa using this : φ ^ a ∣ φ ^ 1)
    omega
  have hex : ∃ ℓ, ℓ ᵥ* Φ ≠ 0 ∧ Γ ℓ ≠ u := by
    by_contra hcon
    push Not at hcon
    rcases hcond with ⟨c, hc0, hc1⟩ | hdeg
    · obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ι → K, ℓ ᵥ* Φ ≠ 0 := by
        by_contra h; push Not at h
        apply hΦ0
        ext i j
        have := congrFun (h (Pi.single i 1)) j
        simpa [Matrix.single_vecMul] using this
      have h1 := hcon ℓ hℓ
      have h2 := hcon (c • ℓ) (by
        rw [Matrix.smul_vecMul]; exact smul_ne_zero hc0 hℓ)
      rw [hΓsmul, h1] at h2
      apply hu0
      have : (c - 1) • u = 0 := by rw [sub_smul, h2, one_smul, sub_self]
      exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hc1)
    · -- two independent vectors `Φ x₀`, `Φ M x₀`
      set y1 : ι → K := Φ *ᵥ x0 with hy1def
      set y2 : ι → K := Φ *ᵥ (M *ᵥ x0) with hy2def
      have hdegφ : 2 ≤ (φ ^ (a - 1)).natDegree := by
        rw [natDegree_pow]; exact hdeg
      have hcancel : ∀ q : K[X], q ≠ 0 → q.natDegree ≤ 1 → aeval M (φ * q) *ᵥ x0 = 0 → False := by
        intro q hq0 hq1 hz
        have h1 := hann _ hz
        have h2 : φ ^ (a - 1) ∣ q := by
          rw [show φ ^ a = φ * φ ^ (a - 1) by rw [← pow_succ']; congr 1; omega] at h1
          exact (mul_dvd_mul_iff_left hprime.ne_zero).1 h1
        have := natDegree_le_of_dvd h2 hq0
        omega
      have hn1 : y1 ∉ Submodule.span K {y2} := by
        intro hmem
        obtain ⟨c, hcy⟩ := Submodule.mem_span_singleton.1 hmem
        refine hcancel (1 - C c * X) ?_ ?_ ?_
        · intro h0
          have := congrArg (fun p => p.coeff 0) h0
          simp at this
        · calc (1 - C c * X : K[X]).natDegree ≤ max (1 : K[X]).natDegree (C c * X).natDegree :=
                natDegree_sub_le _ _
            _ ≤ 1 := by
                refine max_le (by simp) ?_
                exact (natDegree_C_mul_le _ _).trans (by simp)
        · rw [mul_sub, mul_one, map_sub, map_mul, map_mul, aeval_C, aeval_X, Matrix.sub_mulVec]
          have : (algebraMap K (Matrix ι ι K)) c = c • (1 : Matrix ι ι K) := Algebra.algebraMap_eq_smul_one c
          rw [this]
          simp only [← hΦ]
          rw [show Φ * (c • (1 : Matrix ι ι K) * M) = c • (Φ * M) by
            rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]]
          rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
          rw [← hy1def, ← hy2def, ← hcy, sub_self]
      have hn2 : y2 ∉ Submodule.span K {y1} := by
        intro hmem
        obtain ⟨c, hcy⟩ := Submodule.mem_span_singleton.1 hmem
        refine hcancel (X - C c) ?_ ?_ ?_
        · intro h0
          have := congrArg (fun p => p.coeff 1) h0
          simp at this
        · exact (natDegree_sub_le _ _).trans (by simp)
        · rw [mul_sub, map_sub, map_mul, map_mul, aeval_C, aeval_X, Matrix.sub_mulVec]
          have : (algebraMap K (Matrix ι ι K)) c = c • (1 : Matrix ι ι K) := Algebra.algebraMap_eq_smul_one c
          rw [this]
          simp only [← hΦ]
          rw [show Φ * (c • (1 : Matrix ι ι K)) = c • Φ by rw [Matrix.mul_smul, Matrix.mul_one]]
          rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
          rw [← hy1def, ← hy2def, ← hcy, sub_self]
      obtain ⟨f1, hf1, hf1'⟩ := Submodule.exists_le_ker_of_notMem hn1
      obtain ⟨f2, hf2, hf2'⟩ := Submodule.exists_le_ker_of_notMem hn2
      obtain ⟨ℓ₁, hℓ₁⟩ := exists_dot_of_linear f1
      obtain ⟨ℓ₂, hℓ₂⟩ := exists_dot_of_linear f2
      have e1 : ℓ₁ ⬝ᵥ y2 = 0 := by
        rw [← hℓ₁]; exact hf1' (Submodule.mem_span_singleton_self y2)
      have e2 : ℓ₂ ⬝ᵥ y1 = 0 := by
        rw [← hℓ₂]; exact hf2' (Submodule.mem_span_singleton_self y1)
      have n1 : ℓ₁ ⬝ᵥ y1 ≠ 0 := by rw [← hℓ₁]; exact hf1
      have n2 : ℓ₂ ⬝ᵥ y2 ≠ 0 := by rw [← hℓ₂]; exact hf2
      have hr1 : ℓ₁ ᵥ* Φ ≠ 0 := by
        intro h0
        apply n1
        rw [hy1def, ← hrow, h0, zero_dotProduct]
      have hr2 : ℓ₂ ᵥ* Φ ≠ 0 := by
        intro h0
        apply n2
        rw [hy2def, ← hrow, h0, zero_dotProduct]
      have hr3 : (ℓ₁ + ℓ₂) ᵥ* Φ ≠ 0 := by
        intro h0
        apply n1
        have : (ℓ₁ + ℓ₂) ⬝ᵥ y1 = 0 := by rw [hy1def, ← hrow, h0, zero_dotProduct]
        rw [add_dotProduct, e2, add_zero] at this
        exact this
      have h1 := hcon ℓ₁ hr1
      have h2 := hcon ℓ₂ hr2
      have h3 := hcon (ℓ₁ + ℓ₂) hr3
      rw [hΓadd, h1, h2] at h3
      apply hu0
      have : u + u = u + 0 := by rw [add_zero]; exact h3
      simpa using add_left_cancel this
  obtain ⟨ℓ, hℓ, hΓℓ⟩ := hex
  set s' := M - pertN M Φ u ℓ with hs'
  have hmin : minpoly K s' = φ ^ a := by
    have hint : IsIntegral K s' := Algebra.IsIntegral.isIntegral _
    have hd : minpoly K s' ∣ φ ^ a := minpoly.dvd K s' (hs1 ℓ)
    obtain ⟨i, hi, hass⟩ := (dvd_prime_pow hprime a).1 hd
    by_cases hia : i = a
    · subst hia
      exact eq_of_monic_of_associated (minpoly.monic hint) (hφm.pow _) hass
    · exfalso
      have hlt : i ≤ a - 1 := by omega
      have : minpoly K s' ∣ φ ^ (a - 1) := hass.dvd.trans (pow_dvd_pow φ hlt)
      have h0 : aeval s' (φ ^ (a - 1)) = 0 := by
        obtain ⟨t, ht⟩ := this
        rw [ht, map_mul, minpoly.aeval K s', zero_mul]
      apply hΓℓ
      have := hs2 ℓ
      rw [h0, Matrix.zero_mulVec] at this
      exact (sub_eq_zero.1 this.symm).symm
  have hseq : (1 - vecMulVec u (ℓ ᵥ* Φ)) * M = s' := by
    rw [hs', Matrix.sub_mul, Matrix.one_mul, Matrix.vecMulVec_mul]; rfl
  refine ⟨u, ℓ ᵥ* Φ, hu0, hℓ, ?_, ?_⟩
  · rw [hrow, hΦu, dotProduct_zero]
  · rw [hseq]
    refine ⟨?_, hmin⟩
    have hd := Matrix.minpoly_dvd_charpoly s'
    rw [hmin] at hd
    exact eq_of_monic_of_dvd_of_natDegree_le (hφm.pow a) (Matrix.charpoly_monic _) hd
      (by rw [Matrix.charpoly_natDegree_eq_dim, ← hM.natDegree_eq])

end CFSG.LeanEval.Ore.GLCore
