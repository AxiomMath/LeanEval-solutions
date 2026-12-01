module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GlobalZAllPrimes
public import LeanEval.DirichletWeyl.WeylBoundDraft.TotientLoss

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.ZeroFrequency

open Complex CompleteCharacterSumFourier CompleteCharacterSumH CompleteCharacterSumTrivial
  CompleteCharacterSumPrimitive RamanujanPrimeSquare GlobalZAllPrimes LocalZProduct

/-- Nonprincipal multiplicative Fourier modes vanish at a literal zero frequency. -/
theorem Hhat_third_zero {q : ℕ} [NeZero q] (ψ χ : DirichletCharacter ℂ q) (hψ : ψ ≠ 1)
    (m1 m2 : ZMod q) (r : ℕ) : Hhat ψ χ m1 m2 0 r = 0 := by
  simp only [Hhat,multiplicativeFourier,zero_mul,← Finset.mul_sum,
    MulChar.sum_eq_zero_of_ne_one (inv_ne_one.mpr hψ),mul_zero]

/-- Symmetry covers all three zero patterns, including their intersections. -/
theorem Hhat_zero_frequency {q : ℕ} [NeZero q] (ψ χ : DirichletCharacter ℂ q)
    (hψ : ψ ≠ 1) (hχ : χ.IsPrimitive) (m1 m2 m3 : ZMod q) (r : ℕ)
    (hm : m1 = 0 ∨ m2 = 0 ∨ m3 = 0) : Hhat ψ χ m1 m2 m3 r = 0 := by
  rcases hm with rfl | rfl | rfl
  · rw [CompleteCharacterSumPrimitive.Hhat_swap12,
      Hhat_swap23 ψ χ⁻¹ (by simpa only [DirichletCharacter.isPrimitive_def,DirichletCharacter.conductor_inv] using hχ)]
    exact Hhat_third_zero ψ χ⁻¹ hψ _ _ _
  · rw [Hhat_swap23 ψ χ hχ]
    exact Hhat_third_zero ψ χ hψ _ _ _
  · exact Hhat_third_zero ψ χ hψ _ _ _

/-- The prime Ramanujan bound in arbitrary natural coordinates. -/
theorem norm_ramanujan_prime (p n : ℕ) [Fact p.Prime] :
    ‖ramanujan (n : ZMod p)‖ ≤ (Nat.gcd n p : ℝ) := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  by_cases hn : p ∣ n
  · rw [(ZMod.natCast_eq_zero_iff n p).mpr hn,prime_value,ite_eq_left rfl,
      Nat.gcd_eq_right hn]
    have he : (p : ℂ)-1 = (((p : ℝ)-1 : ℝ) : ℂ) := by push_cast; rfl
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    linarith
  · rw [prime_value,ite_eq_right ((ZMod.natCast_eq_zero_iff n p).not.mpr hn)]
    norm_num
    exact_mod_cast (Nat.gcd_pos_of_pos_right n (Fact.out : p.Prime).pos)

/-- The prime-square Ramanujan bound includes zero and every valuation stratum. -/
theorem norm_ramanujan_square (p n : ℕ) [Fact p.Prime] :
    ‖ramanujan (n : ZMod (p^2))‖ ≤ (Nat.gcd n (p^2) : ℝ) := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  by_cases hn : p^2 ∣ n
  · rw [(ZMod.natCast_eq_zero_iff n (p^2)).mpr hn,square_value,ite_eq_left rfl,
      Nat.gcd_eq_right hn]
    have he : (p : ℂ)^2-p = (((p : ℝ)^2-p : ℝ) : ℂ) := by push_cast; rfl
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by nlinarith)]
    push_cast
    nlinarith
  · rw [square_value,ite_eq_right ((ZMod.natCast_eq_zero_iff n (p^2)).not.mpr hn)]
    by_cases hpN : p ∣ n
    · rw [ite_eq_left ((CompleteCharacterSumIntermediate.reduction_natCast_eq_zero_iff n).mpr hpN),norm_neg,Complex.norm_natCast]
      exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_right n (pow_pos (Fact.out : p.Prime).pos _))
        (Nat.dvd_gcd hpN (dvd_pow_self p (by norm_num : 2 ≠ 0)))
    · rw [ite_eq_right ((CompleteCharacterSumIntermediate.reduction_natCast_eq_zero_iff n).not.mpr hpN),norm_zero]
      positivity

/-- Both signs of every integer have the same Ramanujan norm. -/
theorem norm_ramanujan_int {q : ℕ} [NeZero q] (m : ℤ) :
    ‖ramanujan (m : ZMod q)‖ = ‖ramanujan (m.natAbs : ZMod q)‖ := by
  cases m with
  | ofNat n => simp
  | negSucc n =>
    simp only [Int.cast_negSucc,Int.natAbs_negSucc,Nat.cast_succ]
    rw [ramanujan_neg]

theorem norm_ramanujan_prime_at_level {Q p : ℕ} [NeZero Q] [Fact p.Prime]
    (hQ : Q = p) (n : ℕ) : ‖ramanujan (n : ZMod Q)‖ ≤ (Nat.gcd n Q : ℝ) := by
  subst Q
  exact norm_ramanujan_prime p n

theorem norm_ramanujan_primePower (p k : ℕ) [Fact p.Prime] (hk : k = 1 ∨ k = 2) (m : ℤ) :
    ‖ramanujan (m : ZMod (p^k))‖ ≤ (Nat.gcd m.natAbs (p^k) : ℝ) := by
  rcases hk with rfl | rfl
  · rw [norm_ramanujan_int]
    exact norm_ramanujan_prime_at_level (pow_one p) m.natAbs
  · rw [norm_ramanujan_int]
    exact norm_ramanujan_square p m.natAbs

/-- At zero frequency the principal local correction term is exactly zero. -/
theorem norm_Hhat_principal_primePower (p k : ℕ) [Fact p.Prime] (hk : k = 1 ∨ k = 2)
    (χ : DirichletCharacter ℂ (p^k)) (hχ : χ.IsPrimitive) (m1 m2 m3 : ℤ) (r : ℕ)
    (hm : m1*m2*m3 = 0) :
    ‖Hhat 1 χ m1 m2 m3 r‖ ≤
      (Nat.gcd m1.natAbs (p^k) : ℝ) * Nat.gcd m2.natAbs (p^k) * Nat.gcd m3.natAbs (p^k) := by
  have hk0 : 0 < k := by rcases hk with rfl | rfl <;> norm_num
  have : Fact (1 < p^k) := ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt hk0.ne'⟩
  have hz : (m1 : ZMod (p^k)) * m2 * m3 = 0 := by
    rw [← Int.cast_mul,← Int.cast_mul,hm,Int.cast_zero]
  rw [Hhat_trivial_primePower hk0 χ hχ,hz,MulChar.map_zero,mul_zero,add_zero]
  simp only [norm_mul]
  calc
    _ ≤ 1 * (Nat.gcd m1.natAbs (p^k) : ℝ) * Nat.gcd m2.natAbs (p^k) * Nat.gcd m3.natAbs (p^k) := by
      gcongr
      · exact DirichletCharacter.norm_le_one _ _
      · exact norm_ramanujan_primePower p k hk m1
      · exact norm_ramanujan_primePower p k hk m2
      · exact norm_ramanujan_primePower p k hk m3
    _ = _ := by ring

/-- Gcd distributes over a finite family of pairwise coprime moduli. -/
theorem gcd_prod {ι : Type*} (S : Finset ι) (Q : ι → ℕ)
    (hQ : Pairwise (Function.onFun Nat.Coprime Q)) (n : ℕ) :
    Nat.gcd n (∏ i ∈ S, Q i) = ∏ i ∈ S, Nat.gcd n (Q i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hc : (Q i).Coprime (∏ j ∈ S, Q j) := Nat.Coprime.prod_right fun j hj =>
      hQ (fun he => hi (he ▸ hj))
    rw [Finset.prod_insert hi,Nat.Coprime.gcd_mul n hc,ih,Finset.prod_insert hi]

/-- Exact gcd product on the canonical prime-power CRT family, including q=1. -/
theorem prod_gcd_level {q : ℕ} [NeZero q] (n : ℕ) :
    (∏ p : Factor q, Nat.gcd n (level p)) = Nat.gcd n q := by
  rw [← gcd_prod Finset.univ level level_pairwise,← level_product]

theorem Hhat_prime_factors_int {q : ℕ} [NeZero q] (ψ χ : DirichletCharacter ℂ q)
    (m1 m2 m3 : ℤ) (r : ℕ) :
    Hhat ψ χ m1 m2 m3 r = globalPhase ψ *
      ∏ p : Factor q, Hhat (localFamily ψ p) (localFamily χ p) m1 m2 m3 r := by
  simpa only [map_intCast,Pi.intCast_apply,localFamily,globalPhase] using
    Hhat_crt primeCRT level_product level_pairwise ψ χ m1 m2 m3 r

/-- The principal coefficient has the exact product-gcd bound at every zero pattern. -/
theorem norm_Hhat_principal {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (m1 m2 m3 : ℤ) (r : ℕ)
    (hm : m1*m2*m3 = 0) :
    ‖Hhat 1 χ m1 m2 m3 r‖ ≤
      (Nat.gcd m1.natAbs q : ℝ) * Nat.gcd m2.natAbs q * Nat.gcd m3.natAbs q := by
  rw [Hhat_prime_factors_int,norm_mul,norm_globalPhase,one_mul,norm_prod]
  simp only [localFamily,localChar_one]
  have hlocal (p : Factor q) := norm_Hhat_principal_primePower p.val (q.factorization p.val)
    (factor_exponent hq p) (localFamily χ p) (localFamily_primitive χ hχ p) m1 m2 m3 r hm
  calc
    _ ≤ ∏ p : Factor q,
        ((Nat.gcd m1.natAbs (level p) : ℝ) * Nat.gcd m2.natAbs (level p) * Nat.gcd m3.natAbs (level p)) := by
      apply Finset.prod_le_prod₀ (fun p _ => norm_nonneg _)
      intro p _
      exact hlocal p
    _ = _ := by
      rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,← Nat.cast_prod,← Nat.cast_prod,← Nat.cast_prod,
        prod_gcd_level,prod_gcd_level,prod_gcd_level]

/-- All signs and all zero patterns yield the literal residue-zero disjunction. -/
theorem zero_pattern {q : ℕ} (m1 m2 m3 : ℤ) (hm : m1*m2*m3 = 0) :
    (m1 : ZMod q) = 0 ∨ (m2 : ZMod q) = 0 ∨ (m3 : ZMod q) = 0 := by
  rcases mul_eq_zero.mp hm with hm | hm
  · rcases mul_eq_zero.mp hm with hm | hm
    · exact Or.inl (by simp [hm])
    · exact Or.inr (Or.inl (by simp [hm]))
  · exact Or.inr (Or.inr (by simp [hm]))

/-- Exact zero-frequency Fourier inversion leaves only the principal coefficient. -/
theorem H_eq_principal {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (m1 m2 m3 : ℤ) (r : ℕ) (hm : m1*m2*m3 = 0) :
    H χ m1 m2 m3 r = (q.totient : ℂ)⁻¹ * Hhat 1 χ m1 m2 m3 r := by
  classical
  have he := Hhat_inversion χ m1 m2 m3 r 1
  simp only [Units.val_one,mul_one,map_one] at he
  rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ q)] at he
  · exact he
  · intro ψ _ hψ
    exact Hhat_zero_frequency ψ χ hψ hχ _ _ _ r (zero_pattern m1 m2 m3 hm)
  · simp

/-- The stronger exact reciprocal-totient estimate precedes the epsilon-loss bound. -/
theorem norm_H_le_totient {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (m1 m2 m3 : ℤ) (r : ℕ)
    (hm : m1*m2*m3 = 0) :
    ‖H χ m1 m2 m3 r‖ ≤ (q.totient : ℝ)⁻¹ *
      ((Nat.gcd m1.natAbs q : ℝ) * Nat.gcd m2.natAbs q * Nat.gcd m3.natAbs q) := by
  rw [H_eq_principal χ hχ m1 m2 m3 r hm,norm_mul,norm_inv,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_Hhat_principal hq χ hχ m1 m2 m3 r hm) (by positivity)

/-- Annals (6.8), uniform in the modulus, character, complement, signs and zero pattern. -/
theorem exists_H_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ (m1 m2 m3 : ℤ) (r : ℕ),
      m1*m2*m3 = 0 → ‖H χ m1 m2 m3 r‖ ≤
        C*(q : ℝ)^(ε-1)*(Nat.gcd m1.natAbs q : ℝ)*Nat.gcd m2.natAbs q*Nat.gcd m3.natAbs q := by
  obtain ⟨C,hC,hb⟩ := TotientLoss.exists_reciprocal_totient_bound ε hε
  refine ⟨C,hC,?_⟩
  intro q _ hq χ hχ m1 m2 m3 r hm
  have h := (norm_H_le_totient hq χ hχ m1 m2 m3 r hm).trans
    (mul_le_mul_of_nonneg_right (hb q (NeZero.ne q)) (by positivity))
  simpa only [mul_assoc] using h

/-- The support indicator in (5.3) gives the exact cq normalization on zero modes. -/
theorem norm_completeSum_mul_le_H {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (m1 m2 m3 : ℤ)
    (hm : m1*m2*m3 = 0) :
    ((q*r : ℕ) : ℝ) * (q : ℝ) * ‖CompleteCharacterSum.completeSum χ (m1 : ZMod (q*r)) m2 m3‖ ≤
      ‖H χ m1 m2 m3 r‖ := by
  have he := indicator_H_int_eq_completeSum (r := r) χ hχ m1 m2 m3
  have hz : -m1*m2*m3 = 0 := by rw [show -m1*m2*m3 = -(m1*m2*m3) by ring,hm,neg_zero]
  rw [hz,Int.cast_zero,AddChar.map_zero_eq_one,mul_one] at he
  have hneg : ‖χ (-1)‖ = 1 := by
    simpa only [Units.val_neg,Units.val_one] using DirichletCharacter.unit_norm_eq_one χ (-1 : (ZMod q)ˣ)
  have hn := congrArg norm he
  simp only [norm_mul,Complex.norm_natCast,hneg,mul_one] at hn
  rw [← hn]
  split_ifs <;> simp

/-- Exact loss of one modulus power in passing from H to the normalized complete sum G. -/
theorem completeSum_bound_of_H {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (m1 m2 m3 : ℤ)
    (hm : m1*m2*m3 = 0) (C ε : ℝ)
    (hH : ‖H χ m1 m2 m3 r‖ ≤
      C*(q : ℝ)^(ε-1)*(Nat.gcd m1.natAbs q : ℝ)*Nat.gcd m2.natAbs q*Nat.gcd m3.natAbs q) :
    ‖CompleteCharacterSum.completeSum χ (m1 : ZMod (q*r)) m2 m3‖ ≤
      C*(q : ℝ)^(ε-2)/((q*r : ℕ) : ℝ)*(Nat.gcd m1.natAbs q : ℝ)*Nat.gcd m2.natAbs q*Nat.gcd m3.natAbs q := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hc : (0 : ℝ) < ((q*r : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (NeZero.pos q) (NeZero.pos r)
  have hh := (norm_completeSum_mul_le_H χ hχ m1 m2 m3 hm).trans hH
  have hd := (le_div_iff₀ (mul_pos hc hq)).mpr
    (show ‖CompleteCharacterSum.completeSum χ (m1 : ZMod (q*r)) m2 m3‖ *
      (((q*r : ℕ) : ℝ) * (q : ℝ)) ≤ _ by simpa only [mul_comm,mul_left_comm,mul_assoc] using hh)
  refine hd.trans_eq ?_
  rw [show ε-1 = (ε-2)+1 by ring,Real.rpow_add hq,Real.rpow_one]
  field_simp

/-- Annals (6.9), including signed frequencies, every zero pattern, and modulus one. -/
theorem exists_completeSum_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q r : ℕ) [NeZero q] [NeZero r], q.IsCubeFree' →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ (m1 m2 m3 : ℤ),
      m1*m2*m3 = 0 → ‖CompleteCharacterSum.completeSum χ (m1 : ZMod (q*r)) m2 m3‖ ≤
        C*(q : ℝ)^(ε-2)/((q*r : ℕ) : ℝ)*(Nat.gcd m1.natAbs q : ℝ)*Nat.gcd m2.natAbs q*Nat.gcd m3.natAbs q := by
  obtain ⟨C,hC,hb⟩ := exists_H_bound ε hε
  refine ⟨C,hC,?_⟩
  intro q r _ _ hq χ hχ m1 m2 m3 hm
  exact completeSum_bound_of_H χ hχ m1 m2 m3 hm C ε (hb q hq χ hχ m1 m2 m3 r hm)

/-- At modulus one the genuine H sum is the single term one, for all frequencies and r. -/
theorem H_modulus_one (χ : DirichletCharacter ℂ 1) (m1 m2 m3 : ℤ) (r : ℕ) :
    H χ m1 m2 m3 r = 1 := by
  have hχ (ψ : DirichletCharacter ℂ 1) (x : ZMod 1) : ψ x = 1 := by
    rw [Subsingleton.elim x 1,map_one]
  simp only [H,hχ,one_mul,mul_one]
  have hz (x : ZMod 1) : ZMod.stdAddChar x = (1 : ℂ) := by
    rw [Subsingleton.elim x 0,AddChar.map_zero_eq_one]
  simp only [hz,Finset.sum_const,Finset.card_univ,ZMod.card,one_smul]

end DirichletWeylBound.ZeroFrequency
