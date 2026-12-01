module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompleteCharacterSumCRT
public import LeanEval.DirichletWeyl.WeylBoundDraft.LocalZAllCharacters

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.GlobalZFinite

open Complex CharacterCRT CompleteCharacterSumFourier CompleteCharacterSumCRT LocalZ

/-- The complementary auxiliary character, with the inverse in the fourth variable. -/
def crossTwist {q : ℕ} (ψ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ)
    (i : Fin 4) (n : ℕ) : ℂ :=
  if i = 3 then ψ (↑((u ^ n)⁻¹) : ZMod q) else ψ (↑(u ^ n) : ZMod q)

@[simp] theorem crossTwist_zero {q : ℕ} (ψ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ)
    (i : Fin 4) : crossTwist ψ u i 0 = 1 := by
  simp [crossTwist]

@[simp] theorem norm_crossTwist {q : ℕ} (ψ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ)
    (i : Fin 4) (n : ℕ) : ‖crossTwist ψ u i n‖ = 1 := by
  unfold crossTwist
  split <;> exact DirichletCharacter.unit_norm_eq_one _ _

/-- The exact unit phase for four prime exponents. -/
def exponentPhase {q : ℕ} (ψ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) (a : Index) : ℂ :=
  ψ (↑(u ^ a.1.1 * u ^ a.1.2 * u ^ a.2.1 * (u ^ a.2.2)⁻¹) : ZMod q)

theorem exponentPhase_eq {q : ℕ} (ψ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) (a : Index) :
    exponentPhase ψ u a = crossTwist ψ u 0 a.1.1 * crossTwist ψ u 1 a.1.2 *
      crossTwist ψ u 2 a.2.1 * crossTwist ψ u 3 a.2.2 := by
  simp [exponentPhase, crossTwist, map_mul]

theorem weight_crossTwist {q : ℕ} (p : ℕ) (ψ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ)
    (s : Fin 4 → ℂ) (a : Index) :
    weight p (crossTwist ψ u) s a = exponentPhase ψ u a * weight p (fun _ _ => 1) s a := by
  rw [exponentPhase_eq]
  unfold weight factor
  ring

/-- The positive integer determined by two distinct-prime exponents. -/
def parameter (p l a b : ℕ) : ℕ := p ^ a * l ^ b

theorem parameter_pos {p l : ℕ} (hp : 0 < p) (hl : 0 < l) (a b : ℕ) :
    0 < parameter p l a b := Nat.mul_pos (pow_pos hp _) (pow_pos hl _)

/-- The exact gcd restriction in Annals5.16, expressed in the two-prime exponent tuples. -/
theorem allowed_pair_iff {p l : ℕ} (hp : p.Prime) (hl : l.Prime) (h : p.Coprime l)
    (a b : Index) :
    (Allowed a ∧ Allowed b) ↔ (parameter p l a.1.1 b.1.1).Coprime (parameter p l a.2.2 b.2.2) := by
  rw [allowed_iff_coprime hp, allowed_iff_coprime hl]
  simp only [parameter, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨⟨ha, h.symm.pow _ _⟩, h.pow _ _, hb⟩
  · rintro ⟨⟨ha, _⟩, _, hb⟩
    exact ⟨ha, hb⟩

theorem parameter_cpow (p l a b : ℕ) (s : ℂ) :
    (parameter p l a b : ℂ) ^ (-s) = (p : ℂ) ^ (-(a : ℂ)*s) * (l : ℂ) ^ (-(b : ℂ)*s) := by
  have hm := Complex.mul_cpow_ofReal_nonneg (show (0 : ℝ) ≤ p ^ a by positivity)
    (show (0 : ℝ) ≤ l ^ b by positivity) (-s)
  push_cast at hm
  simpa only [parameter, Nat.cast_mul, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul,
    mul_neg, neg_mul] using hm

variable {p l : ℕ} [NeZero p] [NeZero l]

/-- Genuine global coefficient, with both primes retained in every parameter. -/
def coefficient (k j : ℕ) (ψ χ : DirichletCharacter ℂ (p^k*l^j)) (a b : Index) : ℂ :=
  Hhat ψ χ (parameter p l a.1.1 b.1.1) (parameter p l a.1.2 b.1.2)
    (parameter p l a.2.1 b.2.1) (parameter p l a.2.2 b.2.2)

/-- The actual two-prime bad-part Dirichlet summand, in exponent coordinates. -/
def term (k j : ℕ) (ψ χ : DirichletCharacter ℂ (p^k*l^j)) (s : Fin 4 → ℂ)
    (v : Index × Index) : ℂ :=
  if Allowed v.1 ∧ Allowed v.2 then coefficient k j ψ χ v.1 v.2 *
    (weight p (fun _ _ => 1) s v.1 * weight l (fun _ _ => 1) s v.2) else 0

/-- Annals5.16 for a conductor supported on these two primes, indexed by their exponent tuples. -/
def series (k j : ℕ) (ψ χ : DirichletCharacter ℂ (p^k*l^j)) (s : Fin 4 → ℂ) : ℂ :=
  ∑' v, term k j ψ χ s v

/-- Remove all powers of a coprime prime from four arbitrary prime-power base parameters. -/
theorem Hhat_cross_powers {q : ℕ} [NeZero q] (ψ χ : DirichletCharacter ℂ q)
    (p l : ℕ) (h : l.Coprime q) (a b : Index) :
    Hhat ψ χ (parameter p l a.1.1 b.1.1) (parameter p l a.1.2 b.1.2)
      (parameter p l a.2.1 b.2.1) (parameter p l a.2.2 b.2.2) =
      exponentPhase ψ (ZMod.unitOfCoprime l h) b *
        Hhat ψ χ (p^a.1.1) (p^a.1.2) (p^a.2.1) (p^a.2.2) := by
  let u := ZMod.unitOfCoprime l h
  have hh := Hhat_rescale ψ χ (p^a.1.1) (p^a.1.2) (p^a.2.1)
    (p^a.2.2) (p^a.2.2*l^b.2.2) (u^b.1.1) (u^b.1.2) (u^b.2.1) (u^b.2.2)
    (by simp only [u, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Nat.cast_mul, Nat.cast_pow])
  simpa only [u, exponentPhase, parameter, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime,
    Nat.cast_mul, Nat.cast_pow] using hh

abbrev leftChar (h : p.Coprime l) (k j : ℕ) (ψ : DirichletCharacter ℂ (p^k*l^j)) :=
  leftFactor (ZMod.chineseRemainder (h.pow k j)) ψ

abbrev rightChar (h : p.Coprime l) (k j : ℕ) (ψ : DirichletCharacter ℂ (p^k*l^j)) :=
  rightFactor (ZMod.chineseRemainder (h.pow k j)) ψ

/-- The local p-series is twisted by the complementary auxiliary character modulo l^j. -/
def leftTwist (h : p.Coprime l) (k j : ℕ) (ψ : DirichletCharacter ℂ (p^k*l^j)) :=
  crossTwist (rightChar h k j ψ) (ZMod.unitOfCoprime p (h.pow_right j))

/-- The local l-series is twisted by the complementary auxiliary character modulo p^k. -/
def rightTwist (h : p.Coprime l) (k j : ℕ) (ψ : DirichletCharacter ℂ (p^k*l^j)) :=
  crossTwist (leftChar h k j ψ) (ZMod.unitOfCoprime l (h.symm.pow_right k))

/-- Exact coefficient factorization, including the fixed CRT phase and both cross-prime phases. -/
theorem coefficient_factorization (h : p.Coprime l) (k j : ℕ)
    (ψ χ : DirichletCharacter ℂ (p^k*l^j)) (a b : Index) :
    coefficient k j ψ χ a b = crtPhase (h.pow k j) ψ *
      (exponentPhase (rightChar h k j ψ) (ZMod.unitOfCoprime p (h.pow_right j)) a *
        Hhat (leftChar h k j ψ) (leftChar h k j χ) (p^a.1.1) (p^a.1.2) (p^a.2.1) (p^a.2.2)) *
      (exponentPhase (leftChar h k j ψ) (ZMod.unitOfCoprime l (h.symm.pow_right k)) b *
        Hhat (rightChar h k j ψ) (rightChar h k j χ) (l^b.1.1) (l^b.1.2) (l^b.2.1) (l^b.2.2)) := by
  have hc := Hhat_crt (h.pow k j) ψ χ (parameter p l a.1.1 b.1.1)
    (parameter p l a.1.2 b.1.2) (parameter p l a.2.1 b.2.1) (parameter p l a.2.2 b.2.2)
  simp only [map_natCast, Prod.fst_natCast, Prod.snd_natCast] at hc
  rw [coefficient, hc, Hhat_cross_powers _ _ p l (h.symm.pow_right k) a b]
  have he (x y : ℕ) : parameter p l x y = parameter l p y x := Nat.mul_comm _ _
  rw [he a.1.1 b.1.1, he a.1.2 b.1.2, he a.2.1 b.2.1, he a.2.2 b.2.2,
    Hhat_cross_powers _ _ l p (h.pow_right j) b a]
  ring

/-- The actual global Dirichlet term is the product of the actual twisted local terms. -/
theorem term_factorization (h : p.Coprime l) (k j : ℕ)
    (ψ χ : DirichletCharacter ℂ (p^k*l^j)) (s : Fin 4 → ℂ) (v : Index × Index) :
    term k j ψ χ s v = crtPhase (h.pow k j) ψ *
      LocalZ.term k (leftChar h k j ψ) (leftChar h k j χ) (leftTwist h k j ψ) s v.1 *
      LocalZ.term j (rightChar h k j ψ) (rightChar h k j χ) (rightTwist h k j ψ) s v.2 := by
  by_cases ha : Allowed v.1 <;> by_cases hb : Allowed v.2
  · simp only [term, LocalZ.term, ha, hb, and_self, ite_true]
    rw [coefficient_factorization h k j ψ χ]
    simp only [leftTwist, rightTwist, weight_crossTwist]
    ring
  all_goals simp [term, LocalZ.term, ha, hb]

/-- Recombining the prime weights gives the literal four-variable Dirichlet weight. -/
theorem weight_product_eq (p l : ℕ) (s : Fin 4 → ℂ) (a b : Index) :
    weight p (fun _ _ => 1) s a * weight l (fun _ _ => 1) s b =
      (parameter p l a.1.1 b.1.1 : ℂ)^(-s 0) * (parameter p l a.1.2 b.1.2 : ℂ)^(-s 1) *
      (parameter p l a.2.1 b.2.1 : ℂ)^(-s 2) * (parameter p l a.2.2 b.2.2 : ℂ)^(-s 3) := by
  simp only [parameter_cpow, weight, factor, one_mul]
  ring

/-- This term has precisely the Hhat coefficient, gcd restriction and weights of Annals5.16. -/
theorem term_eq_dirichlet (hp : p.Prime) (hl : l.Prime) (h : p.Coprime l) (k j : ℕ)
    (ψ χ : DirichletCharacter ℂ (p^k*l^j)) (s : Fin 4 → ℂ) (v : Index × Index) :
    term k j ψ χ s v =
      if (parameter p l v.1.1.1 v.2.1.1).Coprime (parameter p l v.1.2.2 v.2.2.2) then
        Hhat ψ χ (parameter p l v.1.1.1 v.2.1.1) (parameter p l v.1.1.2 v.2.1.2)
          (parameter p l v.1.2.1 v.2.2.1) (parameter p l v.1.2.2 v.2.2.2) *
          ((parameter p l v.1.1.1 v.2.1.1 : ℂ)^(-s 0) * (parameter p l v.1.1.2 v.2.1.2 : ℂ)^(-s 1) *
          (parameter p l v.1.2.1 v.2.2.1 : ℂ)^(-s 2) * (parameter p l v.1.2.2 v.2.2.2 : ℂ)^(-s 3))
      else 0 := by
  simp only [term, coefficient, allowed_pair_iff hp hl h, weight_product_eq]

/-- Absolute convergence of the global term follows from that of the actual local terms. -/
theorem summable_norm_term_of_local (h : p.Coprime l) (k j : ℕ)
    (ψ χ : DirichletCharacter ℂ (p^k*l^j)) (s : Fin 4 → ℂ)
    (hp : Summable (fun a => ‖LocalZ.term k (leftChar h k j ψ) (leftChar h k j χ) (leftTwist h k j ψ) s a‖))
    (hl : Summable (fun b => ‖LocalZ.term j (rightChar h k j ψ) (rightChar h k j χ) (rightTwist h k j ψ) s b‖)) :
    Summable (fun v => ‖term k j ψ χ s v‖) := by
  simpa only [term_factorization h, norm_mul, norm_crtPhase, one_mul] using hp.mul_norm hl

/-- The exact two-prime Euler product, justified by absolute convergence. -/
theorem series_eq_of_summable (h : p.Coprime l) (k j : ℕ)
    (ψ χ : DirichletCharacter ℂ (p^k*l^j)) (s : Fin 4 → ℂ)
    (hp : Summable (fun a => ‖LocalZ.term k (leftChar h k j ψ) (leftChar h k j χ) (leftTwist h k j ψ) s a‖))
    (hl : Summable (fun b => ‖LocalZ.term j (rightChar h k j ψ) (rightChar h k j χ) (rightTwist h k j ψ) s b‖)) :
    series k j ψ χ s = crtPhase (h.pow k j) ψ *
      LocalZ.series k (leftChar h k j ψ) (leftChar h k j χ) (leftTwist h k j ψ) s *
      LocalZ.series j (rightChar h k j ψ) (rightChar h k j χ) (rightTwist h k j ψ) s := by
  simp only [series, term_factorization h, mul_assoc, tsum_mul_left]
  rw [← tsum_mul_tsum_of_summable_norm hp hl]
  rfl

/-- In the cube-free range every auxiliary character gives a convergent global series. -/
theorem summable_norm_term [Fact p.Prime] [Fact l.Prime] (h : p.Coprime l)
    (k j : ℕ) (hk : k = 1 ∨ k = 2) (hj : j = 1 ∨ j = 2)
    (ψ χ : DirichletCharacter ℂ (p^k*l^j)) (hχ : χ.IsPrimitive)
    (s : Fin 4 → ℂ) (hs : ∀ i, 1/2 < (s i).re) :
    Summable (fun v => ‖term k j ψ χ s v‖) := by
  obtain ⟨hχp, hχl⟩ := factors_isPrimitive (h.pow k j) χ hχ
  apply summable_norm_term_of_local h k j ψ χ s
  · exact LocalZAllCharacters.summable_norm_term k hk _ _ hχp _
      (by intro i; exact crossTwist_zero _ _ i)
      (by intro i n; exact (norm_crossTwist _ _ i n).le) s hs
  · exact LocalZAllCharacters.summable_norm_term j hj _ _ hχl _
      (by intro i; exact crossTwist_zero _ _ i)
      (by intro i n; exact (norm_crossTwist _ _ i n).le) s hs

/-- The genuine two-prime Euler identity throughout Re(s_i)>1/2, with no convergence hypotheses. -/
theorem series_eq [Fact p.Prime] [Fact l.Prime] (h : p.Coprime l)
    (k j : ℕ) (hk : k = 1 ∨ k = 2) (hj : j = 1 ∨ j = 2)
    (ψ χ : DirichletCharacter ℂ (p^k*l^j)) (hχ : χ.IsPrimitive)
    (s : Fin 4 → ℂ) (hs : ∀ i, 1/2 < (s i).re) :
    series k j ψ χ s = crtPhase (h.pow k j) ψ *
      LocalZ.series k (leftChar h k j ψ) (leftChar h k j χ) (leftTwist h k j ψ) s *
      LocalZ.series j (rightChar h k j ψ) (rightChar h k j χ) (rightTwist h k j ψ) s := by
  obtain ⟨hχp, hχl⟩ := factors_isPrimitive (h.pow k j) χ hχ
  apply series_eq_of_summable h k j ψ χ s
  · exact LocalZAllCharacters.summable_norm_term k hk _ _ hχp _
      (by intro i; exact crossTwist_zero _ _ i)
      (by intro i n; exact (norm_crossTwist _ _ i n).le) s hs
  · exact LocalZAllCharacters.summable_norm_term j hj _ _ hχl _
      (by intro i; exact crossTwist_zero _ _ i)
      (by intro i n; exact (norm_crossTwist _ _ i n).le) s hs

/-- Positive integers whose only possible prime divisors are p and l. -/
def Supported (p l n : ℕ) : Prop :=
  n ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ n → r = p ∨ r = l

omit [NeZero p] [NeZero l] in
theorem parameter_supported (hp : p.Prime) (hl : l.Prime) (a b : ℕ) :
    Supported p l (parameter p l a b) := by
  refine ⟨(parameter_pos hp.pos hl.pos a b).ne', ?_⟩
  intro r hr hd
  rcases hr.dvd_mul.mp hd with hd | hd
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hd))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr hl).mp (hr.dvd_of_dvd_pow hd))

omit [NeZero p] [NeZero l] in
theorem primes_ne (hp : p.Prime) (h : p.Coprime l) : p ≠ l := by
  intro he
  subst l
  exact hp.ne_one (by simpa only [Nat.coprime_self] using h)

omit [NeZero p] [NeZero l] in
/-- The exponents are recovered canonically from the natural integer. -/
theorem parameter_factorization (hp : p.Prime) (hl : l.Prime) (h : p.Coprime l) (a b : ℕ) :
    (parameter p l a b).factorization p = a ∧ (parameter p l a b).factorization l = b := by
  have hn := primes_ne hp h
  simp [parameter, Nat.factorization_mul_of_coprime (h.pow a b), hp.factorization_pow,
    hl.factorization_pow, hn, Ne.symm hn]

omit [NeZero p] [NeZero l] in
/-- Every positive integer with this prime support has exactly these exponent coordinates. -/
theorem supported_eq_parameter (hp : p.Prime) (hl : l.Prime) (h : p.Coprime l)
    {n : ℕ} (hn : Supported p l n) : n = parameter p l (n.factorization p) (n.factorization l) := by
  apply Nat.factorization_inj hn.1 (parameter_pos hp.pos hl.pos _ _).ne'
  rw [parameter, Nat.factorization_mul_of_coprime (h.pow _ _), hp.factorization_pow, hl.factorization_pow]
  ext r
  have hne := primes_ne hp h
  by_cases hrp : r = p
  · subst r
    simp [hne]
  by_cases hrl : r = l
  · subst r
    simp [Ne.symm hne]
  have hz : n.factorization r = 0 := by
    by_cases hr : r.Prime
    · apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      exact (hn.2 r hr hd).elim hrp hrl
    · exact Nat.factorization_eq_zero_of_not_prime n hr
  simp [hrp, hrl, hz]

/-- A genuine bijection with the q-supported positive integers, for q supported on p and l. -/
def supportedEquiv (hp : p.Prime) (hl : l.Prime) (h : p.Coprime l) :
    (ℕ × ℕ) ≃ {n : ℕ // Supported p l n} where
  toFun a := ⟨parameter p l a.1 a.2, parameter_supported hp hl a.1 a.2⟩
  invFun n := (n.1.factorization p, n.1.factorization l)
  left_inv a := by
    apply Prod.ext
    · exact (parameter_factorization hp hl h a.1 a.2).1
    · exact (parameter_factorization hp hl h a.1 a.2).2
  right_inv n := by
    apply Subtype.ext
    exact (supported_eq_parameter hp hl h n.2).symm

/-- The complementary twists are completely multiplicative in prime powers. -/
theorem crossTwist_add {q : ℕ} (ψ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ)
    (i : Fin 4) (a b : ℕ) : crossTwist ψ u i (a+b) = crossTwist ψ u i a * crossTwist ψ u i b := by
  simp only [crossTwist]
  split <;> simp [pow_add, map_mul, mul_comm]

/-- The fixed phase disappears on taking the absolute value of the actual global series. -/
theorem norm_series_eq [Fact p.Prime] [Fact l.Prime] (h : p.Coprime l)
    (k j : ℕ) (hk : k = 1 ∨ k = 2) (hj : j = 1 ∨ j = 2)
    (ψ χ : DirichletCharacter ℂ (p^k*l^j)) (hχ : χ.IsPrimitive)
    (s : Fin 4 → ℂ) (hs : ∀ i, 1/2 < (s i).re) :
    ‖series k j ψ χ s‖ =
      ‖LocalZ.series k (leftChar h k j ψ) (leftChar h k j χ) (leftTwist h k j ψ) s‖ *
      ‖LocalZ.series j (rightChar h k j ψ) (rightChar h k j χ) (rightTwist h k j ψ) s‖ := by
  rw [series_eq h k j hk hj ψ χ hχ s hs, norm_mul, norm_mul, norm_crtPhase, one_mul]

open Filter Set
open scoped Topology

/-- The genuine global series is jointly holomorphic on the four-variable half-plane. -/
theorem differentiableAt_series [Fact p.Prime] [Fact l.Prime] (h : p.Coprime l)
    (k j : ℕ) (hk : k = 1 ∨ k = 2) (hj : j = 1 ∨ j = 2)
    (ψ χ : DirichletCharacter ℂ (p^k*l^j)) (hχ : χ.IsPrimitive)
    (s : Fin 4 → ℂ) (hs : ∀ i, 1/2 < (s i).re) :
    DifferentiableAt ℂ (series k j ψ χ) s := by
  obtain ⟨hχp, hχl⟩ := factors_isPrimitive (h.pow k j) χ hχ
  have hp := LocalZAllCharacters.differentiableAt_series k hk
    (leftChar h k j ψ) (leftChar h k j χ) hχp (leftTwist h k j ψ)
    (fun i => crossTwist_zero _ _ i) (fun i n => (norm_crossTwist _ _ i n).le) s hs
  have hl := LocalZAllCharacters.differentiableAt_series j hj
    (rightChar h k j ψ) (rightChar h k j χ) hχl (rightTwist h k j ψ)
    (fun i => crossTwist_zero _ _ i) (fun i n => (norm_crossTwist _ _ i n).le) s hs
  have hopen : IsOpen {z : Fin 4 → ℂ | ∀ i, 1/2 < (z i).re} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (by fun_prop))
  have he : series k j ψ χ =ᶠ[𝓝 s] (fun z => crtPhase (h.pow k j) ψ *
      LocalZ.series k (leftChar h k j ψ) (leftChar h k j χ) (leftTwist h k j ψ) z *
      LocalZ.series j (rightChar h k j ψ) (rightChar h k j χ) (rightTwist h k j ψ) z) := by
    filter_upwards [hopen.mem_nhds hs] with z hz
    exact series_eq h k j hk hj ψ χ hχ z hz
  exact ((hp.const_mul _).mul hl).congr_of_eventuallyEq he

omit [NeZero p] [NeZero l] in
/-- This is exactly support on the prime divisors of the full conductor, when both exponents are positive. -/
theorem supported_iff_modulus (hp : p.Prime) (hl : l.Prime) (k j : ℕ) (hk : k ≠ 0) (hj : j ≠ 0)
    (n : ℕ) : Supported p l n ↔ n ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ n → r ∣ p^k*l^j := by
  constructor
  · rintro ⟨hn, hs⟩
    refine ⟨hn, ?_⟩
    intro r hr hd
    rcases hs r hr hd with rfl | rfl
    · exact dvd_mul_of_dvd_left (dvd_pow_self _ hk) _
    · exact dvd_mul_of_dvd_right (dvd_pow_self _ hj) _
  · rintro ⟨hn, hs⟩
    refine ⟨hn, ?_⟩
    intro r hr hd
    rcases hr.dvd_mul.mp (hs r hr hd) with hp' | hl'
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hp'))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr hl).mp (hr.dvd_of_dvd_pow hl'))

abbrev SupportedIndex (p l : ℕ) :=
  ({n : ℕ // Supported p l n} × {n : ℕ // Supported p l n}) ×
    ({n : ℕ // Supported p l n} × {n : ℕ // Supported p l n})

/-- Simultaneous canonical prime exponent coordinates for all four summation variables. -/
def supportedTupleEquiv (hp : p.Prime) (hl : l.Prime) (h : p.Coprime l) :
    (Index × Index) ≃ SupportedIndex p l :=
  (Equiv.prodProdProdComm (ℕ×ℕ) (ℕ×ℕ) (ℕ×ℕ) (ℕ×ℕ)).trans
    ((Equiv.prodCongr (Equiv.prodProdProdComm ℕ ℕ ℕ ℕ) (Equiv.prodProdProdComm ℕ ℕ ℕ ℕ)).trans
      (Equiv.prodCongr (Equiv.prodCongr (supportedEquiv hp hl h) (supportedEquiv hp hl h))
        (Equiv.prodCongr (supportedEquiv hp hl h) (supportedEquiv hp hl h))))

/-- Literal natural-number summand of the bad-prime Dirichlet series. -/
def naturalTerm (k j : ℕ) (ψ χ : DirichletCharacter ℂ (p^k*l^j)) (s : Fin 4 → ℂ)
    (v : SupportedIndex p l) : ℂ :=
  if (v.1.1 : ℕ).Coprime (v.2.2 : ℕ) then
    Hhat ψ χ (v.1.1 : ℕ) (v.1.2 : ℕ) (v.2.1 : ℕ) (v.2.2 : ℕ) *
      (((v.1.1 : ℕ) : ℂ)^(-s 0) * ((v.1.2 : ℕ) : ℂ)^(-s 1) *
        ((v.2.1 : ℕ) : ℂ)^(-s 2) * ((v.2.2 : ℕ) : ℂ)^(-s 3))
  else 0

/-- The genuine bad-prime series, summed over positive integers with the prescribed prime support. -/
def naturalSeries (k j : ℕ) (ψ χ : DirichletCharacter ℂ (p^k*l^j)) (s : Fin 4 → ℂ) : ℂ :=
  ∑' v, naturalTerm k j ψ χ s v

theorem naturalTerm_equiv (hp : p.Prime) (hl : l.Prime) (h : p.Coprime l) (k j : ℕ)
    (ψ χ : DirichletCharacter ℂ (p^k*l^j)) (s : Fin 4 → ℂ) (v : Index × Index) :
    naturalTerm k j ψ χ s (supportedTupleEquiv hp hl h v) = term k j ψ χ s v := by
  rw [term_eq_dirichlet hp hl h]
  rfl

/-- Reindexing the literal series by its canonical prime exponent coordinates. -/
theorem naturalSeries_eq_series (hp : p.Prime) (hl : l.Prime) (h : p.Coprime l) (k j : ℕ)
    (ψ χ : DirichletCharacter ℂ (p^k*l^j)) (s : Fin 4 → ℂ) :
    naturalSeries k j ψ χ s = series k j ψ χ s := by
  have he := (supportedTupleEquiv hp hl h).tsum_eq (naturalTerm k j ψ χ s)
  simpa only [naturalTerm_equiv hp hl h, naturalSeries, series] using he.symm

/-- Actual absolute convergence of the natural-number Dirichlet series. -/
theorem summable_norm_naturalTerm [Fact p.Prime] [Fact l.Prime] (h : p.Coprime l)
    (k j : ℕ) (hk : k = 1 ∨ k = 2) (hj : j = 1 ∨ j = 2)
    (ψ χ : DirichletCharacter ℂ (p^k*l^j)) (hχ : χ.IsPrimitive)
    (s : Fin 4 → ℂ) (hs : ∀ i, 1/2 < (s i).re) :
    Summable (fun v => ‖naturalTerm k j ψ χ s v‖) := by
  apply (supportedTupleEquiv (Fact.out : p.Prime) (Fact.out : l.Prime) h).summable_iff.mp
  simpa only [Function.comp_def, naturalTerm_equiv] using summable_norm_term h k j hk hj ψ χ hχ s hs

/-- Annals5.17 for two prime factors, with exact phase and no residual summability assumptions. -/
theorem naturalSeries_eq [Fact p.Prime] [Fact l.Prime] (h : p.Coprime l)
    (k j : ℕ) (hk : k = 1 ∨ k = 2) (hj : j = 1 ∨ j = 2)
    (ψ χ : DirichletCharacter ℂ (p^k*l^j)) (hχ : χ.IsPrimitive)
    (s : Fin 4 → ℂ) (hs : ∀ i, 1/2 < (s i).re) :
    naturalSeries k j ψ χ s = crtPhase (h.pow k j) ψ *
      LocalZ.series k (leftChar h k j ψ) (leftChar h k j χ) (leftTwist h k j ψ) s *
      LocalZ.series j (rightChar h k j ψ) (rightChar h k j χ) (rightTwist h k j ψ) s := by
  rw [naturalSeries_eq_series (Fact.out : p.Prime) (Fact.out : l.Prime) h]
  exact series_eq h k j hk hj ψ χ hχ s hs

/-- Holomorphy applies to the literal natural-number series as well. -/
theorem differentiableAt_naturalSeries [Fact p.Prime] [Fact l.Prime] (h : p.Coprime l)
    (k j : ℕ) (hk : k = 1 ∨ k = 2) (hj : j = 1 ∨ j = 2)
    (ψ χ : DirichletCharacter ℂ (p^k*l^j)) (hχ : χ.IsPrimitive)
    (s : Fin 4 → ℂ) (hs : ∀ i, 1/2 < (s i).re) :
    DifferentiableAt ℂ (naturalSeries k j ψ χ) s := by
  have he : naturalSeries k j ψ χ = series k j ψ χ :=
    funext (naturalSeries_eq_series (Fact.out : p.Prime) (Fact.out : l.Prime) h k j ψ χ)
  rw [he]
  exact differentiableAt_series h k j hk hj ψ χ hχ s hs

end DirichletWeylBound.GlobalZFinite
