module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GlobalZFinite
public import Mathlib.Algebra.Group.Pi.Units
public import LeanEval.DirichletWeyl.WeylBoundDraft.LocalZProduct

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.GlobalZAllPrimes

open Complex CharacterCRT CompleteCharacterSumFourier CompleteCharacterSumCRT LocalZProduct

section FiniteCRT

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} {Q : ι → ℕ}

/-- The canonical local character obtained by inserting one coordinate into the multiplicative identity. -/
def localChar (e : ZMod q ≃+* ((i : ι) → ZMod (Q i)))
    (χ : DirichletCharacter ℂ q) (i : ι) : DirichletCharacter ℂ (Q i) where
  toFun x := χ (e.symm (Pi.mulSingle i x))
  map_one' := by simp
  map_mul' x y := by rw [Pi.mulSingle_mul, map_mul, map_mul]
  map_nonunit' x hx := by
    apply χ.map_nonunit
    intro hu
    apply hx
    have hh := (hu.map e).map (Pi.evalRingHom _ i)
    simpa using hh

/-- The character splits on all inputs, including nonunits. -/
theorem character_factorization (e : ZMod q ≃+* ((i : ι) → ZMod (Q i)))
    (χ : DirichletCharacter ℂ q) (z : ZMod q) :
    χ z = ∏ i, localChar e χ i (e z i) := by
  change χ z = ∏ i, χ (e.symm (Pi.mulSingle i (e z i)))
  rw [← map_prod, ← map_prod, Finset.univ_prod_mulSingle, e.symm_apply_apply]

omit [Fintype ι] [DecidableEq ι] in
/-- Every coordinate ring map is the canonical reduction on residue classes. -/
theorem coordinate_eq_cast (e : ZMod q ≃+* ((i : ι) → ZMod (Q i)))
    (hdiv : ∀ i, Q i ∣ q) (z : ZMod q) (i : ι) : e z i = ZMod.cast z := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z
  rw [map_intCast, ZMod.cast_intCast (hdiv i)]
  rfl

omit [Fintype ι] in
theorem prod_character_apply (χ : ι → DirichletCharacter ℂ q) (S : Finset ι) (u : (ZMod q)ˣ) :
    (∏ i ∈ S, χ i) u = ∏ i ∈ S, χ i u := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => simp only [Finset.prod_insert hi, MulChar.mul_apply, ih]

/-- The global character is the finite product of the actual changes of level. -/
theorem character_eq_prod_changeLevel (e : ZMod q ≃+* ((i : ι) → ZMod (Q i)))
    (hdiv : ∀ i, Q i ∣ q) (χ : DirichletCharacter ℂ q) :
    χ = ∏ i, (localChar e χ i).changeLevel (hdiv i) := by
  apply MulChar.ext
  intro u
  rw [character_factorization e χ u]
  rw [prod_character_apply]
  simp only [DirichletCharacter.changeLevel_eq_cast_of_dvd,
    coordinate_eq_cast e hdiv]

variable [NeZero q]

omit [Fintype ι] in
/-- The conductor of a finite product divides the product of the conductors. -/
theorem conductor_prod_dvd (χ : ι → DirichletCharacter ℂ q) (S : Finset ι) :
    (∏ i ∈ S, χ i).conductor ∣ ∏ i ∈ S, (χ i).conductor := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, DirichletCharacter.conductor_one, dvd_refl]
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (DirichletCharacter.conductor_mul_dvd_lcm_conductor _ _).trans
      ((Nat.lcm_dvd_mul _ _).trans (Nat.mul_dvd_mul_left _ ih))

/-- The complementary modulus in a finite CRT decomposition. -/
def complement (Q : ι → ℕ) (i : ι) : ℕ := ∏ j ∈ Finset.univ.erase i, Q j

theorem mul_complement (i : ι) : Q i * complement Q i = ∏ j, Q j :=
  Finset.mul_prod_erase Finset.univ Q (Finset.mem_univ i)

theorem dvd_complement {i j : ι} (h : j ≠ i) : Q j ∣ complement Q i :=
  Finset.dvd_prod_of_mem Q (Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩)

theorem coprime_complement (hQ : Pairwise (Function.onFun Nat.Coprime Q)) (i : ι) :
    (Q i).Coprime (complement Q i) := by
  apply Nat.Coprime.prod_right
  intro j hj
  exact hQ (Ne.symm (Finset.mem_erase.mp hj).1)

/-- Each canonical local character of a primitive global character is primitive. -/
theorem localChar_isPrimitive (e : ZMod q ≃+* ((i : ι) → ZMod (Q i)))
    (hq : q = ∏ i, Q i) (hQ : Pairwise (Function.onFun Nat.Coprime Q))
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (i : ι) :
    (localChar e χ i).IsPrimitive := by
  have hdiv (j : ι) : Q j ∣ q := by rw [hq]; exact Finset.dvd_prod_of_mem Q (Finset.mem_univ j)
  have hc : q ∣ ∏ j, (localChar e χ j).conductor := by
    have hh := conductor_prod_dvd (fun j => (localChar e χ j).changeLevel (hdiv j)) Finset.univ
    rw [← character_eq_prod_changeLevel e hdiv χ, hχ] at hh
    simpa only [DirichletCharacter.conductor_changeLevel] using hh
  have hcop : (Q i).Coprime (∏ j ∈ Finset.univ.erase i, (localChar e χ j).conductor) := by
    apply Nat.Coprime.prod_right
    intro j hj
    exact (hQ (Ne.symm (Finset.mem_erase.mp hj).1)).of_dvd_right
      (localChar e χ j).conductor_dvd_level
  have hi := (hdiv i).trans hc
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (localChar e χ j).conductor) (Finset.mem_univ i)] at hi
  exact Nat.dvd_antisymm (localChar e χ i).conductor_dvd_level (hcop.dvd_mul_right.mp hi)

/-- The complementary modulus is a unit in each local residue ring. -/
def complementUnit (hQ : Pairwise (Function.onFun Nat.Coprime Q)) (i : ι) : (ZMod (Q i))ˣ :=
  ZMod.unitOfCoprime (complement Q i) (coprime_complement hQ i).symm

@[simp] theorem complementUnit_coe (hQ : Pairwise (Function.onFun Nat.Coprime Q)) (i : ι) :
    (complementUnit hQ i : ZMod (Q i)) = complement Q i := ZMod.coe_unitOfCoprime _ _

variable [∀ i, NeZero (Q i)]

/-- Additive inflation by the complementary modulus, with the exact exponential normalization. -/
theorem stdAddChar_inflate (hq : q = ∏ i, Q i) (i : ι) (a : ℤ) :
    ZMod.stdAddChar ((complement Q i : ZMod q) * (a : ZMod q)) =
      ZMod.stdAddChar (a : ZMod (Q i)) := by
  rw [← Int.cast_natCast, ← Int.cast_mul, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  have hc : (complement Q i : ℂ) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => NeZero.ne (Q j))
  have he : q = Q i * complement Q i := hq.trans (mul_complement i).symm
  push_cast
  rw [he, Nat.cast_mul]
  field_simp

omit [NeZero q] [∀ i, NeZero (Q i)] in
/-- The additive CRT coordinate is complementary-modulus inflation of the inversely scaled local point. -/
theorem additive_coordinate (e : ZMod q ≃+* ((i : ι) → ZMod (Q i)))
    (hQ : Pairwise (Function.onFun Nat.Coprime Q)) (i : ι) (x : ZMod (Q i)) :
    ∃ a : ℤ, (a : ZMod (Q i)) = (↑((complementUnit hQ i)⁻¹) : ZMod (Q i)) * x ∧
      e.symm (Pi.single i x) = (complement Q i : ZMod q) * (a : ZMod q) := by
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective ((↑((complementUnit hQ i)⁻¹) : ZMod (Q i)) * x)
  refine ⟨a, ha, ?_⟩
  apply e.injective
  rw [e.apply_symm_apply, map_mul, map_natCast, map_intCast]
  funext j
  by_cases hj : j = i
  · subst j
    simp only [Pi.single_eq_same, Pi.mul_apply, Pi.natCast_apply, Pi.intCast_apply]
    rw [ha, ← complementUnit_coe hQ i, ← mul_assoc, (complementUnit hQ i).mul_inv, one_mul]
  · have hz : (complement Q i : ZMod (Q j)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_complement hj)
    simp only [Pi.single_eq_of_ne hj, Pi.mul_apply, Pi.natCast_apply, Pi.intCast_apply, hz, zero_mul]

theorem stdAddChar_coordinate (e : ZMod q ≃+* ((i : ι) → ZMod (Q i)))
    (hq : q = ∏ i, Q i) (hQ : Pairwise (Function.onFun Nat.Coprime Q)) (i : ι) (x : ZMod (Q i)) :
    ZMod.stdAddChar (e.symm (Pi.single i x)) =
      ZMod.stdAddChar ((↑((complementUnit hQ i)⁻¹) : ZMod (Q i)) * x) := by
  obtain ⟨a, ha, he⟩ := additive_coordinate e hQ i x
  rw [he, stdAddChar_inflate hq, ha]

omit [Fintype ι] in
/-- Additive characters turn a finite sum into the corresponding finite product. -/
theorem stdAddChar_sum (f : ι → ZMod q) (S : Finset ι) :
    ZMod.stdAddChar (∑ i ∈ S, f i) = ∏ i ∈ S, ZMod.stdAddChar (f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => simp only [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]

/-- Exact finite additive CRT formula; every complementary inverse scale is explicit. -/
theorem stdAddChar_crt (e : ZMod q ≃+* ((i : ι) → ZMod (Q i)))
    (hq : q = ∏ i, Q i) (hQ : Pairwise (Function.onFun Nat.Coprime Q)) (z : ZMod q) :
    ZMod.stdAddChar z = ∏ i, ZMod.stdAddChar ((↑((complementUnit hQ i)⁻¹) : ZMod (Q i)) * e z i) := by
  have he : z = ∑ i, e.symm (Pi.single i (e z i)) := by
    rw [← map_sum, Finset.univ_sum_single, e.symm_apply_apply]
  conv_lhs => rw [he, stdAddChar_sum]
  exact Finset.prod_congr rfl (fun i _ => stdAddChar_coordinate e hq hQ i (e z i))

omit [Fintype ι] [NeZero q] [∀ i, NeZero (Q i)] in
/-- Local restriction commutes with inversion of a character. -/
theorem localChar_inv (e : ZMod q ≃+* ((i : ι) → ZMod (Q i)))
    (χ : DirichletCharacter ℂ q) (i : ι) : localChar e χ⁻¹ i = (localChar e χ i)⁻¹ := by
  apply MulChar.ext
  intro u
  change χ⁻¹ (e.symm (Pi.mulSingle i (u : ZMod (Q i)))) = (localChar e χ i)⁻¹ u
  rw [MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv']
  rfl

omit [NeZero q] [∀ i, NeZero (Q i)] in
theorem inverse_factorization (e : ZMod q ≃+* ((i : ι) → ZMod (Q i)))
    (χ : DirichletCharacter ℂ q) (z : ZMod q) :
    χ⁻¹ z = ∏ i, (localChar e χ i)⁻¹ (e z i) := by
  rw [character_factorization e χ⁻¹ z]
  simp only [localChar_inv]

/-- Finite CRT rearranges a separated residue sum as a product of actual local sums. -/
theorem sum_crt_prod (e : ZMod q ≃+* ((i : ι) → ZMod (Q i)))
    (F : (i : ι) → ZMod (Q i) → ℂ) :
    (∑ z : ZMod q, ∏ i, F i (e z i)) = ∏ i, ∑ z : ZMod (Q i), F i z := by
  rw [Fintype.prod_sum]
  exact Equiv.sum_comp e.toEquiv (fun z => ∏ i, F i (z i))

/-- All three residue variables are rearranged by the genuine finite CRT equivalence. -/
theorem triple_sum_crt_prod (e : ZMod q ≃+* ((i : ι) → ZMod (Q i)))
    (F : (i : ι) → ZMod (Q i) → ZMod (Q i) → ZMod (Q i) → ℂ) :
    (∑ t : ZMod q, ∑ u : ZMod q, ∑ v : ZMod q, ∏ i, F i (e t i) (e u i) (e v i)) =
      ∏ i, ∑ t : ZMod (Q i), ∑ u : ZMod (Q i), ∑ v : ZMod (Q i), F i t u v := by
  have hv (t u : ZMod q) := sum_crt_prod e (fun i v => F i (e t i) (e u i) v)
  simp_rw [hv]
  have hu (t : ZMod q) := sum_crt_prod e (fun i u => ∑ v, F i (e t i) u v)
  simp_rw [hu]
  exact sum_crt_prod e (fun i t => ∑ u, ∑ v, F i t u v)

/-- Each actual affine Hhat summand factors over all CRT coordinates. -/
theorem summand_factorization (e : ZMod q ≃+* ((i : ι) → ZMod (Q i)))
    (hq : q = ∏ i, Q i) (hQ : Pairwise (Function.onFun Nat.Coprime Q))
    (ψ χ : DirichletCharacter ℂ q) (m1 m2 m3 r t u v : ZMod q) :
    summand ψ χ m1 m2 m3 r t u v = ∏ i,
      summand (localChar e ψ i) (localChar e χ i) (e m1 i) (e m2 i)
        (e m3 i * (↑((complementUnit hQ i)⁻¹) : ZMod (Q i))) (e r i) (e t i) (e u i) (e v i) := by
  unfold summand CompleteCharacterSumTrivial.affineKernel
  rw [character_factorization e χ, inverse_factorization e χ, inverse_factorization e χ,
    character_factorization e χ, inverse_factorization e ψ, stdAddChar_crt e hq hQ]
  simp only [map_add, map_mul, map_neg, Pi.add_apply, Pi.mul_apply, Pi.neg_apply]
  simp only [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  congr 2
  congr 1
  ring

/-- The complete finite Hhat product, with the additive inverse scales still in the third frequency. -/
theorem Hhat_crt_scaled (e : ZMod q ≃+* ((i : ι) → ZMod (Q i)))
    (hq : q = ∏ i, Q i) (hQ : Pairwise (Function.onFun Nat.Coprime Q))
    (ψ χ : DirichletCharacter ℂ q) (m1 m2 m3 : ZMod q) (r : ℕ) :
    Hhat ψ χ m1 m2 m3 r = ∏ i,
      Hhat (localChar e ψ i) (localChar e χ i) (e m1 i) (e m2 i)
        (e m3 i * (↑((complementUnit hQ i)⁻¹) : ZMod (Q i))) r := by
  simp_rw [Hhat_eq_sum_summand]
  simp_rw [summand_factorization e hq hQ ψ χ]
  simp only [map_natCast, Pi.natCast_apply]
  exact triple_sum_crt_prod e _

/-- The exact fixed phase in the full finite CRT factorization. -/
def phase (e : ZMod q ≃+* ((i : ι) → ZMod (Q i)))
    (hQ : Pairwise (Function.onFun Nat.Coprime Q)) (ψ : DirichletCharacter ℂ q) : ℂ :=
  ∏ i, localChar e ψ i (↑((complementUnit hQ i)⁻¹) : ZMod (Q i))

omit [NeZero q] [∀ i, NeZero (Q i)] in
theorem norm_phase (e : ZMod q ≃+* ((i : ι) → ZMod (Q i)))
    (hQ : Pairwise (Function.onFun Nat.Coprime Q)) (ψ : DirichletCharacter ℂ q) :
    ‖phase e hQ ψ‖ = 1 := by
  simp only [phase, norm_prod, DirichletCharacter.unit_norm_eq_one, Finset.prod_const_one]

/-- The exact all-modulus finite CRT identity for actual Hhat, without primitivity assumptions. -/
theorem Hhat_crt (e : ZMod q ≃+* ((i : ι) → ZMod (Q i)))
    (hq : q = ∏ i, Q i) (hQ : Pairwise (Function.onFun Nat.Coprime Q))
    (ψ χ : DirichletCharacter ℂ q) (m1 m2 m3 : ZMod q) (r : ℕ) :
    Hhat ψ χ m1 m2 m3 r = phase e hQ ψ *
      ∏ i, Hhat (localChar e ψ i) (localChar e χ i) (e m1 i) (e m2 i) (e m3 i) r := by
  rw [Hhat_crt_scaled e hq hQ]
  simp_rw [Hhat_mul_unit]
  rw [Finset.prod_mul_distrib]
  rfl

omit [Fintype ι] [NeZero q] [∀ i, NeZero (Q i)] in
/-- The principal global character has principal canonical local characters. -/
theorem localChar_one (e : ZMod q ≃+* ((i : ι) → ZMod (Q i))) (i : ι) : localChar e 1 i = 1 := by
  apply MulChar.ext
  intro u
  change (1 : DirichletCharacter ℂ q) (e.symm (Pi.mulSingle i (u : ZMod (Q i)))) = (1 : DirichletCharacter ℂ (Q i)) u
  rw [MulChar.one_apply_coe]
  apply MulChar.one_apply
  apply IsUnit.map e.symm
  apply Pi.isUnit_iff.mpr
  intro j
  by_cases hj : j = i
  · subst j
    simp
  · simp [Pi.mulSingle_eq_of_ne hj]

end FiniteCRT

section PrimeFactors

variable {q : ℕ} [NeZero q]

/-- The exact primary modulus at a prime factor of q. -/
abbrev level (r : Factor q) : ℕ := r.val ^ q.factorization r.val

/-- Canonical finite CRT, including the empty prime family at q=1. -/
def primeCRT : ZMod q ≃+* ((r : Factor q) → ZMod (level r)) :=
  ZMod.equivPi q (NeZero.ne q)

theorem level_product : q = ∏ r : Factor q, level r :=
  Nat.prod_primeFactors_coe_pow_factorization (NeZero.ne q)

omit [NeZero q] in
/-- Distinct prime factors give coprime primary moduli. -/
theorem level_pairwise : Pairwise (Function.onFun Nat.Coprime (level : Factor q → ℕ)) := by
  intro r t hrt
  apply Nat.Coprime.pow
  apply (Nat.coprime_primes (Fact.out : r.val.Prime) (Fact.out : t.val.Prime)).mpr
  exact fun he => hrt (Subtype.ext he)

/-- The genuine global character induces this canonical local family. -/
def localFamily (χ : DirichletCharacter ℂ q) : Family q :=
  fun r => localChar primeCRT χ r

theorem localFamily_primitive (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (r : Factor q) :
    (localFamily χ r).IsPrimitive :=
  localChar_isPrimitive primeCRT level_product level_pairwise χ hχ r

/-- Exact fixed CRT phase, independent of all summation variables. -/
def globalPhase (ψ : DirichletCharacter ℂ q) : ℂ := phase primeCRT level_pairwise ψ

theorem norm_globalPhase (ψ : DirichletCharacter ℂ q) : ‖globalPhase ψ‖ = 1 :=
  norm_phase primeCRT level_pairwise ψ

/-- Actual Hhat factors over every prime-power component, with exact fixed phase. -/
theorem Hhat_prime_factors (ψ χ : DirichletCharacter ℂ q) (m1 m2 m3 r : ℕ) :
    Hhat ψ χ m1 m2 m3 r = globalPhase ψ *
      ∏ p : Factor q, Hhat (localFamily ψ p) (localFamily χ p) m1 m2 m3 r := by
  simpa only [map_natCast, Pi.natCast_apply, localFamily, globalPhase] using
    Hhat_crt primeCRT level_product level_pairwise ψ χ m1 m2 m3 r

/-- The positive integer with a prescribed exponent at each prime factor of q. -/
def parameter (a : Factor q → ℕ) : ℕ := ∏ r, r.val ^ a r

omit [NeZero q] in
theorem prime_coprime_level {r t : Factor q} (h : t ≠ r) : t.val.Coprime (level r) := by
  apply Nat.Coprime.pow_right
  apply (Nat.coprime_primes (Fact.out : t.val.Prime) (Fact.out : r.val.Prime)).mpr
  exact fun he => h (Subtype.ext he)

/-- A complementary prime as a unit at each local modulus; the diagonal is normalized to one. -/
def primeUnit (r t : Factor q) : (ZMod (level r))ˣ :=
  if h : t = r then 1 else ZMod.unitOfCoprime t.val (prime_coprime_level h)

omit [NeZero q] in
@[simp] theorem primeUnit_self (r : Factor q) : primeUnit r r = 1 := by simp [primeUnit]

omit [NeZero q] in
theorem primeUnit_coe {r t : Factor q} (h : t ≠ r) : (primeUnit r t : ZMod (level r)) = t.val := by
  simp [primeUnit, h]

/-- All nonlocal prime powers collected as a genuine unit of the local residue ring. -/
def restUnit (r : Factor q) (a : Factor q → ℕ) : (ZMod (level r))ˣ := ∏ t, primeUnit r t ^ a t

omit [NeZero q] in
/-- Exact decomposition of the natural parameter inside the local residue ring. -/
theorem parameter_eq_local_mul_unit (r : Factor q) (a : Factor q → ℕ) :
    (parameter a : ZMod (level r)) = (r.val : ZMod (level r)) ^ a r * (restUnit r a : ZMod (level r)) := by
  simp only [parameter, Nat.cast_prod, Nat.cast_pow, restUnit, Units.coe_prod]
  rw [← Finset.mul_prod_erase Finset.univ (fun t : Factor q => (t.val : ZMod (level r)) ^ a t) (Finset.mem_univ r)]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ (fun t : Factor q => (↑(primeUnit r t ^ a t) : ZMod (level r))) (Finset.mem_univ r)]
  simp only [primeUnit_self, one_pow, Units.val_one, one_mul]
  apply Finset.prod_congr rfl
  intro t ht
  rw [Units.val_pow_eq_pow_val, primeUnit_coe (Finset.mem_erase.mp ht).1]

abbrev ExponentIndex (q : ℕ) := Factor q → LocalZ.Index

def coefficientPhase (ψ : DirichletCharacter ℂ q) (r : Factor q) (a : ExponentIndex q) : ℂ :=
  localFamily ψ r (↑(restUnit r (fun t => (a t).1.1) * restUnit r (fun t => (a t).1.2) *
    restUnit r (fun t => (a t).2.1) * (restUnit r (fun t => (a t).2.2))⁻¹) : ZMod (level r))

/-- Exact removal of every nonlocal prime power, valid also at nonunit local frequencies. -/
theorem Hhat_isolate (ψ χ : DirichletCharacter ℂ q) (r : Factor q) (a : ExponentIndex q) :
    Hhat (localFamily ψ r) (localFamily χ r) (parameter (fun t => (a t).1.1))
      (parameter (fun t => (a t).1.2)) (parameter (fun t => (a t).2.1)) (parameter (fun t => (a t).2.2)) =
      coefficientPhase ψ r a * Hhat (localFamily ψ r) (localFamily χ r)
        (r.val ^ (a r).1.1) (r.val ^ (a r).1.2) (r.val ^ (a r).2.1) (r.val ^ (a r).2.2) := by
  have he := Hhat_rescale (localFamily ψ r) (localFamily χ r)
    ((r.val : ZMod (level r)) ^ (a r).1.1) ((r.val : ZMod (level r)) ^ (a r).1.2)
    ((r.val : ZMod (level r)) ^ (a r).2.1) (r.val ^ (a r).2.2) (parameter (fun t => (a t).2.2))
    (restUnit r (fun t => (a t).1.1)) (restUnit r (fun t => (a t).1.2))
    (restUnit r (fun t => (a t).2.1)) (restUnit r (fun t => (a t).2.2))
    (by simpa only [Nat.cast_pow] using parameter_eq_local_mul_unit r (fun t => (a t).2.2))
  rw [← parameter_eq_local_mul_unit r (fun t => (a t).1.1),
    ← parameter_eq_local_mul_unit r (fun t => (a t).1.2),
    ← parameter_eq_local_mul_unit r (fun t => (a t).2.1)] at he
  simpa only [coefficientPhase, Nat.cast_pow] using he

/-- The nonlocal unit phase itself is a product of the prime-power cross phases. -/
theorem coefficientPhase_eq (ψ : DirichletCharacter ℂ q) (r : Factor q) (a : ExponentIndex q) :
    coefficientPhase ψ r a = ∏ t, GlobalZFinite.exponentPhase (localFamily ψ r) (primeUnit r t) (a t) := by
  unfold coefficientPhase GlobalZFinite.exponentPhase
  rw [← map_prod, ← Units.coe_prod]
  congr 1
  simp only [restUnit, Finset.prod_mul_distrib, Finset.prod_inv_distrib]

/-- The explicit local twists furnished by every complementary auxiliary character. -/
def localTwist (ψ : DirichletCharacter ℂ q) (r : Factor q) (i : Fin 4) (n : ℕ) : ℂ :=
  ∏ t, GlobalZFinite.crossTwist (localFamily ψ t) (primeUnit t r) i n

@[simp] theorem localTwist_zero (ψ : DirichletCharacter ℂ q) (r : Factor q) (i : Fin 4) :
    localTwist ψ r i 0 = 1 := by simp [localTwist]

@[simp] theorem norm_localTwist (ψ : DirichletCharacter ℂ q) (r : Factor q) (i : Fin 4) (n : ℕ) :
    ‖localTwist ψ r i n‖ = 1 := by simp [localTwist, norm_prod]

theorem localTwist_add (ψ : DirichletCharacter ℂ q) (r : Factor q) (i : Fin 4) (a b : ℕ) :
    localTwist ψ r i (a+b) = localTwist ψ r i a * localTwist ψ r i b := by
  simp only [localTwist, GlobalZFinite.crossTwist_add, Finset.prod_mul_distrib]

def twistFactor (ψ : DirichletCharacter ℂ q) (r : Factor q) (a : LocalZ.Index) : ℂ :=
  localTwist ψ r 0 a.1.1 * localTwist ψ r 1 a.1.2 * localTwist ψ r 2 a.2.1 * localTwist ψ r 3 a.2.2

/-- Transposing the two finite prime products yields exactly the twists of each local series. -/
theorem prod_coefficientPhase (ψ : DirichletCharacter ℂ q) (a : ExponentIndex q) :
    (∏ r, coefficientPhase ψ r a) = ∏ r, twistFactor ψ r (a r) := by
  simp_rw [coefficientPhase_eq]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro r hr
  simp only [GlobalZFinite.exponentPhase_eq, Finset.prod_mul_distrib, twistFactor, localTwist]

/-- The full actual Hhat coefficient in prime-exponent coordinates, with all phases accounted for. -/
theorem coefficient_factorization (ψ χ : DirichletCharacter ℂ q) (a : ExponentIndex q) :
    Hhat ψ χ (parameter (fun t => (a t).1.1)) (parameter (fun t => (a t).1.2))
      (parameter (fun t => (a t).2.1)) (parameter (fun t => (a t).2.2)) = globalPhase ψ *
      ∏ r, twistFactor ψ r (a r) * Hhat (localFamily ψ r) (localFamily χ r)
        (r.val ^ (a r).1.1) (r.val ^ (a r).1.2) (r.val ^ (a r).2.1) (r.val ^ (a r).2.2) := by
  rw [Hhat_prime_factors]
  simp_rw [Hhat_isolate]
  rw [Finset.prod_mul_distrib, prod_coefficientPhase, Finset.prod_mul_distrib]

theorem weight_localTwist (ψ : DirichletCharacter ℂ q) (r : Factor q) (s : Fin 4 → ℂ) (a : LocalZ.Index) :
    LocalZ.weight r.val (localTwist ψ r) s a = twistFactor ψ r a * LocalZ.weight r.val (fun _ _ => 1) s a := by
  unfold LocalZ.weight LocalZ.factor twistFactor
  ring

@[simp] theorem localFamily_one (r : Factor q) : localFamily (1 : DirichletCharacter ℂ q) r = 1 :=
  localChar_one primeCRT r

@[simp] theorem globalPhase_one : globalPhase (1 : DirichletCharacter ℂ q) = 1 := by
  simp only [globalPhase, phase, localChar_one, MulChar.one_apply_coe, Finset.prod_const_one]

@[simp] theorem localTwist_one (r : Factor q) (i : Fin 4) (n : ℕ) :
    localTwist (1 : DirichletCharacter ℂ q) r i n = 1 := by
  simp [localTwist, localFamily_one, GlobalZFinite.crossTwist]

end PrimeFactors

/-- Absolute convergence and rearrangement for a finite tuple of local series. -/
theorem finite_tsum_product_fin {α : Type*} (n : ℕ) :
    ∀ f : Fin n → α → ℂ, (∀ i, Summable (fun x => ‖f i x‖)) →
      Summable (fun a : Fin n → α => ‖∏ i, f i (a i)‖) ∧
        (∑' a : Fin n → α, ∏ i, f i (a i)) = ∏ i, ∑' x, f i x := by
  classical
  induction n with
  | zero =>
    intro f hf
    let : Fintype (Fin 0 → α) := Fintype.ofEquiv Unit (Equiv.equivPUnit (Fin 0 → α)).symm
    constructor
    · exact summable_of_hasFiniteSupport (Set.toFinite _)
    · simp
  | succ n ih =>
    intro f hf
    let E : (Fin (n+1) → α) ≃ α × (Fin n → α) := (Fin.consEquiv (fun _ => α)).symm
    obtain ⟨hs, he⟩ := ih (fun i => f i.succ) (fun i => hf i.succ)
    constructor
    · have hh := E.summable_iff.mpr ((hf 0).mul_norm hs)
      simpa only [Function.comp_def, E, Fin.consEquiv_symm_apply, Fin.tail, Fin.prod_univ_succ] using hh
    · simp only [Fin.prod_univ_succ]
      rw [← he, tsum_mul_tsum_of_summable_norm (hf 0) hs]
      simpa only [E, Fin.consEquiv_symm_apply, Fin.tail] using
        E.tsum_eq (fun z : α × (Fin n → α) => f 0 z.1 * ∏ i, f i.succ (z.2 i))

/-- A finite product of genuinely absolutely summable series is absolutely summable on the full tuple space. -/
theorem finite_tsum_product {α : Type*} (ι : Type*) [Fintype ι]
    (f : ι → α → ℂ) (hf : ∀ i, Summable (fun x => ‖f i x‖)) :
    Summable (fun a : ι → α => ‖∏ i, f i (a i)‖) ∧
      (∑' a : ι → α, ∏ i, f i (a i)) = ∏ i, ∑' x, f i x := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let E : (Fin (Fintype.card ι) → α) ≃ (ι → α) := e.arrowCongr (Equiv.refl α)
  have hp (a : Fin (Fintype.card ι) → α) : (∏ j, f j (E a j)) = ∏ i, f (e i) (a i) := by
    rw [← e.prod_comp]
    simp [E]
  obtain ⟨hs, he⟩ := finite_tsum_product_fin (Fintype.card ι) (fun i => f (e i)) (fun i => hf (e i))
  constructor
  · apply E.summable_iff.mp
    simpa only [Function.comp_def, hp] using hs
  · calc
      _ = ∑' a : Fin (Fintype.card ι) → α, ∏ j, f j (E a j) := (E.tsum_eq _).symm
      _ = ∑' a : Fin (Fintype.card ι) → α, ∏ i, f (e i) (a i) := tsum_congr hp
      _ = ∏ i, ∑' x, f (e i) x := he
      _ = _ := e.prod_comp (fun i => ∑' x, f i x)

section NaturalSeries

variable {q : ℕ} [NeZero q]

/-- Literal support on q^infinity, with zero excluded. -/
def Supported (q n : ℕ) : Prop := n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∣ q

omit [NeZero q] in
theorem parameter_pos (a : Factor q → ℕ) : 0 < parameter a := by
  apply Finset.prod_pos
  intro r hr
  exact pow_pos (Fact.out : r.val.Prime).pos _

omit [NeZero q] in
theorem parameter_supported (a : Factor q → ℕ) : Supported q (parameter a) := by
  refine ⟨(parameter_pos a).ne', ?_⟩
  intro p hp hd
  obtain ⟨r, hr, hd⟩ := (hp.prime.dvd_finsetProd_iff (fun r : Factor q => r.val ^ a r)).mp hd
  have he : p = r.val := (Nat.prime_dvd_prime_iff_eq hp (Fact.out : r.val.Prime)).mp (hp.dvd_of_dvd_pow hd)
  rw [he]
  exact Nat.dvd_of_mem_primeFactors r.property

omit [NeZero q] in
/-- A global parameter has precisely its specified prime exponents. -/
theorem parameter_factorization (a : Factor q → ℕ) (r : Factor q) : (parameter a).factorization r.val = a r := by
  rw [parameter, Nat.factorization_prod_apply (fun t _ => pow_ne_zero _ (Fact.out : t.val.Prime).ne_zero)]
  rw [Finset.sum_eq_single r]
  · exact Nat.factorization_pow_self (Fact.out : r.val.Prime)
  · intro t ht htr
    have hne : t.val ≠ r.val := fun he => htr (Subtype.ext he)
    simp [(Fact.out : t.val.Prime).factorization_pow, hne]
  · simp

/-- An integer with q-supported primes has zero valuation outside those prime factors. -/
theorem supported_factorization_zero {n p : ℕ} (hn : Supported q n) (hp : p ∉ q.primeFactors) :
    n.factorization p = 0 := by
  by_cases hprime : p.Prime
  · apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact hp (Nat.mem_primeFactors.mpr ⟨hprime, hn.2 p hprime hd, NeZero.ne q⟩)
  · exact Nat.factorization_eq_zero_of_not_prime n hprime

/-- Canonical reconstruction of any positive q-supported integer from its prime exponents. -/
theorem supported_eq_parameter {n : ℕ} (hn : Supported q n) : n = parameter (fun r : Factor q => n.factorization r.val) := by
  apply Nat.factorization_inj hn.1 (parameter_pos _).ne'
  ext p
  by_cases hp : p ∈ q.primeFactors
  · exact (parameter_factorization (fun r : Factor q => n.factorization r.val) ⟨p, hp⟩).symm
  · rw [supported_factorization_zero hn hp, supported_factorization_zero (parameter_supported _) hp]

/-- Genuine canonical coordinates for all positive integers supported on q^infinity. -/
def supportedEquiv : (Factor q → ℕ) ≃ {n : ℕ // Supported q n} where
  toFun a := ⟨parameter a, parameter_supported a⟩
  invFun n r := n.1.factorization r.val
  left_inv a := funext (parameter_factorization a)
  right_inv n := Subtype.ext (supported_eq_parameter n.2).symm

omit [NeZero q] in
/-- The exact gcd restriction is the local first-or-fourth-exponent-zero condition at every prime. -/
theorem allowed_iff_coprime (a : ExponentIndex q) :
    (∀ r, LocalZ.Allowed (a r)) ↔
      (parameter (fun r => (a r).1.1)).Coprime (parameter (fun r => (a r).2.2)) := by
  constructor
  · intro ha
    apply Nat.Coprime.prod_left
    intro r hr
    apply Nat.Coprime.prod_right
    intro t ht
    by_cases hrt : r = t
    · subst t
      exact (LocalZ.allowed_iff_coprime (Fact.out : r.val.Prime) (a r)).mp (ha r)
    · apply Nat.Coprime.pow
      apply (Nat.coprime_primes (Fact.out : r.val.Prime) (Fact.out : t.val.Prime)).mpr
      exact fun he => hrt (Subtype.ext he)
  · intro ha r
    apply (LocalZ.allowed_iff_coprime (Fact.out : r.val.Prime) (a r)).mpr
    exact (ha.of_dvd_left (Finset.dvd_prod_of_mem (fun t : Factor q => t.val^(a t).1.1) (Finset.mem_univ r))).of_dvd_right
      (Finset.dvd_prod_of_mem (fun t : Factor q => t.val^(a t).2.2) (Finset.mem_univ r))

/-- Positive-real finite products respect the complex Dirichlet powers without branch ambiguities. -/
theorem nat_prod_cpow {ι : Type*} (S : Finset ι) (f : ι → ℕ) (s : ℂ) :
    ((∏ i ∈ S, f i : ℕ) : ℂ)^s = ∏ i ∈ S, (f i : ℂ)^s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Nat.cast_mul]
    have he := Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg (f i))
      (Nat.cast_nonneg (∏ j ∈ S, f j)) s
    push_cast at he
    simp only [Nat.cast_prod] at ih ⊢
    rw [he, ih]

omit [NeZero q] in
theorem parameter_cpow (a : Factor q → ℕ) (s : ℂ) :
    (parameter a : ℂ)^(-s) = ∏ r, (r.val : ℂ)^(-(a r : ℂ)*s) := by
  rw [parameter, nat_prod_cpow]
  apply Finset.prod_congr rfl
  intro r hr
  simp only [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, mul_neg, neg_mul]

omit [NeZero q] in
/-- Exact recombination of the four local Dirichlet weights. -/
theorem weight_product (a : ExponentIndex q) (s : Fin 4 → ℂ) :
    (∏ r, LocalZ.weight r.val (fun _ _ => 1) s (a r)) =
      (parameter (fun r => (a r).1.1) : ℂ)^(-s 0) * (parameter (fun r => (a r).1.2) : ℂ)^(-s 1) *
      (parameter (fun r => (a r).2.1) : ℂ)^(-s 2) * (parameter (fun r => (a r).2.2) : ℂ)^(-s 3) := by
  simp only [parameter_cpow, LocalZ.weight, LocalZ.factor, one_mul, Finset.prod_mul_distrib]

abbrev NaturalIndex (q : ℕ) :=
  ({n : ℕ // Supported q n} × {n : ℕ // Supported q n}) ×
    ({n : ℕ // Supported q n} × {n : ℕ // Supported q n})

/-- Simultaneous canonical prime-factorization coordinates for all four natural variables. -/
def naturalIndexEquiv : ExponentIndex q ≃ NaturalIndex q :=
  (Equiv.arrowProdEquivProdArrow (Factor q) (fun _ => ℕ×ℕ) (fun _ => ℕ×ℕ)).trans
    ((Equiv.prodCongr (Equiv.arrowProdEquivProdArrow (Factor q) (fun _ => ℕ) (fun _ => ℕ))
      (Equiv.arrowProdEquivProdArrow (Factor q) (fun _ => ℕ) (fun _ => ℕ))).trans
      (Equiv.prodCongr (Equiv.prodCongr supportedEquiv supportedEquiv)
        (Equiv.prodCongr supportedEquiv supportedEquiv)))

/-- Literal Hhat Dirichlet summand over four q-supported positive integers. -/
def naturalTerm (ψ χ : DirichletCharacter ℂ q) (s : Fin 4 → ℂ) (v : NaturalIndex q) : ℂ :=
  if (v.1.1 : ℕ).Coprime (v.2.2 : ℕ) then
    Hhat ψ χ (v.1.1 : ℕ) (v.1.2 : ℕ) (v.2.1 : ℕ) (v.2.2 : ℕ) *
      (((v.1.1 : ℕ) : ℂ)^(-s 0) * ((v.1.2 : ℕ) : ℂ)^(-s 1) *
        ((v.2.1 : ℕ) : ℂ)^(-s 2) * ((v.2.2 : ℕ) : ℂ)^(-s 3))
  else 0

/-- The actual Section7 bad-prime series; this definition is a natural-number sum, not a product. -/
def naturalSeries (ψ χ : DirichletCharacter ℂ q) (s : Fin 4 → ℂ) : ℂ := ∑' v, naturalTerm ψ χ s v

/-- The same actual summand in prime-exponent coordinates. -/
def exponentTerm (ψ χ : DirichletCharacter ℂ q) (s : Fin 4 → ℂ) (a : ExponentIndex q) : ℂ :=
  if ∀ r, LocalZ.Allowed (a r) then
    Hhat ψ χ (parameter (fun r => (a r).1.1)) (parameter (fun r => (a r).1.2))
      (parameter (fun r => (a r).2.1)) (parameter (fun r => (a r).2.2)) *
      ∏ r, LocalZ.weight r.val (fun _ _ => 1) s (a r)
  else 0

theorem naturalTerm_equiv (ψ χ : DirichletCharacter ℂ q) (s : Fin 4 → ℂ) (a : ExponentIndex q) :
    naturalTerm ψ χ s (naturalIndexEquiv a) = exponentTerm ψ χ s a := by
  simp only [exponentTerm, allowed_iff_coprime, weight_product]
  rfl

/-- Exact factorization of the genuine global term into its twisted local terms. -/
theorem exponentTerm_factorization (ψ χ : DirichletCharacter ℂ q) (s : Fin 4 → ℂ) (a : ExponentIndex q) :
    exponentTerm ψ χ s a = globalPhase ψ *
      ∏ r, LocalZ.term (q.factorization r.val) (localFamily ψ r) (localFamily χ r) (localTwist ψ r) s (a r) := by
  classical
  by_cases ha : ∀ r, LocalZ.Allowed (a r)
  · rw [exponentTerm, ite_eq_left ha]
    simp only [LocalZ.term, ha, ite_true, weight_localTwist]
    rw [coefficient_factorization]
    simp only [Finset.prod_mul_distrib]
    ring
  · obtain ⟨r, hr⟩ := not_forall.mp ha
    have hz : (∏ r, LocalZ.term (q.factorization r.val) (localFamily ψ r) (localFamily χ r) (localTwist ψ r) s (a r)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ r)
      simp only [LocalZ.term, hr, ite_false]
    simp only [exponentTerm, ha, ite_false, hz, mul_zero]

/-- Honest norm summability transfer from the actual local series to the original natural-number sum. -/
theorem summable_norm_naturalTerm_of_local (ψ χ : DirichletCharacter ℂ q) (s : Fin 4 → ℂ)
    (hl : ∀ r : Factor q, Summable (fun n =>
      ‖LocalZ.term (q.factorization r.val) (localFamily ψ r) (localFamily χ r) (localTwist ψ r) s n‖)) :
    Summable (fun v => ‖naturalTerm ψ χ s v‖) := by
  have hh := (finite_tsum_product (Factor q) (fun r =>
    LocalZ.term (q.factorization r.val) (localFamily ψ r) (localFamily χ r) (localTwist ψ r) s) hl).1
  apply (naturalIndexEquiv (q := q)).summable_iff.mp
  simpa only [Function.comp_def, naturalTerm_equiv, exponentTerm_factorization,
    norm_mul, norm_globalPhase, one_mul] using hh

/-- Exact finite Euler product for the original natural-number series, under explicit local convergence. -/
theorem naturalSeries_eq_of_summable (ψ χ : DirichletCharacter ℂ q) (s : Fin 4 → ℂ)
    (hl : ∀ r : Factor q, Summable (fun n =>
      ‖LocalZ.term (q.factorization r.val) (localFamily ψ r) (localFamily χ r) (localTwist ψ r) s n‖)) :
    naturalSeries ψ χ s = globalPhase ψ * LocalZProduct.product (localFamily ψ) (localFamily χ) (localTwist ψ) s := by
  have hh := (finite_tsum_product (Factor q) (fun r =>
    LocalZ.term (q.factorization r.val) (localFamily ψ r) (localFamily χ r) (localTwist ψ r) s) hl).2
  rw [naturalSeries, ← (naturalIndexEquiv (q := q)).tsum_eq (naturalTerm ψ χ s)]
  simp only [naturalTerm_equiv, exponentTerm_factorization, tsum_mul_left]
  rw [hh]
  rfl

/-- Absolute convergence of every actual local factor for the canonical primitive family. -/
theorem summable_norm_local_term (hq : q.IsCubeFree') (ψ χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (s : Fin 4 → ℂ) (hs : ∀ i, 1/2 < (s i).re) (r : Factor q) :
    Summable (fun n => ‖LocalZ.term (q.factorization r.val) (localFamily ψ r) (localFamily χ r)
      (localTwist ψ r) s n‖) :=
  LocalZAllCharacters.summable_norm_term _ (factor_exponent hq r) _ _ (localFamily_primitive χ hχ r) _
    (localTwist_zero ψ r) (fun i n => (norm_localTwist ψ r i n).le) s hs

/-- The literal global q-supported Dirichlet series is absolutely convergent for Re(s_i)>1/2. -/
theorem summable_norm_naturalTerm (hq : q.IsCubeFree') (ψ χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (s : Fin 4 → ℂ) (hs : ∀ i, 1/2 < (s i).re) : Summable (fun v => ‖naturalTerm ψ χ s v‖) :=
  summable_norm_naturalTerm_of_local ψ χ s (summable_norm_local_term hq ψ χ hχ s hs)

/-- Annals5.17 over all prime factors, including q=1, with exact phase and all convergence discharged. -/
theorem naturalSeries_eq (hq : q.IsCubeFree') (ψ χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (s : Fin 4 → ℂ) (hs : ∀ i, 1/2 < (s i).re) :
    naturalSeries ψ χ s = globalPhase ψ * LocalZProduct.product (localFamily ψ) (localFamily χ) (localTwist ψ) s :=
  naturalSeries_eq_of_summable ψ χ s (summable_norm_local_term hq ψ χ hχ s hs)

/-- Exact norm equality with the finite local product. -/
theorem norm_naturalSeries (hq : q.IsCubeFree') (ψ χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (s : Fin 4 → ℂ) (hs : ∀ i, 1/2 < (s i).re) :
    ‖naturalSeries ψ χ s‖ = ‖LocalZProduct.product (localFamily ψ) (localFamily χ) (localTwist ψ) s‖ := by
  rw [naturalSeries_eq hq ψ χ hχ s hs, norm_mul, norm_globalPhase, one_mul]

open Filter Set
open scoped Topology

/-- Joint holomorphy of the genuine global natural-number series. -/
theorem differentiableAt_naturalSeries (hq : q.IsCubeFree') (ψ χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (s : Fin 4 → ℂ) (hs : ∀ i, 1/2 < (s i).re) : DifferentiableAt ℂ (naturalSeries ψ χ) s := by
  have hd := LocalZProduct.differentiableAt_product hq (localFamily ψ) (localFamily χ)
    (localFamily_primitive χ hχ) (localTwist ψ) (localTwist_zero ψ)
    (fun r i n => (norm_localTwist ψ r i n).le) s hs
  have hopen : IsOpen {z : Fin 4 → ℂ | ∀ i, 1/2 < (z i).re} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (by fun_prop))
  have he : naturalSeries ψ χ =ᶠ[𝓝 s] (fun z => globalPhase ψ *
      LocalZProduct.product (localFamily ψ) (localFamily χ) (localTwist ψ) z) := by
    filter_upwards [hopen.mem_nhds hs] with z hz
    exact naturalSeries_eq hq ψ χ hχ z hz
  exact (hd.const_mul _).congr_of_eventuallyEq he

/-- The conductor-one natural series is exactly one, for every complex parameter. -/
theorem naturalSeries_one (ψ χ : DirichletCharacter ℂ 1) (s : Fin 4 → ℂ) : naturalSeries ψ χ s = 1 := by
  have hf (r : Factor 1) : False := by have hr := r.property; simp at hr
  have hl : ∀ r : Factor 1, Summable (fun n =>
      ‖LocalZ.term ((1 : ℕ).factorization r.val) (localFamily ψ r) (localFamily χ r) (localTwist ψ r) s n‖) := by
    intro r
    exact (hf r).elim
  rw [naturalSeries_eq_of_summable ψ χ s hl]
  have hphase : globalPhase ψ = 1 := by
    unfold globalPhase phase
    exact Finset.prod_eq_one (fun r _ => (hf r).elim)
  have hprod : LocalZProduct.product (localFamily ψ) (localFamily χ) (localTwist ψ) s = 1 :=
    Finset.prod_eq_one (fun r _ => (hf r).elim)
  rw [hphase, hprod, one_mul]

end NaturalSeries

end DirichletWeylBound.GlobalZAllPrimes
