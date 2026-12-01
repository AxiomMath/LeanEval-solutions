module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalUnits
public import LeanEval.DirichletWeyl.WeylBoundDraft.LocalCharacterSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.StationarySolutions
public import Mathlib.Tactic.FieldSimp

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound
namespace PrimeSquare

open Complex
local notation "conj" => starRingEnd ℂ

variable {p : ℕ} [NeZero p]

/-- Reduction from the prime-square ring to the residue field. -/
def reduction (p : ℕ) : ZMod (p ^ 2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)

/-- The least-nonnegative lift of a residue. -/
def liftDigit (a : ZMod p) : ZMod (p ^ 2) := a.val

@[simp] lemma reduction_liftDigit (a : ZMod p) : reduction p (liftDigit a) = a := by
  simp [liftDigit, reduction]

omit [NeZero p] in
@[simp] lemma reduction_increment (b : ZMod p) : reduction p (principalIncrement p b) = 0 := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective b
  simp [principalIncrement_intCast]

omit [NeZero p] in
lemma mul_increment (z : ZMod (p ^ 2)) (b : ZMod p) :
    z * principalIncrement p b = principalIncrement p (reduction p z * b) := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
  obtain ⟨l, rfl⟩ := ZMod.intCast_surjective b
  simp only [map_intCast, principalIncrement_intCast]
  rw [← Int.cast_mul k l, principalIncrement_intCast, Int.cast_mul]
  ring

lemma increment_injective : Function.Injective (principalIncrement p) := by
  have hz : ∀ x : ZMod p, principalIncrement p x = 0 → x = 0 := by
    intro x h
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    rw [principalIncrement_intCast, ← Int.cast_natCast, ← Int.cast_mul,
      ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have hp : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
    have hd : (p : ℤ) ∣ k := by
      rw [Nat.cast_pow, pow_two] at h
      exact (mul_dvd_mul_iff_left hp).mp h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mpr hd
  intro x y h
  apply sub_eq_zero.mp
  apply hz
  simpa using sub_eq_zero.mpr h

/-- The usual two-digit bijection, specified by its value rather than by division. -/
noncomputable def digitsEquiv : ZMod p × ZMod p ≃ ZMod (p ^ 2) :=
  Equiv.ofBijective (fun ab => liftDigit ab.1 + principalIncrement p ab.2) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rintro ⟨a,b⟩ ⟨c,d⟩ h
      have hac : a = c := by simpa using congrArg (reduction p) h
      subst c
      have hbd := increment_injective (add_left_cancel h)
      exact Prod.ext rfl hbd
    · simp [pow_two]

@[simp] lemma digitsEquiv_apply (a b : ZMod p) :
    digitsEquiv (a,b) = liftDigit a + principalIncrement p b := rfl

lemma sum_digits {M : Type*} [AddCommMonoid M] (f : ZMod (p ^ 2) → M) :
    ∑ z, f z = ∑ a : ZMod p, ∑ b : ZMod p, f (liftDigit a + principalIncrement p b) := by
  rw [← Equiv.sum_comp digitsEquiv f, Fintype.sum_prod_type]
  rfl

variable [Fact p.Prime]

omit [NeZero p] in
lemma character_eq_zero_of_reduction_eq_zero (χ : DirichletCharacter ℂ (p ^ 2))
    {z : ZMod (p ^ 2)} (hz : reduction p z = 0) : χ z = 0 := by
  apply χ.map_nonunit
  intro hu
  have h := hu.map (reduction p)
  rw [hz] at h
  exact not_isUnit_zero h

omit [NeZero p] in
/-- The first-order character Taylor identity, without any choice of inverse lift. -/
lemma character_shift (χ : DirichletCharacter ℂ (p ^ 2)) (z : ZMod (p ^ 2))
    (hz : reduction p z ≠ 0) (b : ZMod p) :
    χ (z + principalIncrement p b) = χ z * principalAddChar χ (b / reduction p z) := by
  change _ = χ z * χ (1 + principalIncrement p (b / reduction p z))
  rw [← map_mul, mul_add, mul_one, mul_increment]
  congr 2
  field_simp

/-- A nonprimitive character modulo `p²` is trivial on principal units. -/
lemma principalAddChar_eq_one_of_not_primitive (ψ : DirichletCharacter ℂ (p ^ 2))
    (hψ : ¬ψ.IsPrimitive) : principalAddChar ψ = 1 := by
  have hp : p.Prime := Fact.out
  have hd : ψ.conductor ∣ p := by
    obtain ⟨k, hk, heq⟩ := (Nat.dvd_prime_pow hp).mp ψ.conductor_dvd_level
    have hk1 : k ≤ 1 := by
      have hne : k ≠ 2 := by intro h; apply hψ; rw [DirichletCharacter.IsPrimitive, heq, h]
      omega
    rw [heq]
    exact (pow_dvd_pow p hk1).trans (by simp)
  have hfac : ψ.FactorsThrough p :=
    (DirichletCharacter.mem_conductorSet_iff_conductor_dvd ψ
      (dvd_pow_self p (by decide : 2 ≠ 0))).mpr hd
  obtain ⟨hdiv, ψ₀, rfl⟩ := hfac
  ext x
  change (DirichletCharacter.changeLevel hdiv ψ₀) (principalUnit p x) = 1
  rw [DirichletCharacter.changeLevel_eq_cast_of_dvd]
  change ψ₀ (reduction p (1 + principalIncrement p x)) = 1
  simp

lemma stdAddChar_sum (k : ZMod p) :
    ∑ b : ZMod p, ZMod.stdAddChar (k * b) = if k = 0 then (p : ℂ) else 0 := by
  classical
  by_cases hk : k = 0
  · simp [hk]
  · have hne : (ZMod.stdAddChar (N := p)).mulShift k ≠ 1 :=
      ZMod.isPrimitive_stdAddChar p hk
    simpa [AddChar.mulShift_apply, hk] using AddChar.sum_eq_zero_of_ne_one hne

/-- The five multiplicative character factors occurring in the complete sum. -/
noncomputable def term (χ ψ : DirichletCharacter ℂ (p ^ 2)) (t u : ZMod (p ^ 2)) : ℂ :=
  χ t * conj (χ (t + 1)) * conj (χ u) * χ (u + 1) * ψ (u * t - 1)

/-- The residue pairs on which all factors can be nonzero. -/
def Good (a c : ZMod p) : Prop :=
  a ≠ 0 ∧ a + 1 ≠ 0 ∧ c ≠ 0 ∧ c + 1 ≠ 0 ∧ a * c - 1 ≠ 0

instance (a c : ZMod p) : Decidable (Good a c) := by
  unfold Good
  infer_instance

noncomputable def phase₁ (A B a c : ZMod p) : ZMod p :=
  A / a - A / (a + 1) + B * c / (a * c - 1)

noncomputable def phase₂ (A B a c : ZMod p) : ZMod p :=
  -(A / c) + A / (c + 1) + B * a / (a * c - 1)

lemma shifted_product (a b c d : ZMod p) :
    (liftDigit c + principalIncrement p d) * (liftDigit a + principalIncrement p b) - 1 =
      (liftDigit c * liftDigit a - 1) + principalIncrement p (c * b + a * d) := by
  rw [add_mul, mul_add, mul_add, principalIncrement_mul, mul_increment,
    mul_comm (principalIncrement p d), mul_increment]
  simp only [reduction_liftDigit, map_add]
  ring

lemma term_eq_zero_of_not_good (χ ψ : DirichletCharacter ℂ (p ^ 2))
    (a b c d : ZMod p) (h : ¬Good a c) :
    term χ ψ (liftDigit a + principalIncrement p b) (liftDigit c + principalIncrement p d) = 0 := by
  simp only [Good, not_and_or, ne_eq, not_not] at h
  rcases h with h | h | h | h | h
  · have hz := character_eq_zero_of_reduction_eq_zero χ
      (z := liftDigit a + principalIncrement p b) (by simpa using h)
    simp [term, hz]
  · have hz := character_eq_zero_of_reduction_eq_zero χ
      (z := liftDigit a + principalIncrement p b + 1) (by simpa using h)
    simp [term, hz]
  · have hz := character_eq_zero_of_reduction_eq_zero χ
      (z := liftDigit c + principalIncrement p d) (by simpa using h)
    simp [term, hz]
  · have hz := character_eq_zero_of_reduction_eq_zero χ
      (z := liftDigit c + principalIncrement p d + 1) (by simpa using h)
    simp [term, hz]
  · have hz := character_eq_zero_of_reduction_eq_zero ψ
      (z := (liftDigit c + principalIncrement p d) *
        (liftDigit a + principalIncrement p b) - 1) (by simpa [mul_comm] using h)
    simp [term, hz]

lemma term_digits (χ ψ : DirichletCharacter ℂ (p ^ 2)) (A B : ZMod p)
    (hA : ∀ x, principalAddChar χ x = ZMod.stdAddChar (A * x))
    (hB : ∀ x, principalAddChar ψ x = ZMod.stdAddChar (B * x))
    (a b c d : ZMod p) (hg : Good a c) :
    term χ ψ (liftDigit a + principalIncrement p b) (liftDigit c + principalIncrement p d) =
      term χ ψ (liftDigit a) (liftDigit c) *
        ZMod.stdAddChar (phase₁ A B a c * b + phase₂ A B a c * d) := by
  have ha : reduction p (liftDigit a) ≠ 0 := by simpa using hg.1
  have ha1 : reduction p (liftDigit a + 1) ≠ 0 := by simpa using hg.2.1
  have hc : reduction p (liftDigit c) ≠ 0 := by simpa using hg.2.2.1
  have hc1 : reduction p (liftDigit c + 1) ≠ 0 := by simpa using hg.2.2.2.1
  have hac : reduction p (liftDigit c * liftDigit a - 1) ≠ 0 := by
    simpa [mul_comm] using hg.2.2.2.2
  have hadd (z : ZMod (p ^ 2)) (x : ZMod p) :
      z + principalIncrement p x + 1 = (z + 1) + principalIncrement p x := by ring
  unfold term
  rw [hadd, hadd, shifted_product, character_shift χ _ ha,
    character_shift χ _ ha1, character_shift χ _ hc, character_shift χ _ hc1,
    character_shift ψ _ hac]
  simp only [hA, hB, map_mul, reduction_liftDigit, map_add, map_one, map_sub,
    ← AddChar.map_neg_eq_conj]
  have hphase : phase₁ A B a c * b + phase₂ A B a c * d =
      A * (b / a) + -(A * (b / (a + 1))) + -(A * (d / c)) +
        A * (d / (c + 1)) + B * ((c * b + a * d) / (c * a - 1)) := by
    dsimp [phase₁, phase₂]
    rw [mul_comm c a]
    ring
  rw [hphase]
  simp only [AddChar.map_add_eq_mul]
  ring

lemma sum_term_digits (χ ψ : DirichletCharacter ℂ (p ^ 2)) (A B : ZMod p)
    (hA : ∀ x, principalAddChar χ x = ZMod.stdAddChar (A * x))
    (hB : ∀ x, principalAddChar ψ x = ZMod.stdAddChar (B * x)) (a c : ZMod p) :
    ∑ b : ZMod p, ∑ d : ZMod p,
      term χ ψ (liftDigit a + principalIncrement p b) (liftDigit c + principalIncrement p d) =
      if Good a c ∧ phase₁ A B a c = 0 ∧ phase₂ A B a c = 0 then
        (p : ℂ)^2 * term χ ψ (liftDigit a) (liftDigit c) else 0 := by
  classical
  by_cases hg : Good a c
  · simp_rw [term_digits χ ψ A B hA hB a _ c _ hg, AddChar.map_add_eq_mul]
    simp_rw [← mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← Finset.mul_sum, stdAddChar_sum, stdAddChar_sum]
    split_ifs <;> simp_all [pow_two]
    all_goals ring
  · simp [term_eq_zero_of_not_good χ ψ a _ c _ hg, hg]

omit [NeZero p] in
lemma stationary_iff (A B a c : ZMod p) :
    Good a c ∧ phase₁ A B a c = 0 ∧ phase₂ A B a c = 0 ↔ StationaryPair A B a c := by
  by_cases hg : Good a c
  · have h₁ : phase₁ A B a c =
        (A * (a*c-1) + B*a*c*(a+1)) / (a*(a+1)*(a*c-1)) := by
      dsimp [phase₁]
      field_simp [hg.1, hg.2.1, hg.2.2.2.2]
      ring
    have h₂ : phase₂ A B a c =
        (-A * (a*c-1) + B*a*c*(c+1)) / (c*(c+1)*(a*c-1)) := by
      apply (eq_div_iff (mul_ne_zero (mul_ne_zero hg.2.2.1 hg.2.2.2.1) hg.2.2.2.2)).mpr
      dsimp [phase₂]
      field_simp [hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2]
      have hca : c*a-1 ≠ 0 := by simpa [mul_comm] using hg.2.2.2.2
      field_simp [hca]
      ring
    have hd₁ : a*(a+1)*(a*c-1) ≠ 0 := mul_ne_zero (mul_ne_zero hg.1 hg.2.1) hg.2.2.2.2
    have hd₂ : c*(c+1)*(a*c-1) ≠ 0 := mul_ne_zero (mul_ne_zero hg.2.2.1 hg.2.2.2.1) hg.2.2.2.2
    rw [h₁, h₂]
    simp only [div_eq_zero_iff, hd₁, hd₂, or_false]
    constructor
    · rintro ⟨_, h1, h2⟩
      refine ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2, ?_, ?_⟩
      · linear_combination h1
      · linear_combination -h2
    · intro h
      refine ⟨hg, ?_, ?_⟩
      · linear_combination h.2.2.2.2.2.1
      · linear_combination -h.2.2.2.2.2.2
  · constructor
    · exact fun h => (hg h.1).elim
    · intro h
      exact (hg ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩).elim

/-- Exact reduction of the complete sum to stationary residue pairs. -/
theorem localCharacterSum_eq_stationary (χ ψ : DirichletCharacter ℂ (p ^ 2)) (A B : ZMod p)
    (hA : ∀ x, principalAddChar χ x = ZMod.stdAddChar (A*x))
    (hB : ∀ x, principalAddChar ψ x = ZMod.stdAddChar (B*x)) :
    localCharacterSum χ ψ = (p : ℂ)^2 *
      ∑ ac ∈ Finset.univ.filter (fun ac : ZMod p × ZMod p => StationaryPair A B ac.1 ac.2),
        term χ ψ (liftDigit ac.1) (liftDigit ac.2) := by
  classical
  change (∑ t, ∑ u, term χ ψ t u) = _
  rw [sum_digits]
  simp_rw [sum_digits]
  have hreorder : (∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p, ∑ d : ZMod p,
      term χ ψ (liftDigit a + principalIncrement p b) (liftDigit c + principalIncrement p d)) =
      ∑ a : ZMod p, ∑ c : ZMod p, ∑ b : ZMod p, ∑ d : ZMod p,
      term χ ψ (liftDigit a + principalIncrement p b) (liftDigit c + principalIncrement p d) := by
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
  rw [hreorder]
  simp_rw [sum_term_digits χ ψ A B hA hB, stationary_iff]
  rw [Finset.mul_sum, Finset.sum_filter, Fintype.sum_prod_type]

omit [NeZero p] [Fact p.Prime] in
lemma norm_term_le_one (χ ψ : DirichletCharacter ℂ (p ^ 2)) (t u : ZMod (p ^ 2)) :
    ‖term χ ψ t u‖ ≤ 1 := by
  simp only [term, norm_mul, norm_conj]
  have hm {x y : ℝ} (hx : x ≤ 1) (hy0 : 0 ≤ y) (hy : y ≤ 1) : x*y ≤ 1 :=
    (mul_le_mul_of_nonneg_right hx hy0).trans (by simpa using hy)
  exact hm (hm (hm (hm (χ.norm_le_one _) (norm_nonneg _) (χ.norm_le_one _))
    (norm_nonneg _) (χ.norm_le_one _)) (norm_nonneg _) (χ.norm_le_one _))
    (norm_nonneg _) (ψ.norm_le_one _)

/-- The prime-square complete character-sum estimate, including the prime two. -/
theorem norm_localCharacterSum_le_twice_prime_sq (χ ψ : DirichletCharacter ℂ (p ^ 2))
    (hχ : χ.IsPrimitive) : ‖localCharacterSum χ ψ‖ ≤ 2 * (p : ℝ)^2 := by
  classical
  obtain ⟨A,hA⟩ := exists_stdAddChar_parameter (principalAddChar χ)
  obtain ⟨B,hB⟩ := exists_stdAddChar_parameter (principalAddChar ψ)
  have hA0 : A ≠ 0 := by
    intro h0
    apply principalAddChar_ne_one_of_isPrimitive (Fact.out : p.Prime) χ hχ
    ext x
    simp [hA, h0]
  rw [localCharacterSum_eq_stationary χ ψ A B hA hB, norm_mul, norm_pow, Complex.norm_natCast]
  have hcard := card_stationaryPairs_le_two A B hA0
  have hsum : ‖∑ ac ∈ Finset.univ.filter (fun ac : ZMod p × ZMod p => StationaryPair A B ac.1 ac.2),
      term χ ψ (liftDigit ac.1) (liftDigit ac.2)‖ ≤ 2 := by
    calc
      _ ≤ ∑ ac ∈ Finset.univ.filter (fun ac : ZMod p × ZMod p => StationaryPair A B ac.1 ac.2),
          (1 : ℝ) := norm_sum_le_of_le _ (fun ac _ => norm_term_le_one χ ψ _ _)
      _ ≤ 2 := by simpa using (show ((Finset.univ.filter
          (fun ac : ZMod p × ZMod p => StationaryPair A B ac.1 ac.2)).card : ℝ) ≤ 2 from by exact_mod_cast hcard)
  nlinarith [sq_nonneg (p : ℝ)]

/-- Cancellation is total when the second character is imprimitive. -/
theorem localCharacterSum_eq_zero_of_not_primitive (χ ψ : DirichletCharacter ℂ (p ^ 2))
    (hχ : χ.IsPrimitive) (hψ : ¬ψ.IsPrimitive) : localCharacterSum χ ψ = 0 := by
  classical
  obtain ⟨A,hA⟩ := exists_stdAddChar_parameter (principalAddChar χ)
  have hA0 : A ≠ 0 := by
    intro h0
    apply principalAddChar_ne_one_of_isPrimitive (Fact.out : p.Prime) χ hχ
    ext x
    simp [hA,h0]
  have hB : ∀x:ZMod p, principalAddChar ψ x = ZMod.stdAddChar (0*x) := by
    simp [principalAddChar_eq_one_of_not_primitive ψ hψ]
  rw [localCharacterSum_eq_stationary χ ψ A 0 hA hB]
  have hempty : Finset.univ.filter
      (fun ac : ZMod p × ZMod p => StationaryPair A 0 ac.1 ac.2) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro ac hac
    exact (Finset.mem_filter.mp hac).2.parameter_ne_zero hA0 rfl
  simp [hempty]

end PrimeSquare
end DirichletWeylBound
