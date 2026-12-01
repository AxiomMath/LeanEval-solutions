module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinMoebiusIndicator
public import LeanEval.DirichletWeyl.WeylBoundDraft.KloostermanPoisson

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.EisensteinTwistedRamanujan

open Complex ArithmeticFunction CompleteCharacterSum EisensteinResidueSums EisensteinMoebiusIndicator

/-- The genuine character-weighted Ramanujan sum at the actual larger modulus. -/
def ramanujan {q r : ℕ} [NeZero q] [NeZero r] (θ : DirichletCharacter ℂ q) (n : ℤ) : ℂ :=
  ∑ a : (ZMod (q*r))ˣ, θ (toModulus q r a) * ZMod.stdAddChar ((n : ZMod (q*r))*(a : ZMod (q*r)))

theorem twistedKloosterman_eq_ramanujan {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (n : ℤ) :
    KloostermanPoisson.twistedKloosterman (r := r) χ (n : ZMod (q*r)) 0 =
      ramanujan (r := r) (χ^2) n := by
  simp only [KloostermanPoisson.twistedKloosterman,ramanujan,zero_mul,add_zero,
    MulChar.pow_apply' _ two_ne_zero]

/-- Inserting Mobius inversion leaves an unrestricted complete residue sum. -/
theorem ramanujan_moebius {q r : ℕ} [NeZero q] [NeZero r]
    (θ : DirichletCharacter ℂ q) (n : ℤ) :
    ramanujan (r := r) θ n = ∑ k ∈ r.divisors, (moebius k : ℂ) *
      ∑ a ∈ Finset.range (q*r), if k ∣ a then
        θ (a : ZMod q)*ZMod.stdAddChar ((n : ZMod (q*r))*(a : ZMod (q*r))) else 0 := by
  classical
  rw [ramanujan,sum_units_eq_indicator (q*r) (fun a => θ (toModulus q r a)*
    ZMod.stdAddChar ((n : ZMod (q*r))*a)),sum_zmod_eq_range]
  simp only [map_natCast]
  calc
    (∑ a ∈ Finset.range (q*r), if IsUnit (a : ZMod (q*r)) then
      θ (a : ZMod q)*ZMod.stdAddChar ((n : ZMod (q*r))*(a : ZMod (q*r))) else 0) =
      ∑ a ∈ Finset.range (q*r),
        (θ (a : ZMod q)*(∑ k ∈ r.divisors, if k ∣ a then (moebius k : ℂ) else 0)) *
          ZMod.stdAddChar ((n : ZMod (q*r))*(a : ZMod (q*r))) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [← character_unit_indicator θ a]
      split_ifs <;> simp
    _ = _ := by
      simp_rw [Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro a ha
      split_ifs <;> ring

/-- Reindexing multiples cancels their common factor in the standard additive character. -/
theorem restricted_sum {q r k : ℕ} [NeZero q] [NeZero r]
    (θ : DirichletCharacter ℂ q) (n : ℤ) (hk : k ∣ r) (hk0 : k ≠ 0) :
    (∑ a ∈ Finset.range (q*r), if k ∣ a then
      θ (a : ZMod q)*ZMod.stdAddChar ((n : ZMod (q*r))*(a : ZMod (q*r))) else 0) =
      θ (k : ZMod q)*(if r/k ∣ n.natAbs then
        ((r/k : ℕ) : ℂ)*gaussTransform θ (n/((r/k : ℕ) : ℤ)) else 0) := by
  classical
  let : NeZero k := ⟨hk0⟩
  have hpos : 0 < r/k := Nat.div_pos (Nat.le_of_dvd (NeZero.pos r) hk) (Nat.pos_of_ne_zero hk0)
  let : NeZero (r/k) := ⟨hpos.ne'⟩
  have he : k*(q*(r/k)) = q*r := by
    rw [mul_left_comm,Nat.mul_div_cancel' hk]
  have hf : (q*(r/k))*k = q*r := by rw [mul_comm,he]
  have hs := sum_range_multiples (q*(r/k)) k (NeZero.pos k)
    (fun a => θ (a : ZMod q)*ZMod.stdAddChar ((n : ZMod (q*r))*(a : ZMod (q*r))))
  rw [he] at hs
  rw [hs]
  have hc (b : ℕ) : ZMod.stdAddChar ((n : ZMod (q*r))*((k*b : ℕ) : ZMod (q*r))) =
      ZMod.stdAddChar ((n : ZMod (q*(r/k)))*(b : ZMod (q*(r/k)))) := by
    have hb : (n : ZMod (q*r))*((k*b : ℕ) : ZMod (q*r)) =
        ((n*(b : ℤ)*(k : ℤ) : ℤ) : ZMod (q*r)) := by push_cast; ring
    have hb' : (n : ZMod (q*(r/k)))*(b : ZMod (q*(r/k))) =
        ((n*(b : ℤ) : ℤ) : ZMod (q*(r/k))) := by push_cast; rfl
    rw [hb,hb',ZMod.stdAddChar_coe,ZMod.stdAddChar_coe]
    push_cast
    congr 1
    have hR : (r : ℂ) = ((r/k : ℕ) : ℂ)*(k : ℂ) := by
      exact_mod_cast (Nat.div_mul_cancel hk).symm
    rw [hR]
    have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk0
    have hrk : ((r/k : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp
  simp_rw [hc,Nat.cast_mul,map_mul,mul_assoc]
  rw [← Finset.mul_sum]
  have hi := inducedFourier_formula (r := r/k) θ n
  rw [inducedFourier,sum_zmod_eq_range] at hi
  simp only [map_natCast] at hi
  rw [← hi]

/-- Exact finite divisor evaluation, valid for both signs and every square character. -/
theorem ramanujan_divisor_formula {q r : ℕ} [NeZero q] [NeZero r]
    (θ : DirichletCharacter ℂ q) (n : ℤ) :
    ramanujan (r := r) θ n = ∑ ell ∈ r.divisors, if ell ∣ n.natAbs then
      (ell : ℂ)*gaussTransform θ (n/(ell : ℤ))*(moebius (r/ell) : ℂ)*θ ((r/ell : ℕ) : ZMod q)
      else 0 := by
  classical
  rw [ramanujan_moebius]
  have hsum : (∑ k ∈ r.divisors, (moebius k : ℂ) *
      ∑ a ∈ Finset.range (q*r), if k ∣ a then
        θ (a : ZMod q)*ZMod.stdAddChar ((n : ZMod (q*r))*(a : ZMod (q*r))) else 0) =
      ∑ k ∈ r.divisors, (moebius k : ℂ)*θ (k : ZMod q)*
        (if r/k ∣ n.natAbs then ((r/k : ℕ) : ℂ)*gaussTransform θ (n/((r/k : ℕ) : ℤ)) else 0) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [restricted_sum θ n (Nat.dvd_of_mem_divisors hk) (Nat.pos_of_mem_divisors hk).ne']
    ring
  rw [hsum]
  rw [← Nat.sum_divisorsAntidiagonal (fun k ell => (moebius k : ℂ)*θ (k : ZMod q)*
      (if ell ∣ n.natAbs then (ell : ℂ)*gaussTransform θ (n/(ell : ℤ)) else 0)),
    Nat.sum_divisorsAntidiagonal' (fun k ell => (moebius k : ℂ)*θ (k : ZMod q)*
      (if ell ∣ n.natAbs then (ell : ℂ)*gaussTransform θ (n/(ell : ℤ)) else 0))]
  apply Finset.sum_congr rfl
  intro ell hell
  split_ifs <;> ring

theorem twistedKloosterman_divisor_formula {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (n : ℤ) :
    KloostermanPoisson.twistedKloosterman (r := r) χ (n : ZMod (q*r)) 0 =
      ∑ ell ∈ r.divisors, if ell ∣ n.natAbs then
        (ell : ℂ)*gaussTransform (fun a : ZMod q => (χ^2) a) (n/(ell : ℤ))*(moebius (r/ell) : ℂ)*(χ^2) ((r/ell : ℕ) : ZMod q)
        else 0 := by
  rw [twistedKloosterman_eq_ramanujan,ramanujan_divisor_formula]

end DirichletWeylBound.EisensteinTwistedRamanujan
