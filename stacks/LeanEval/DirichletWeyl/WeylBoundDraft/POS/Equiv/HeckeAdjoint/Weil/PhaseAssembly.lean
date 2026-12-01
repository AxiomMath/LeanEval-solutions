module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.Zeta4
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.PhaseNorm
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.GaussSign

set_option maxSynthPendingDepth 3

/-!
# Weil D2, assembly from the multiplier lemma: `coset_phase_of_wm`

`coset_phase_general` (CosetPhase.lean) follows from the Weil multiplier lemma `WM` (BLUEPRINT-POS-PHASE L6,
taken as hypothesis
`hWM`), the Gauss sign (`gaussP_sign`), the modulus half (`coset_phase_norm`) and Jacobi-symbol
bookkeeping
for the three coset types (shift → shift, shift → twist, twist → shift).
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Equiv
open UpperHalfPlane RapidPeterssonPairing
open scoped MatrixGroups
open TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates TernaryThetaAffineSourceSpace
  TernaryThetaRectangularVectorPhase

namespace Weil

variable {N : ℕ} [NeZero N] (p : ℕ) [Fact p.Prime] (h : p.Coprime (2 * N))

include h in
/-- The entries of `g'` (lower-left positive) in the three non-trivial coset types. -/
lemma phase_data (c c' : Coset p) (hc1 : c ≠ .dil) (hc2 : c ≠ .shift 0) (hc3 : c ≠ .twist 0)
    (g' : SL(2, ℤ))
    (hg' : ∀ τ : ℍ, Coset.point p N c (ModularGroup.S • τ) = g' • Coset.point p N c' τ)
    (hpos : 0 < g' 1 0) :
    (∃ b b', c = .shift b ∧ c' = .shift b' ∧ g' 1 0 = (p : ℤ) ^ 2 ∧
        g' 1 1 = -((4 * (N : ℤ)) ^ 2 * (b'.val : ℤ))) ∨
    (∃ b k', c = .shift b ∧ c' = .twist k' ∧ g' 1 0 = p ∧
        g' 1 1 = -((4 * (N : ℤ)) ^ 2 * (k'.val : ℤ))) ∨
    (∃ k b', c = .twist k ∧ c' = .shift b' ∧ g' 1 0 = p ∧ g' 0 0 = (4 * (N : ℤ)) ^ 2 * (k.val : ℤ) ∧
        g' 1 1 * p = -((4 * (N : ℤ)) ^ 2 * (b'.val : ℤ))) := by
  obtain ⟨g'', -, hsgn, e⟩ := exists_sl_of_point_S (p := p) (N := N) c c' g' hg'
  obtain ⟨hshape, -, -⟩ := coset_shape p h c c' hc1 hc2 hc3 g'' e
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h10 : 0 < g'' 1 0 := by
    rcases hshape with ⟨_, _, _, _, h1⟩ | ⟨_, _, _, _, h1⟩ | ⟨_, _, _, _,
        h1⟩ <;> rw [h1] <;> positivity
  have hgg : ∀ i j, g'' i j = g' i j := by
    rcases hsgn with h1 | h1
    · intro i j; exact congrFun (congrFun h1 i) j
    · exfalso
      have := congrFun (congrFun h1 1) 0
      simp at this
      omega
  have hcast : ∀ {q : ℕ} [NeZero q] (x : ZMod q), (x.cast : ℤ) = (x.val : ℤ) := fun x =>
      ZMod.cast_eq_val x
  have e00 := congrFun (congrFun e 0) 0
  have e10 := congrFun (congrFun e 1) 0
  have e11 := congrFun (congrFun e 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Coset.mat_one_zero, mul_zero,
      add_zero] at e00 e10 e11
  have hS : (ModularGroup.S : SL(2, ℤ)).1 = !![0, -1; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hS] at e00 e10 e11
  rcases hshape with ⟨b, b', rfl, rfl, h1⟩ | ⟨b, k', rfl, rfl, h1⟩ | ⟨k, b', rfl, rfl, h1⟩
  · left
    refine ⟨b, b', rfl, rfl, by rw [← hgg, h1], ?_⟩
    simp only [Fin.isValue, Coset.mat, ZMod.natCast_val, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero, Int.reduceNeg, mul_neg,
        mul_one, neg_zero, mul_zero, add_zero] at e11
    simp only [hcast] at e11
    rw [← hgg]
    rw [h1] at e11
    have : (p : ℤ) ^ 2 * (g'' 1 1 + (4 * (N : ℤ)) ^ 2 * (b'.val : ℤ)) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left (by positivity)
    linarith
  · right; left
    refine ⟨b, k', rfl, rfl, by rw [← hgg, h1], ?_⟩
    simp only [Fin.isValue, Coset.mat, ZMod.natCast_val, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero, Int.reduceNeg, mul_neg,
        mul_one, neg_zero, mul_zero, add_zero] at e11
    simp only [hcast] at e11
    rw [← hgg]
    rw [h1] at e11
    have : (p : ℤ) * (g'' 1 1 + (4 * (N : ℤ)) ^ 2 * (k'.val : ℤ)) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left (by positivity)
    linarith
  · right; right
    refine ⟨k, b', rfl, rfl, by rw [← hgg, h1], ?_, ?_⟩
    · simp [Coset.mat] at e00
      simp only [hcast] at e00
      rw [← hgg]
      linarith
    · simp only [Fin.isValue, Coset.mat, ZMod.natCast_val, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero, Int.reduceNeg,
          mul_neg, mul_one, neg_zero, mul_zero, add_zero] at e11
      simp only [hcast] at e11
      rw [← hgg]
      rw [h1] at e11
      have : (p : ℤ) * (g'' 1 1 * p + (4 * (N : ℤ)) ^ 2 * (b'.val : ℤ)) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_left (by positivity)
      linarith

/-! ### Jacobi symbol bookkeeping -/

omit [NeZero N] in
include h in
lemma prime_odd_of_cop : p % 2 = 1 := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by
    rintro rfl
    have := Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 N) h
    simp at this
  have := hp.eq_one_or_self_of_dvd 2
  rcases hp.eq_two_or_odd with h2 | h2
  · exact absurd h2 hp2
  · exact h2

omit [NeZero N] in
include h in
lemma jacobi_fourN_sq : jacobiSym ((4 * (N : ℤ)) ^ 2) p = 1 := by
  apply jacobiSym.sq_one'
  have h4 : p.Coprime (4 * N) := by
    have : 4 * N = 2 * (2 * N) := by ring
    rw [this]
    exact Nat.Coprime.mul_right (Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 N) h) h
  have : (4 * (N : ℤ)) = ((4 * N : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.gcd_natCast_natCast]
  exact h4.symm

omit [NeZero N] in
lemma jacobi_eq_chi (x : ZMod p) : jacobiSym (x.val : ℤ) p = quadraticChar (ZMod p) x := by
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  unfold legendreSym
  simp

omit [NeZero N] in
include h in
/-- Gauss sign data: `p ≡ 1 (4)` or `p ≡ 3 (4)`. -/
lemma gauss_cases : (p % 4 = 1 ∧ gaussP p = (Real.sqrt p : ℂ) ∧
      Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) * zeta4 (p : ℤ) = 1 ∧ ZMod.χ₄ (p : ZMod 4) = 1) ∨
    (p % 4 = 3 ∧ gaussP p = Complex.I * (Real.sqrt p : ℂ) ∧
      Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) * zeta4 (p : ℤ) = Complex.I ∧
          ZMod.χ₄ (p : ZMod 4) = -1) := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    have := Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 N) h
    simp at this
  have ho := prime_odd_of_cop p h
  have hs := gaussP_sign p hp2
  have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases h4 with h4 | h4
  · left
    refine ⟨h4, by rw [hs, ite_eq_left h4], exp_pi_div_four_mul_zeta4_one (by omega),
      ZMod.χ₄_nat_one_mod_four h4⟩
  · right
    refine ⟨h4, by rw [hs, ite_eq_right (by omega)], exp_pi_div_four_mul_zeta4_three (by omega),
      ZMod.χ₄_nat_three_mod_four h4⟩

/-! ### The phase of `ε·J·ζ₄·conj(c_b)·coeff_c` per coset type -/

omit [NeZero N] in
include h in
/-- shift → shift: `F = 1`. -/
lemma phase_ss (b : Bool) (b0 b1 : ZMod (p ^ 2)) (g' : SL(2, ℤ))
    (hdet : g' 0 0 * g' 1 1 - g' 0 1 * g' 1 0 = 1) (h10 : g' 1 0 = (p : ℤ) ^ 2) :
    ∃ t : ℝ, 0 < t ∧ ((jacobiSym (g' 1 1) (g' 1 0).natAbs : ℤ) : ℂ) *
        (Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) * zeta4 (g' 1 0)) *
            Coset.coeff p b (.shift b0) =
      t * Coset.coeff p b (.shift b1) := by
  refine ⟨1, one_pos, ?_⟩
  have hn : (g' 1 0).natAbs = p ^ 2 := by rw [h10]; simp
  have hJ : jacobiSym (g' 1 1) (p ^ 2) = 1 := by
    rw [jacobiSym.pow_right]
    have hc : IsCoprime (g' 1 1) (p : ℤ) :=
      ⟨g' 0 0, -(g' 0 1 * p), by rw [h10] at hdet; linear_combination hdet⟩
    rw [jacobiSym.sq_one (Int.isCoprime_iff_gcd_eq_one.mp hc)]
  have ho := prime_odd_of_cop p h
  have h4 : ((p : ℤ) ^ 2) % 4 = 1 := by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, (p : ℤ) = 2 * m + 1 := ⟨((p : ℤ) - 1) / 2, by omega⟩
    have : (2 * m + 1) ^ 2 = 1 + 4 * (m ^ 2 + m) := by ring
    rw [hm, this]
    generalize m ^ 2 + m = q
    omega
  rw [hn, h10, hJ, exp_pi_div_four_mul_zeta4_one h4]
  simp [Coset.coeff]

omit [NeZero N] in
include h in
/-- shift → twist: `F = 1` (Gauss sign). -/
lemma phase_st (b : Bool) (b0 : ZMod (p ^ 2)) (k' : ZMod p) (g' : SL(2, ℤ))
    (h10 : g' 1 0 = p) (h11 : g' 1 1 = -((4 * (N : ℤ)) ^ 2 * (k'.val : ℤ))) :
    ∃ t : ℝ, 0 < t ∧ ((jacobiSym (g' 1 1) (g' 1 0).natAbs : ℤ) : ℂ) *
        (Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) * zeta4 (g' 1 0)) *
            Coset.coeff p b (.shift b0) =
      t * Coset.coeff p b (.twist k') := by
  have hn : (g' 1 0).natAbs = p := by rw [h10]; simp
  have hodd : Odd p := Nat.odd_iff.mpr (prime_odd_of_cop p h)
  have hJ : jacobiSym (g' 1 1) p = ZMod.χ₄ (p : ZMod 4) * quadraticChar (ZMod p) k' := by
    rw [h11, jacobiSym.neg _ hodd, jacobiSym.mul_left, jacobi_fourN_sq p h, one_mul, jacobi_eq_chi]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs0 : (Real.sqrt p : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hp0).ne'
  have hp0' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  rw [hn, h10, hJ]
  rcases gauss_cases p h with ⟨-, hG, hθ, hχ⟩ | ⟨-, hG, hθ, hχ⟩
  · rw [hχ]
    have hθ' : Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) * zeta4 ((p : ℕ) : ℤ) = 1 := hθ
    rw [hθ']
    cases b
    · refine ⟨Real.sqrt p * (p : ℝ)⁻¹, mul_pos (Real.sqrt_pos.mpr hp0) (inv_pos.mpr hp0), ?_⟩
      simp only [Coset.coeff, twistWeight, hG]
      push_cast
      field_simp
    · refine ⟨Real.sqrt p, Real.sqrt_pos.mpr hp0, ?_⟩
      simp only [Coset.coeff, twistWeight, hG]
      push_cast
      field_simp
  · rw [hχ]
    have hθ' : Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) * zeta4 ((p : ℕ) : ℤ) = Complex.I := hθ
    rw [hθ']
    cases b
    · refine ⟨Real.sqrt p * (p : ℝ)⁻¹, mul_pos (Real.sqrt_pos.mpr hp0) (inv_pos.mpr hp0), ?_⟩
      simp only [Coset.coeff, twistWeight, hG]
      push_cast
      field_simp
      rw [Complex.I_sq]; ring
    · refine ⟨Real.sqrt p, Real.sqrt_pos.mpr hp0, ?_⟩
      simp only [Coset.coeff, twistWeight, hG]
      push_cast
      field_simp
      rw [Complex.I_sq]; ring

omit [NeZero N] in
include h in
/-- twist → shift: `F = 1` (Gauss sign, `det = 1`). -/
lemma phase_ts (b : Bool) (k : ZMod p) (b1 : ZMod (p ^ 2)) (g' : SL(2, ℤ))
    (hdet : g' 0 0 * g' 1 1 - g' 0 1 * g' 1 0 = 1)
    (h10 : g' 1 0 = p) (h00 : g' 0 0 = (4 * (N : ℤ)) ^ 2 * (k.val : ℤ)) :
    ∃ t : ℝ, 0 < t ∧ ((jacobiSym (g' 1 1) (g' 1 0).natAbs : ℤ) : ℂ) *
        (Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) * zeta4 (g' 1 0)) *
            Coset.coeff p b (.twist k) =
      t * Coset.coeff p b (.shift b1) := by
  have hn : (g' 1 0).natAbs = p := by rw [h10]; simp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs0 : (Real.sqrt p : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hp0).ne'
  have hp0' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  -- `J(d | p) = χ(k)`
  have hJ : jacobiSym (g' 1 1) p = quadraticChar (ZMod p) k ∧
      quadraticChar (ZMod p) k * quadraticChar (ZMod p) k = 1 := by
    have h1 : jacobiSym ((4 * (N : ℤ)) ^ 2 * (k.val : ℤ)) p * jacobiSym (g' 1 1) p = 1 := by
      rw [← jacobiSym.mul_left, ← h00]
      have e : g' 0 0 * g' 1 1 = 1 + g' 0 1 * p := by rw [h10] at hdet; linarith
      have hmod : (g' 0 0 * g' 1 1) % (p : ℤ) = 1 % (p : ℤ) := by
        rw [e, Int.add_mul_emod_self_right]
      rw [jacobiSym.mod_left' hmod, jacobiSym.one_left]
    rw [jacobiSym.mul_left, jacobi_fourN_sq p h, one_mul, jacobi_eq_chi] at h1
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h3, h2]; exact ⟨rfl, by norm_num⟩
    · rw [h3, h2]; exact ⟨rfl, by norm_num⟩
  obtain ⟨hJ1, hJ2⟩ := hJ
  have hJ2' : ((quadraticChar (ZMod p) k : ℤ) : ℂ) * ((quadraticChar (ZMod p) k : ℤ) : ℂ) = 1 := by
    exact_mod_cast hJ2
  rw [hn, h10, hJ1]
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hpi : 0 < (p : ℝ)⁻¹ := inv_pos.mpr hp0
  rcases gauss_cases p h with ⟨-, hG, hθ, -⟩ | ⟨-, hG, hθ, -⟩
  · have hθ' : Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) * zeta4 ((p : ℕ) : ℤ) = 1 := hθ
    rw [hθ']
    cases b
    · refine ⟨(Real.sqrt p * (p : ℝ)⁻¹)⁻¹, inv_pos.mpr (mul_pos hsp hpi), ?_⟩
      simp only [Coset.coeff, twistWeight, hG, Bool.false_eq_true, ↓reduceIte]
      push_cast
      generalize ((quadraticChar (ZMod p) k : ℤ) : ℂ) = χ at hJ2' ⊢
      field_simp
      linear_combination hJ2'
    · refine ⟨(Real.sqrt p)⁻¹, inv_pos.mpr hsp, ?_⟩
      simp only [Coset.coeff, twistWeight, hG, ↓reduceIte]
      push_cast
      generalize ((quadraticChar (ZMod p) k : ℤ) : ℂ) = χ at hJ2' ⊢
      field_simp
      linear_combination hJ2'
  · have hθ' : Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) * zeta4 ((p : ℕ) : ℤ) = Complex.I := hθ
    rw [hθ']
    cases b
    · refine ⟨(Real.sqrt p * (p : ℝ)⁻¹)⁻¹, inv_pos.mpr (mul_pos hsp hpi), ?_⟩
      simp only [Coset.coeff, twistWeight, hG, Bool.false_eq_true, ↓reduceIte]
      push_cast
      generalize ((quadraticChar (ZMod p) k : ℤ) : ℂ) = χ at hJ2' ⊢
      field_simp
      linear_combination hJ2'
    · refine ⟨(Real.sqrt p)⁻¹, inv_pos.mpr hsp, ?_⟩
      simp only [Coset.coeff, twistWeight, hG, ↓reduceIte]
      push_cast
      generalize ((quadraticChar (ZMod p) k : ℤ) : ℂ) = χ at hJ2' ⊢
      field_simp
      linear_combination hJ2'

/-! ### Coordinates of the points and the denominator `c σ + d = ρ τ` -/

lemma point_shift_coe (b' : ZMod (p ^ 2)) (τ : ℍ) :
    ((Coset.point p N (.shift b') τ : ℍ) : ℂ) =
      ((τ : ℂ) + (b'.val : ℂ) * (4 * (N : ℂ)) ^ 2) / ((p : ℂ) ^ 2) := by
  have := FullThetaPrimeFilter.target_coe (N := N) (p ^ 2) b' τ
  simpa [Coset.point] using this

lemma point_twist_coe (k' : ZMod p) (τ : ℍ) :
    ((Coset.point p N (.twist k') τ : ℍ) : ℂ) = (τ : ℂ) + (k'.val : ℂ) * (4 * (N : ℂ)) ^ 2 /
        (p : ℂ) := by
  have : ((Coset.point p N (.twist k') τ : ℍ) : ℂ) = (τ : ℂ) + ((twistShift p N k' : ℝ) : ℂ) := rfl
  rw [this, twistShift]; push_cast; ring

include h in
/-- Everything needed from the shape of `g'`: the denominator `c σ + d = ρ τ` with `ρ > 0`
and the phase of `J(d | c) · exp(iπ/4) ζ₄(c) · coeff_c` against `coeff_{c'}`. -/
lemma phase_pack (b : Bool) (c c' : Coset p) (hc1 : c ≠ .dil) (hc2 : c ≠ .shift 0) (hc3 : c ≠
    .twist 0)
    (g' : SL(2, ℤ))
    (hg' : ∀ τ : ℍ, Coset.point p N c (ModularGroup.S • τ) = g' • Coset.point p N c' τ)
    (hpos : 0 < g' 1 0) (τ : ℍ) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ((g' 1 0 : ℂ) * (Coset.point p N c' τ : ℂ) + (g' 1 1 : ℂ)) = (ρ : ℂ) * (τ : ℂ) ∧
      ∃ t : ℝ, 0 < t ∧ ((jacobiSym (g' 1 1) (g' 1 0).natAbs : ℤ) : ℂ) *
        (Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) * zeta4 (g' 1 0)) * Coset.coeff p b c =
          t * Coset.coeff p b c' := by
  have hdet : g' 0 0 * g' 1 1 - g' 0 1 * g' 1 0 = 1 := by
    have := g'.det_coe
    rw [Matrix.det_fin_two] at this
    exact this
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp0' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  rcases phase_data p h c c' hc1 hc2 hc3 g' hg' hpos with
    ⟨b0, b1, rfl, rfl, h10, h11⟩ | ⟨b0, k', rfl, rfl, h10, h11⟩ | ⟨k, b1, rfl, rfl, h10, h00, h11⟩
  · refine ⟨1, one_pos, ?_, phase_ss p h b b0 b1 g' hdet h10⟩
    rw [point_shift_coe, h10, h11]
    push_cast
    field_simp
    ring
  · refine ⟨p, hp0, ?_, phase_st p h b b0 k' g' h10 h11⟩
    rw [point_twist_coe, h10, h11]
    push_cast
    field_simp
    ring
  · refine ⟨(p : ℝ)⁻¹, inv_pos.mpr hp0, ?_, phase_ts p h b k b1 g' hdet h10 h00⟩
    rw [point_shift_coe, h10]
    have hC : (g' 1 1 : ℂ) * p = -((4 * (N : ℂ)) ^ 2 * (b1.val : ℂ)) := by exact_mod_cast h11
    push_cast
    field_simp
    linear_combination hC

/-! ### Assembly -/

omit [Fact p.Prime] in
lemma cpow_expB_ofReal (b : Bool) {ρ : ℝ} (hρ : 0 < ρ) : ∃ s : ℝ,
    0 < s ∧ (ρ : ℂ) ^ expB b = (s : ℂ) := by
  have he : expB b = (((if b then (-1 / 2 : ℝ) else 1 / 2 : ℝ)) : ℂ) := by
    cases b <;> simp [expB]
  refine ⟨ρ ^ (if b then (-1 / 2 : ℝ) else 1 / 2), Real.rpow_pos_of_pos hρ _, ?_⟩
  rw [he]
  exact (Complex.ofReal_cpow hρ.le _).symm

omit [Fact p.Prime] in
lemma ofReal_mul_cpow {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : z ≠ 0) (e : ℂ) :
    ((ρ : ℂ) * z) ^ e = (ρ : ℂ) ^ e * z ^ e := by
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hρ' hz), Complex.log_ofReal_mul hρ hz,
    Complex.cpow_def_of_ne_zero hρ', Complex.cpow_def_of_ne_zero hz, ← Complex.ofReal_log hρ.le,
    ← Complex.exp_add]
  congr 1; ring

include h in
/-- **D2 from the Weil multiplier lemma.**  `coset_phase_general` (CosetPhase.lean) with the multiplier lemma
`WM`
(BLUEPRINT-POS-PHASE L6, for the given word `w`) as the hypothesis `hWM`.  The proof reduces, via
`hWM`, `sFactor_cpow`,
the denominator identity `c σ + d = ρ τ` and `coset_phase_norm`, to a unit-phase computation per
coset type
(`phase_ss`, `phase_st`, `phase_ts`: Jacobi symbols, Gauss sign `gaussP_sign`, `det g' = 1`). -/
theorem coset_phase_of_wm (b : Bool) (c c' : Coset p) (hc1 : c ≠ .dil) (hc2 : c ≠ .shift 0)
    (hc3 : c ≠ .twist 0) (hc' : c' = Coset.act p N h ModularGroup.S c) (g' : SL(2, ℤ))
    (hg' : ∀ τ : ℍ, Coset.point p N c (ModularGroup.S • τ) = g' • Coset.point p N c' τ)
    (w : List Letter) (hw : wordMat w = g') (hpos : 0 < g' 1 0) (lam : ℂ)
    (hlam : lam = kapEps N w (epsOf b) * (Fintype.card (Residues (width N) (period N)) : ℂ))
    (hWM : ∀ σ : ℍ, ∃ r : ℝ, 0 < r ∧
      kapEps N w (epsOf b) * wordJ N b w σ * (TernaryThetaAffineSourceUnitary.normalizer N : ℂ) ^
          (w.count Letter.sL) =
        r * epsOf b * (jacobiSym (g' 1 1) (g' 1 0).natAbs : ℂ) * zeta4 (g' 1 0) *
          ((g' 1 0 : ℂ) * σ + g' 1 1) ^ (expB b))
    (τ : ℍ) :
    (weight b (TernaryThetaFourierInversion.inverted τ) : ℂ) * Coset.coeff p b c *
        wordJ N b w (Coset.point p N c' τ) * star (sFactor N b τ) * lam =
      (weight b τ : ℂ) * Coset.coeff p b c' := by
  classical
  have hε : epsOf b = 1 ∨ epsOf b = -1 := by cases b <;> simp [epsOf]
  obtain ⟨lam0, hlam0, -, hint⟩ := coset_intertwine p h (epsOf b) hε c c' hc1 hc2 hc3 hc' g' hg' w
      hw
  have hlamEq : lam0 = lam := by rw [hlam0, hlam, ite_eq_left hpos, mul_one]
  rw [hlamEq] at hint
  have hnorm := coset_phase_norm p h b c c' hc1 hc2 hc3 hc' g' hg' w hw lam hint τ
  have hp2 : p ≠ 2 := by
    rintro rfl
    have := Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 N) h
    simp at this
  have hc'3 := ne_twist_zero_of_act p h c c' hc3 g' hg'
  set σ := Coset.point p N c' τ with hσ
  obtain ⟨r, hr, hW⟩ := hWM σ
  obtain ⟨ρ, hρ, hden, t, ht, hph⟩ := phase_pack p h b c c' hc1 hc2 hc3 g' hg' hpos τ
  rw [hden] at hW
  obtain ⟨s, hs, hsρ⟩ := cpow_expB_ofReal b hρ
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  rw [ofReal_mul_cpow hρ hτ0, hsρ] at hW
  -- the normalizer and the multiplier
  set n : ℝ := TernaryThetaAffineSourceUnitary.normalizer N with hn_def
  have hn : 0 < n := TernaryThetaAffineSourceUnitary.normalizer_pos N
  have hsF := sFactor_cpow (N := N) b τ
  have hstn : star ((n : ℝ) : ℂ) = (n : ℂ) := Complex.conj_ofReal n
  have hsF' : star (sFactor N b τ) * (n : ℂ) = star (cb b) * star ((τ : ℂ) ^ expB b) := by
    have := congrArg star hsF
    rw [star_mul', star_mul', hstn] at this
    exact this
  have hcardR : (Fintype.card (Residues (width N) (period N)) : ℝ) = n ^ 2 := by
    rw [hn_def, TernaryThetaAffineSourceUnitary.normalizer_sq]
    simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
        mul_eq_mul_left_iff, mul_eq_zero, OfNat.ofNat_ne_zero, ne_eq, not_false_eq_true,
        pow_eq_zero_iff, Nat.cast_eq_zero, false_or]
    left; ring
  have hcard : (Fintype.card (Residues (width N) (period N)) : ℂ) = (n : ℂ) ^ 2 := by
    exact_mod_cast hcardR
  -- positivity of `|τ^e|²`
  have hτe0 : (τ : ℂ) ^ expB b ≠ 0 := by
    intro h0
    rw [Complex.cpow_eq_zero_iff] at h0
    exact hτ0 h0.1
  have hq : (τ : ℂ) ^ expB b * star ((τ : ℂ) ^ expB b) = ((Complex.normSq ((τ : ℂ) ^ expB b) : ℝ) :
      ℂ) :=
    Complex.mul_conj _
  have hqpos : 0 < Complex.normSq ((τ : ℂ) ^ expB b) := Complex.normSq_pos.mpr hτe0
  set q := Complex.normSq ((τ : ℂ) ^ expB b) with hq_def
  set k := w.count Letter.sL with hk
  set W0 := weight b τ with hW0
  set W1 := weight b (TernaryThetaFourierInversion.inverted τ) with hW1
  have hW0p := weight_pos b τ
  have hW1p := weight_pos b (TernaryThetaFourierInversion.inverted τ)
  set X := (W1 : ℂ) * Coset.coeff p b c * wordJ N b w σ * star (sFactor N b τ) * lam with hX_def
  have hE := epsOf_mul_star_cb b
  have hX : X * (n : ℂ) ^ k = ((W1 * n * r * s * q * t : ℝ) : ℂ) * Coset.coeff p b c' := by
    have e1 : X * (n : ℂ) ^ k =
        (W1 : ℂ) * Coset.coeff p b c * star (sFactor N b τ) * (n : ℂ) ^ 2 *
          (kapEps N w (epsOf b) * wordJ N b w σ * (n : ℂ) ^ k) := by
      rw [hX_def, hlam, hcard]; ring
    rw [e1, hW]
    have e2 : (W1 : ℂ) * Coset.coeff p b c * star (sFactor N b τ) * (n : ℂ) ^ 2 *
          (r * epsOf b * (jacobiSym (g' 1 1) (g' 1 0).natAbs : ℂ) * zeta4 (g' 1 0) * (s *
              (τ : ℂ) ^ expB b)) =
        (W1 : ℂ) * n * r * s * ((τ : ℂ) ^ expB b * star ((τ : ℂ) ^ expB b)) * (epsOf b *
            star (cb b)) *
          ((jacobiSym (g' 1 1) (g' 1 0).natAbs : ℂ) * zeta4 (g' 1 0) * Coset.coeff p b c) := by
      linear_combination ((W1 : ℂ) * Coset.coeff p b c * n * (r * epsOf b *
          (jacobiSym (g' 1 1) (g' 1 0).natAbs : ℂ) *
        zeta4 (g' 1 0) * (s * (τ : ℂ) ^ expB b))) * hsF'
    rw [e2, hq, hE]
    push_cast at hph ⊢
    linear_combination ((W1 : ℂ) * n * r * s * q) * hph
  -- moduli
  have hcc : Coset.coeff p b c' ≠ 0 := by
    intro h0
    have := coeff_norm_sq p hp2 b c' hc'3
    rw [h0, norm_zero] at this
    have hf := wfac_pos b (cosetScale_pos p c')
    have : 0 < ((p : ℝ) ^ 2)⁻¹ * wfac b (cosetScale p c') := by
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      positivity
    linarith
  have hcn : 0 < ‖Coset.coeff p b c'‖ := norm_pos_iff.mpr hcc
  have hMpos : 0 < W1 * n * r * s * q * t := by positivity
  have hM : W1 * n * r * s * q * t = W0 * n ^ k := by
    have h1 := congrArg norm hX
    rw [norm_mul X, hnorm, norm_mul (((W1 * n * r * s * q * t : ℝ)) : ℂ), Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hMpos,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hW0p, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hn] at h1
    have h2 : (W1 * n * r * s * q * t) * ‖Coset.coeff p b c'‖ = (W0 * n ^ k) *
        ‖Coset.coeff p b c'‖ := by
      linarith
    exact mul_right_cancel₀ hcn.ne' h2
  have hnk : (n : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hn.ne')
  apply mul_right_cancel₀ hnk
  rw [hX, hM]
  push_cast
  ring

end Weil
end DirichletWeylBound.POS.Equiv
