module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.Words
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.Kappa
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.WordJ
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.GoodChain
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.KappaChain
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.CpowWrap
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.JacobiStep
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.Zeta4
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

set_option maxSynthPendingDepth 3

/-!
# Phase leaf L6: the multiplier lemma WM (BLUEPRINT-POS-PHASE §4, L6) — skeleton

For a good chain `w` with `g_w = (a b; c d)`:
`kapEps w ε_b · wordJ b w σ · n^{#S} = r · ε_b · J(d | |c|) · ζ₄(c) · (cσ + d)^{±1/2}` with `r > 0`.

Numerics (`scripts/weil_lean/phase/wm.py`, `N = 1, 2`, 60 random chains, both signs of `c`, both
parities, with the
exact `epsOf`/`kapEps`/`zeta4` conventions below) confirm this formula, independent of `sign c`.

* `weil_multiplier_base`: the base case `GoodChain.last` (proved).
* `weil_multiplier_step`: the induction step (**sorried**, see its docstring).
* `weil_multiplier`: the induction (proved from the two).
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Equiv
open UpperHalfPlane
open TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates TernaryThetaAffineSourceSpace
  TernaryThetaRectangularVectorPhase
open scoped MatrixGroups

namespace Weil

variable {N : ℕ} [NeZero N]

variable (N) in
/-- The multiplier statement WM for a word `w`, for both parities and all `σ`. -/
def WeilMultiplier (w : List Letter) : Prop :=
  ∀ (b : Bool) (σ : ℍ), ∃ r : ℝ, 0 < r ∧
    kapEps N w (epsOf b) * wordJ N b w σ * (TernaryThetaAffineSourceUnitary.normalizer N : ℂ) ^
        (w.count Letter.sL) =
      r * epsOf b * (jacobiSym (wordMat w 1 1) (wordMat w 1 0).natAbs : ℂ) * zeta4 (wordMat w 1 0) *
        ((wordMat w 1 0 : ℂ) * σ + (wordMat w 1 1 : ℂ)) ^ expB b

/-! ### Base case -/

lemma tauList_tpow_append (k : ℤ) (w : List Letter) (σ : ℍ) :
    tauList (tpow k ++ w) σ = tauList w σ := by
  have h1 : ∀ n : ℕ, tauList (List.replicate n Letter.tL ++ w) σ = tauList w σ := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.cons_append]; exact ih
  have h2 : ∀ n : ℕ, tauList (List.replicate n Letter.tiL ++ w) σ = tauList w σ := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.cons_append]; exact ih
  unfold tpow
  split_ifs
  · exact h1 _
  · exact h2 _

lemma count_sL_tpow (k : ℤ) : (tpow k).count Letter.sL = 0 := by
  unfold tpow
  split_ifs <;> simp [List.count_replicate]

lemma wordMat_last_entries (k m : ℤ) :
    (wordMat (tpow k ++ Letter.sL :: tpow m) 1 1 = m) := by
  have : wordMat (tpow k ++ Letter.sL :: tpow m) =
      ModularGroup.T ^ k * ModularGroup.S * ModularGroup.T ^ m := by
    rw [wordMat_append]; simp [wordMat, Letter.mat, wordMat_tpow, mul_assoc]
  rw [this]
  simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, ModularGroup.coe_S,
    Matrix.mul_apply, Fin.sum_univ_two]

lemma cb_eq (b : Bool) : cb b = epsOf b * zeta4 1 := by
  have h3 : Complex.exp ((3 * Real.pi / 4 : ℝ) * Complex.I) =
      -Complex.exp ((-(Real.pi / 4) : ℝ) * Complex.I) := by
    have : ((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I =
        ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hz : zeta4 1 = Complex.exp ((-(Real.pi / 4) : ℝ) * Complex.I) := by
    rw [zeta4_eq, ite_eq_left (by norm_num)]; push_cast; rfl
  cases b
  · simp only [cb, epsOf, hz, Bool.false_eq_true, ite_false, one_mul]
  · simp only [cb, epsOf, hz, ite_true, h3, neg_mul, one_mul]

/-- **Base case of WM** (`GoodChain.last`). -/
theorem weilMultiplier_last (k m : ℤ) : WeilMultiplier N (tpow k ++ Letter.sL :: tpow m) := by
  intro b σ
  have hc := lowerLeft_last k m
  have hd := wordMat_last_entries k m
  refine ⟨1, one_pos, ?_⟩
  have hcount : (tpow k ++ Letter.sL :: tpow m).count Letter.sL = 1 := by
    simp [List.count_append, count_sL_tpow]
  have hk : kapEps N (tpow k ++ Letter.sL :: tpow m) (epsOf b) = 1 := by
    rw [kapEps, ite_eq_right (by rw [hcount]; decide), kappaW_last]
  have hJ := wordJ_cpow (N := N) b (tpow k ++ Letter.sL :: tpow m) σ
  have htau : tauList (tpow k ++ Letter.sL :: tpow m) σ = [wordMat (tpow m) • σ] := by
    rw [tauList_tpow_append]
    simp only [tauList]
    have : tauList (tpow m) σ = [] := by
      have := tauList_tpow_append m [] σ
      simpa [tauList] using this
    rw [this]
  have hsm : ((wordMat (tpow m) • σ : ℍ) : ℂ) = (σ : ℂ) + (m : ℂ) := by
    rw [wordMat_tpow, UpperHalfPlane.modular_T_zpow_smul]
    simp [add_comm]
  rw [hcount] at hJ
  rw [hk, one_mul, hcount, hJ, htau, hc, hd]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one, hsm,
      cb_eq]
  push_cast
  rw [add_comm (σ : ℂ)]
  simp only [jacobiSym.one_right, Int.cast_one, one_mul, mul_one]
  ring_nf

/-! ### The induction step -/

/-- The wrap condition of two upper-half-plane numbers: `π < arg τ + arg u ↔ Im (τ u) < 0`. -/
lemma pi_lt_arg_add_iff {τ u : ℂ} (hτ : 0 < τ.im) (hu : 0 < u.im) :
    Real.pi < Complex.arg τ + Complex.arg u ↔ (τ * u).im < 0 := by
  have hτ0 : τ ≠ 0 := fun h => by simp [h] at hτ
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have h1 := Complex.arg_lt_pi_iff.2 (Or.inr hτ.ne')
  have h2 := Complex.arg_lt_pi_iff.2 (Or.inr hu.ne')
  have h3 := Complex.arg_nonneg_iff.2 hτ.le
  have h4 := Complex.arg_nonneg_iff.2 hu.le
  constructor
  · intro h
    rw [← Complex.arg_neg_iff, arg_mul_eq_of_gt hτ0 hu0 h]
    linarith
  · intro h
    by_contra hn
    push Not at hn
    obtain ⟨k, hk⟩ := exists_arg_mul_eq hτ0 hu0
    have h5 := Complex.neg_pi_lt_arg (τ * u)
    have h6 := Complex.arg_le_pi (τ * u)
    have hk0 : k = 0 := by
      have a : (-1 : ℝ) < k := by nlinarith [Real.pi_pos]
      have b : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have a' : -1 < k := by exact_mod_cast a
      have b' : k < 1 := by exact_mod_cast b
      omega
    subst hk0
    have : 0 ≤ Complex.arg (τ * u) := by simp at hk; linarith
    exact absurd (Complex.arg_nonneg_iff.1 this) (not_le.2 h)

lemma wordMat_tpow_sL_entry_11 (k : ℤ) (w1 : List Letter) :
    (wordMat (tpow k ++ .sL :: w1)) 1 1 = (wordMat w1) 0 1 := by
  have : wordMat (tpow k ++ .sL :: w1) =
      ModularGroup.T ^ k * ModularGroup.S * wordMat w1 := by
    rw [wordMat_append]; simp [wordMat, Letter.mat, wordMat_tpow, mul_assoc]
  rw [this]
  simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, ModularGroup.coe_S,
    Matrix.mul_apply, Fin.sum_univ_two]

lemma tauList_tpow_sL (k : ℤ) (w1 : List Letter) (σ : ℍ) :
    tauList (tpow k ++ Letter.sL :: w1) σ = (wordMat w1 • σ) :: tauList w1 σ := by
  rw [tauList_tpow_append]; rfl

lemma odd_of_coprime_two_mul {c : ℤ} (h : c.natAbs.Coprime (2 * N)) : Odd c := by
  have h2 : c.natAbs.Coprime 2 := h.coprime_dvd_right ⟨N, rfl⟩
  have : Odd c.natAbs := by
    rcases Nat.even_or_odd c.natAbs with he | ho
    · exfalso
      have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.symm h2) (even_iff_two_dvd.1 he)
      omega
    · exact ho
  exact Int.natAbs_odd.1 this

/-- **Induction step of WM**.

If `w₁` is a good chain with lower-left entry `c₁` and `c := (g_{T^k S w₁})₁₀ = a₁` is prime to
`2N`, then WM for
`w₁` implies WM for `T^k S w₁`.  The matrix is `(a, b, c, d) = (k a₁ - c₁, k b₁ - d₁, a₁, b₁)`.
Combines `kappaW_cons_closed` (L6-K), `cpow_expB_mul_upper` (L6-W) and `jacobiStep` (L6-J). -/
theorem weilMultiplier_step (k : ℤ) (w₁ : List Letter) (hw₁ : GoodChain N w₁)
    (hcop : ((wordMat (tpow k ++ Letter.sL :: w₁)) 1 0).natAbs.Coprime (2 * N))
    (ih : WeilMultiplier N w₁) : WeilMultiplier N (tpow k ++ Letter.sL :: w₁) := by
  intro b σ
  obtain ⟨r1, hr1, h1⟩ := ih b σ
  have hc1 := hw₁.coprime
  rw [wordMat_tpow_sL_entry] at hcop
  have hdet : (wordMat w₁) 0 0 * (wordMat w₁) 1 1 - (wordMat w₁) 0 1 * (wordMat w₁) 1 0 = 1 := by
    have := (wordMat w₁).det_coe
    rwa [Matrix.det_fin_two] at this
  have hoa := odd_of_coprime_two_mul hcop
  have hoc := odd_of_coprime_two_mul hc1
  have hJ := jacobiStep b hdet hoa hoc
  have hK := kappaW_cons_closed k w₁ hcop hc1
  rw [← kapStep_eq] at hK
  have hε : epsOf b = 1 ∨ epsOf b = -1 := by cases b <;> simp [epsOf]
  have hε2 : epsOf b * epsOf b = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  -- kapEps recursion
  have hcount : (tpow k ++ Letter.sL :: w₁).count Letter.sL = w₁.count Letter.sL + 1 := by
    rw [count_tpow_append, List.count_cons_self]
  set G : ℂ := 8 * (N : ℂ) ^ 2 * (Real.sqrt 2 : ℂ) with hG
  have hke : kapEps N (tpow k ++ Letter.sL :: w₁) (epsOf b) =
      kapEps N w₁ (epsOf b) * epsOf b * (G * kapStep ((wordMat w₁) 0 0 * (wordMat w₁) 1 0)) := by
    unfold kapEps
    rw [hcount, hK]
    by_cases he : Even (w₁.count Letter.sL)
    · rw [ite_eq_right (by simpa [Nat.even_add_one] using he), ite_eq_left he]
      linear_combination (-(kappaW N w₁ * (G * kapStep ((wordMat w₁) 0 0 * (wordMat w₁) 1 0)))) *
          hε2
    · rw [ite_eq_left (by simpa [Nat.even_add_one] using he), ite_eq_right he]
      ring
  -- notation
  set a1 : ℤ := (wordMat w₁) 0 0 with ha1
  set b1 : ℤ := (wordMat w₁) 0 1 with hb1
  set c1 : ℤ := (wordMat w₁) 1 0 with hc1'
  set d1 : ℤ := (wordMat w₁) 1 1 with hd1
  set τ1 : ℍ := wordMat w₁ • σ with hτ1
  set U1 : ℂ := (c1 : ℂ) * σ + (d1 : ℂ) with hU1
  set P : ℂ := ((tauList w₁ σ).map fun τ : ℍ => (τ : ℂ) ^ expB b).prod with hP
  have hw := wordJ_cpow (N := N) b (tpow k ++ Letter.sL :: w₁) σ
  rw [hcount, tauList_tpow_sL] at hw
  simp only [List.map_cons, List.prod_cons] at hw
  have hw1 := wordJ_cpow (N := N) b w₁ σ
  rw [mul_assoc, hw1] at h1
  have hV : (τ1 : ℂ) * U1 = (a1 : ℂ) * σ + (b1 : ℂ) := smul_mul_denom (wordMat w₁) σ
  have ha0 : a1 ≠ 0 := by rintro h; rw [h] at hoa; exact absurd hoa (by decide)
  have hc0 : c1 ≠ 0 := by rintro h; rw [h] at hoc; exact absurd hoc (by decide)
  have hσ := σ.im_pos
  have hσ' : 0 < (σ : ℂ).im := hσ
  have hτim : 0 < (τ1 : ℂ).im := τ1.im_pos
  have hUim : U1.im = c1 * (σ : ℂ).im := by simp [hU1]
  have hVim : ((a1 : ℂ) * σ + (b1 : ℂ)).im = a1 * (σ : ℂ).im := by simp
  have hUne : U1.im ≠ 0 := by rw [hUim]; exact mul_ne_zero (by exact_mod_cast hc0) hσ'.ne'
  have hwrap := cpow_expB_mul_upper b hτim hUne
  rw [hV] at hwrap
  have hsign : (if 0 < U1.im ∧ Real.pi < Complex.arg (τ1 : ℂ) + Complex.arg U1 then (-1 : ℂ) else 1)
      =
      if 0 < c1 ∧ a1 < 0 then -1 else 1 := by
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨h1', h2'⟩
      have hc : 0 < c1 := by
        rw [hUim] at h1'
        by_contra hn; push Not at hn
        have : (c1 : ℝ) ≤ 0 := by exact_mod_cast hn
        nlinarith
      refine ⟨hc, ?_⟩
      have := (pi_lt_arg_add_iff hτim h1').1 h2'
      rw [hV, hVim] at this
      by_contra hn; push Not at hn
      have : (0 : ℝ) ≤ a1 := by exact_mod_cast hn
      nlinarith
    · rintro ⟨hc, ha⟩
      have hcR : (0 : ℝ) < c1 := by exact_mod_cast hc
      have h1' : 0 < U1.im := by rw [hUim]; positivity
      refine ⟨h1', (pi_lt_arg_add_iff hτim h1').2 ?_⟩
      rw [hV, hVim]
      have : (a1 : ℝ) < 0 := by exact_mod_cast ha
      nlinarith
  rw [hsign] at hwrap
  set sg : ℂ := if 0 < c1 ∧ a1 < 0 then -1 else 1 with hsg
  have hsg2 : sg * sg = 1 := by rw [hsg]; split_ifs <;> norm_num
  have hJ' : kapStep (a1 * c1) * cb b * sg * (jacobiSym d1 c1.natAbs : ℂ) * zeta4 c1 =
      epsOf b * (jacobiSym b1 a1.natAbs : ℂ) * zeta4 a1 := hJ
  refine ⟨r1 * (8 * (N : ℝ) ^ 2 * Real.sqrt 2), ?_, ?_⟩
  · have : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)
    positivity
  rw [wordMat_tpow_sL_entry, wordMat_tpow_sL_entry_11, hcount, hke, mul_assoc _ (wordJ N b _ σ), hw]
  have hA : kapStep (a1 * c1) * cb b * (jacobiSym d1 c1.natAbs : ℂ) * zeta4 c1 =
      epsOf b * (jacobiSym b1 a1.natAbs : ℂ) * zeta4 a1 * sg := by
    calc _ = (kapStep (a1 * c1) * cb b * sg * (jacobiSym d1 c1.natAbs : ℂ) * zeta4 c1) * sg := by
          linear_combination (kapStep (a1 * c1) * cb b * (jacobiSym d1 c1.natAbs : ℂ) * zeta4 c1) *
              (-hsg2)
      _ = _ := by rw [hJ']
  push_cast
  calc _ = epsOf b * (G * kapStep (a1 * c1)) * cb b * (τ1 : ℂ) ^ expB b *
        (kapEps N w₁ (epsOf b) * (cb b ^ w₁.count Letter.sL * P)) := by ring
    _ = epsOf b * (G * kapStep (a1 * c1)) * cb b * (τ1 : ℂ) ^ expB b *
        (r1 * epsOf b * (jacobiSym d1 c1.natAbs : ℂ) * zeta4 c1 * U1 ^ expB b) := by
          rw [h1]
    _ = r1 * G * (epsOf b * epsOf b) *
        (kapStep (a1 * c1) * cb b * (jacobiSym d1 c1.natAbs : ℂ) * zeta4 c1) *
        ((τ1 : ℂ) ^ expB b * U1 ^ expB b) := by ring
    _ = r1 * G * (epsOf b * (jacobiSym b1 a1.natAbs : ℂ) * zeta4 a1) *
        (sg * ((τ1 : ℂ) ^ expB b * U1 ^ expB b)) := by
          rw [hε2, hA]; ring
    _ = _ := by rw [← hwrap]; ring

/-- **The multiplier lemma WM** for good chains (statement of BLUEPRINT-POS-PHASE L6, valid for both
signs of
`c = (g_w)₁₀`; checked numerically for `N = 1, 2`). -/
theorem weil_multiplier (b : Bool) (w : List Letter) (hw : GoodChain N w) (σ : ℍ) :
    ∃ r : ℝ, 0 < r ∧
      kapEps N w (epsOf b) * wordJ N b w σ * (TernaryThetaAffineSourceUnitary.normalizer N : ℂ) ^
          (w.count Letter.sL) =
        r * epsOf b * (jacobiSym (wordMat w 1 1) (wordMat w 1 0).natAbs : ℂ) *
            zeta4 (wordMat w 1 0) *
          ((wordMat w 1 0 : ℂ) * σ + (wordMat w 1 1 : ℂ)) ^ expB b := by
  have : WeilMultiplier N w := by
    induction hw with
    | last k m => exact weilMultiplier_last k m
    | cons k w₁ h hc ih => exact weilMultiplier_step k w₁ h hc ih
  exact this b σ

end Weil
end DirichletWeylBound.POS.Equiv
