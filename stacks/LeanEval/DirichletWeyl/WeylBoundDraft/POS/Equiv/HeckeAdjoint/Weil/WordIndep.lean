module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.Words
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.WordJ
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.Zeta4
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.KernelNonzero
public import Mathlib.Topology.Algebra.Field

set_option maxSynthPendingDepth 3

/-!
# Word independence of the multiplier

`wm_word_transfer`: the quantity `kapEps w ε_b · wordJ b w σ · n^{#S(w)}` depends, up to a positive real factor, only on
the matrix `wordMat w` (provided its lower-left entry is prime to `2N`).

Proof.  (1) On the parity-`ε_b` part of `fixed N`, `ρ(w)` is `kapEps w ε_b` times the Gauss kernel of `wordMat w`
(`wordRho_kernel`).  (2) For a Weil vector `A` that does not vanish at `τ₀`, comparing `isWeil_word` for `w` and `w'` gives
`kapEps w · J_w(τ₀) = kapEps w' · J_{w'}(τ₀)`.  (3) `wordJ_cpow` and `prod_tauList` show that the squares
`(J_w n^{#S})²` are a constant times a function of `wordMat w` only, so the quotient is continuous with constant square,
hence constant on the connected `ℍ` (`IsPreconnected.eq_of_sq_eq`).

The existence of a Weil vector nonvanishing somewhere (`exists_isWeil_ne_zero`) is the only open input.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Equiv
open UpperHalfPlane
open TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates TernaryThetaAffineSourceSpace
open scoped MatrixGroups

namespace Weil

variable {N : ℕ} [NeZero N]

/-- **Input** : for each parity `b` there is a Weil vector function that is not identically zero
(e.g. the theta kernel `kernelVec b z` at a suitable `z`, `τ`; in the even case the terms are positive for `τ ∈ iℝ`). -/
theorem exists_isWeil_ne_zero (N : ℕ) [NeZero N] (b : Bool) :
    ∃ A : VecFun N, IsWeil N b A ∧ ∃ τ : ℍ, (fun s => A s τ) ≠ 0 := by
  cases b
  · exact KernelNonzero.exists_isWeil_ne_zero_even N
  · by_cases hN : 2 ≤ N
    · exact KernelNonzero.exists_isWeil_ne_zero_odd N hN
    · have : N = 1 := by have := NeZero.pos N; omega
      subst this
      exact KernelNonzero.exists_isWeil_ne_zero_odd_one

lemma exists_cInv_aux (c : ℤ) (hc : c.natAbs.Coprime (2 * N)) :
    ∃ cInv : ℤ, (kernelLevel N : ℤ) ∣ c * cInv - 1 := by
  have h2 : c.natAbs.Coprime 2 := Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 N) hc
  have hN : c.natAbs.Coprime N := Nat.Coprime.coprime_dvd_right (dvd_mul_left N 2) hc
  have h4 : c.natAbs.Coprime 4 := by
    have := h2.pow_right 2
    norm_num at this
    exact this
  have h : c.natAbs.Coprime (kernelLevel N) := by
    unfold kernelLevel
    exact h2.mul_right ((h4.mul_right hN).pow_right 2)
  have hI : IsCoprime c (kernelLevel N : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.2 (by rw [Int.gcd, Int.natAbs_natCast]; exact h)
  obtain ⟨u, v, huv⟩ := hI
  exact ⟨u, ⟨-v, by linear_combination huv⟩⟩

lemma epsOf_cases (b : Bool) : epsOf b = 1 ∨ epsOf b = -1 := by cases b <;> simp [epsOf]

lemma kapEps_ne_zero (w : List Letter) (hc : ((wordMat w) 1 0).natAbs.Coprime (2 * N)) (b : Bool) :
    kapEps N w (epsOf b) ≠ 0 := by
  obtain ⟨cInv, hcInv⟩ := exists_cInv_aux _ hc
  exact (wordRho_kernel w hc cInv hcInv _ (epsOf_cases b)).1

/-- Two words with the same matrix act proportionally on a parity eigenspace of `fixed N`, with the constants
`kapEps`. -/
lemma kapEps_wordRho_transfer (w w' : List Letter) (hww : wordMat w = wordMat w')
    (hc : ((wordMat w) 1 0).natAbs.Coprime (2 * N)) (b : Bool) (U : Residues (width N) (period N) → ℂ)
    (hU : U ∈ fixed N) (hp : HasParity (epsOf b) U) (r : Residues (width N) (period N)) :
    kapEps N w' (epsOf b) * wordRho N w U r = kapEps N w (epsOf b) * wordRho N w' U r := by
  obtain ⟨cInv, hcInv⟩ := exists_cInv_aux _ hc
  have hc' : ((wordMat w') 1 0).natAbs.Coprime (2 * N) := by rw [← hww]; exact hc
  have hcInv' : (kernelLevel N : ℤ) ∣ (wordMat w') 1 0 * cInv - 1 := by rw [← hww]; exact hcInv
  obtain ⟨-, h1⟩ := wordRho_kernel w hc cInv hcInv _ (epsOf_cases b)
  obtain ⟨-, h2⟩ := wordRho_kernel w' hc' cInv hcInv' _ (epsOf_cases b)
  rw [h1 U hU hp r, h2 U hU hp r, hww]
  ring

/-- Pointwise comparison: if a Weil vector does not vanish at `τ`, then `kapEps · wordJ` agrees for `w`, `w'`. -/
lemma eq_of_isWeil_ne_zero {b : Bool} {A : VecFun N} (hA : IsWeil N b A) (w w' : List Letter)
    (hww : wordMat w = wordMat w') (hc : ((wordMat w) 1 0).natAbs.Coprime (2 * N)) (τ : ℍ)
    (hτ : (fun s => A s τ) ≠ 0) :
    kapEps N w (epsOf b) * wordJ N b w τ = kapEps N w' (epsOf b) * wordJ N b w' τ := by
  have hc' : ((wordMat w') 1 0).natAbs.Coprime (2 * N) := by rw [← hww]; exact hc
  have hκ := kapEps_ne_zero w hc b
  have hκ' := kapEps_ne_zero w' hc' b
  obtain ⟨cInv, hcInv⟩ := exists_cInv_aux _ hc
  have hcInv' : (kernelLevel N : ℤ) ∣ (wordMat w') 1 0 * cInv - 1 := by rw [← hww]; exact hcInv
  have hfix := hA.fixed τ
  have hpar := isWeil_parity hA τ
  obtain ⟨-, h1⟩ := wordRho_kernel w hc cInv hcInv _ (epsOf_cases b)
  obtain ⟨-, h2⟩ := wordRho_kernel w' hc' cInv hcInv' _ (epsOf_cases b)
  obtain ⟨r, hr⟩ : ∃ r, wordRho N w (fun s => A s τ) r ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hτ
    apply wordRho_injective w
    funext r
    simpa using hcon r
  have hW := isWeil_word hA w τ r
  have hW' := isWeil_word hA w' τ r
  rw [h1 _ hfix hpar r] at hr hW
  rw [h2 _ hfix hpar r] at hW'
  rw [hww] at hr hW
  have hK : (∑ s, gaussKernel (wordMat w' 0 0) (wordMat w' 1 1) cInv r s * A s τ) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hr; exact hr rfl
  have := hW.symm.trans hW'
  refine mul_right_cancel₀ hK ?_
  linear_combination this

lemma continuous_wordJ (b : Bool) (w : List Letter) : Continuous (wordJ N b w) := by
  induction w with
  | nil => exact continuous_const
  | cons l w ih =>
    show Continuous fun τ => Letter.J N b l (wordMat w • τ) * wordJ N b w τ
    refine Continuous.mul ?_ ih
    cases l
    · exact (continuous_sFactor N b).comp
        (continuous_const_smul (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (wordMat w)))
    · exact continuous_const
    · exact continuous_const

/-- The squared multiplier `(c σ + d)^{±1}`. -/
def multDen (b : Bool) (g : SL(2, ℤ)) (σ : ℍ) : ℂ :=
  if b then ((g 1 0 : ℂ) * σ + (g 1 1 : ℂ))⁻¹ else (g 1 0 : ℂ) * σ + (g 1 1 : ℂ)

lemma denom_ne_zero' (g : SL(2, ℤ)) (σ : ℍ) : ((g 1 0 : ℂ) * σ + (g 1 1 : ℂ)) ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  simp at him
  rcases him with h1 | h1
  · have h1' : g 1 0 = 0 := by exact_mod_cast h1
    have hre := congrArg Complex.re h0
    simp [h1'] at hre
    have := g.det_coe
    rw [Matrix.det_fin_two] at this
    simp [h1', hre] at this
  · exact σ.im_ne_zero h1

lemma multDen_ne_zero (b : Bool) (g : SL(2, ℤ)) (σ : ℍ) : multDen b g σ ≠ 0 := by
  unfold multDen
  split_ifs
  · exact inv_ne_zero (denom_ne_zero' g σ)
  · exact denom_ne_zero' g σ

lemma cpow_expB_sq (b : Bool) (x : ℂ) : (x ^ expB b) ^ 2 = if b then x⁻¹ else x := by
  cases b
  · simp only [expB, Bool.false_eq_true, ↓reduceIte]
    rw [← Complex.cpow_nat_mul]
    norm_num
  · simp only [expB, ↓reduceIte]
    rw [← Complex.cpow_nat_mul]
    norm_num
    rw [Complex.cpow_neg_one]

lemma prod_cpow_expB_sq (b : Bool) (l : List ℍ) :
    ((l.map fun τ : ℍ => (τ : ℂ) ^ expB b).prod) ^ 2 =
      if b then ((l.map fun τ : ℍ => (τ : ℂ)).prod)⁻¹ else (l.map fun τ : ℍ => (τ : ℂ)).prod := by
  induction l with
  | nil => cases b <;> simp
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons, mul_pow, ih, cpow_expB_sq]
    cases b <;> simp [mul_inv, mul_comm]

/-- Square of the closed form of `wordJ`. -/
lemma wordJ_sq (b : Bool) (w : List Letter) (σ : ℍ) :
    (wordJ N b w σ * (TernaryThetaAffineSourceUnitary.normalizer N : ℂ) ^ (w.count Letter.sL)) ^ 2 =
      cb b ^ (2 * w.count Letter.sL) * multDen b (wordMat w) σ := by
  rw [wordJ_cpow, mul_pow, ← pow_mul, prod_cpow_expB_sq, prod_tauList, mul_comm (w.count Letter.sL) 2]
  rfl

lemma cb_ne_zero (b : Bool) : cb b ≠ 0 := by
  unfold cb; split_ifs <;> exact Complex.exp_ne_zero _

/-- **Word independence of the multiplier.**  For two words with the same matrix (lower-left entry prime to `2N`),
`kapEps w ε_b · wordJ b w σ · n^{#S(w)}` and the same for `w'` differ by a positive real factor independent of `σ`
(in fact `n^{#S(w) - #S(w')}`). -/
theorem wm_word_transfer (b : Bool) (w w' : List Letter) (hww : wordMat w = wordMat w')
    (hc : ((wordMat w) 1 0).natAbs.Coprime (2 * N)) (σ : ℍ) :
    ∃ r : ℝ, 0 < r ∧
      kapEps N w (epsOf b) * wordJ N b w σ * (TernaryThetaAffineSourceUnitary.normalizer N : ℂ) ^ (w.count Letter.sL) =
      r * (kapEps N w' (epsOf b) * wordJ N b w' σ * (TernaryThetaAffineSourceUnitary.normalizer N : ℂ) ^ (w'.count Letter.sL)) := by
  obtain ⟨A, hA, τ0, hτ0⟩ := exists_isWeil_ne_zero N b
  have hc' : ((wordMat w') 1 0).natAbs.Coprime (2 * N) := by rw [← hww]; exact hc
  have hE := eq_of_isWeil_ne_zero hA w w' hww hc τ0 hτ0
  have hκ := kapEps_ne_zero w hc b
  set n : ℝ := TernaryThetaAffineSourceUnitary.normalizer N with hn
  have hnpos : 0 < n := TernaryThetaAffineSourceUnitary.normalizer_pos N
  have hn0 : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hnpos.ne'
  set k := w.count Letter.sL
  set k' := w'.count Letter.sL
  set r : ℝ := n ^ k / n ^ k' with hr
  have hrpos : 0 < r := by positivity
  refine ⟨r, hrpos, ?_⟩
  set f : ℍ → ℂ := fun σ => kapEps N w (epsOf b) * wordJ N b w σ * (n : ℂ) ^ k with hf
  set g : ℍ → ℂ := fun σ => (r : ℂ) * (kapEps N w' (epsOf b) * wordJ N b w' σ * (n : ℂ) ^ k') with hg
  have hrc : (r : ℂ) * (n : ℂ) ^ k' = (n : ℂ) ^ k := by
    rw [hr]; push_cast; field_simp
  have hfg0 : f τ0 = g τ0 := by
    simp only [hf, hg]
    calc _ = (kapEps N w (epsOf b) * wordJ N b w τ0) * (n : ℂ) ^ k := by ring
      _ = (kapEps N w' (epsOf b) * wordJ N b w' τ0) * ((r : ℂ) * (n : ℂ) ^ k') := by rw [hE, hrc]
      _ = _ := by ring
  have hsqf : ∀ σ, f σ ^ 2 = kapEps N w (epsOf b) ^ 2 * cb b ^ (2 * k) * multDen b (wordMat w) σ := by
    intro σ
    simp only [hf]
    rw [mul_assoc, mul_pow, wordJ_sq]; ring
  have hsqg : ∀ σ, g σ ^ 2 = (r : ℂ) ^ 2 * kapEps N w' (epsOf b) ^ 2 * cb b ^ (2 * k') *
      multDen b (wordMat w) σ := by
    intro σ
    simp only [hg]
    rw [mul_pow, mul_assoc (kapEps N w' (epsOf b)), mul_pow, wordJ_sq, hww]; ring
  have hM0 := multDen_ne_zero b (wordMat w) τ0
  have hA12 : kapEps N w (epsOf b) ^ 2 * cb b ^ (2 * k) =
      (r : ℂ) ^ 2 * kapEps N w' (epsOf b) ^ 2 * cb b ^ (2 * k') := by
    have h := congrArg (· ^ 2) hfg0
    simp only [hsqf, hsqg] at h
    exact mul_right_cancel₀ hM0 h
  have hsq : Set.EqOn (f ^ 2) (g ^ 2) Set.univ := fun σ _ => by
    simp only [Pi.pow_apply, hsqf, hsqg, hA12]
  have hfc : Continuous f :=
    ((continuous_const.mul (continuous_wordJ b w)).mul continuous_const)
  have hgc : Continuous g :=
    continuous_const.mul ((continuous_const.mul (continuous_wordJ b w')).mul continuous_const)
  have hgne : ∀ {x : ℍ}, x ∈ (Set.univ : Set ℍ) → g x ≠ 0 := by
    intro x _ h0
    have := hsqg x
    rw [h0, ← hA12] at this
    have hne : kapEps N w (epsOf b) ^ 2 * cb b ^ (2 * k) * multDen b (wordMat w) x ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ hκ) (pow_ne_zero _ (cb_ne_zero b)))
        (multDen_ne_zero b _ x)
    exact hne (by rw [← this]; ring)
  have := isPreconnected_univ.eq_of_sq_eq hfc.continuousOn hgc.continuousOn hsq hgne
    (Set.mem_univ τ0) hfg0
  exact this (Set.mem_univ σ)

/-- Transfer of the multiplier lemma `WM` (in the shape consumed by `coset_phase_of_wm`) from a word `w'` to any
word `w` with the same matrix. -/
theorem wm_of_wm_word (b : Bool) (w w' : List Letter) (g' : SL(2, ℤ)) (hw : wordMat w = g')
    (hw' : wordMat w' = g') (hc : (g' 1 0).natAbs.Coprime (2 * N))
    (hWM : ∀ σ : ℍ, ∃ r : ℝ, 0 < r ∧
      kapEps N w' (epsOf b) * wordJ N b w' σ * (TernaryThetaAffineSourceUnitary.normalizer N : ℂ) ^ (w'.count Letter.sL) =
        r * epsOf b * (jacobiSym (g' 1 1) (g' 1 0).natAbs : ℂ) * zeta4 (g' 1 0) *
          ((g' 1 0 : ℂ) * σ + g' 1 1) ^ (expB b)) (σ : ℍ) :
    ∃ r : ℝ, 0 < r ∧
      kapEps N w (epsOf b) * wordJ N b w σ * (TernaryThetaAffineSourceUnitary.normalizer N : ℂ) ^ (w.count Letter.sL) =
        r * epsOf b * (jacobiSym (g' 1 1) (g' 1 0).natAbs : ℂ) * zeta4 (g' 1 0) *
          ((g' 1 0 : ℂ) * σ + g' 1 1) ^ (expB b) := by
  obtain ⟨r1, hr1, h1⟩ := wm_word_transfer b w w' (hw.trans hw'.symm) (hw ▸ hc) σ
  obtain ⟨r2, hr2, h2⟩ := hWM σ
  refine ⟨r1 * r2, mul_pos hr1 hr2, ?_⟩
  rw [h1, h2]
  push_cast
  ring

end Weil
end DirichletWeylBound.POS.Equiv
