module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Cosets
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.WeilInvariance
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.Intertwine
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.KernelConcrete
public import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
import Mathlib

set_option maxSynthPendingDepth 3

/-!
# EQ-T3 Weil law, part 1: words, `wordRho`, `wordJ`, parity, the Gauss kernel (C1)

(Split off from `Skeleton.lean` so that the phase leaves of BLUEPRINT-POS-PHASE.md can import it.)

See `BLUEPRINT-POS-WEIL.md`.  Everything is phrased with **words** in the generators `S, T, T⁻¹` of
`SL₂(ℤ)`,
so no well-definedness of a global Weil representation is needed.

* (A) `wordMat`, `wordRho`, `wordJ`; `isWeil_word`: `A(g_w τ) = J_w(τ) · ρ(w) A(τ)`.
* (B) `exists_word`: every `g ∈ SL₂(ℤ)` is `g_w` for a word `w`.
* (C) `wordRho_kernel`: Gauss-kernel formula for `ρ(w)` on `fixed N` when the lower-left entry is
prime to `2N`.
* (D) `coset_lowerLeft`, `coset_intertwine`, `coset_phase`.
* (E) `coset_S_law`, the per-coset `S`-law, consumed by `cosetDensity_inverted_other`.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Equiv
open UpperHalfPlane RapidPeterssonPairing
open scoped MatrixGroups
open TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates TernaryThetaAffineSourceSpace
  TernaryThetaRectangularVectorPhase

namespace Weil

variable (N : ℕ) [NeZero N]

/-! ### Translation helpers (copied from `WeilIntertwine`, which imports this file) -/

/-- The `T`-phase on `Residues (width N) (period N)`. -/
abbrev tph (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) : ℂ :=
  TernaryThetaRectangularVectorTranslation.tPhase (width N) (period N) r

lemma T_zpow_smul_eq (m : ℤ) (τ : ℍ) : ModularGroup.T ^ m • τ = shiftBy m τ := by
  ext
  rw [UpperHalfPlane.modular_T_zpow_smul]
  simp [shiftBy, UpperHalfPlane.coe_vadd, add_comm]

lemma T_smul_eq_translate (τ : ℍ) : ModularGroup.T • τ = TernaryThetaCosetTranslation.translate τ
    := by
  ext
  rw [UpperHalfPlane.modular_T_smul]
  simp [TernaryThetaCosetTranslation.translate, add_comm]

lemma tph_ne_zero' (r : Residues (width N) (period N)) : tph N r ≠ 0 := by
  rw [tph, TernaryThetaRectangularVectorTranslation.tPhase_formula]
  exact Complex.exp_ne_zero _

lemma isWeil_shiftBy_int {b : Bool} {A : VecFun N} (hA : IsWeil N b A) (m : ℤ) (τ : ℍ)
    (r : Residues (width N) (period N)) : A r (shiftBy m τ) = tph N r ^ m * A r τ := by
  have hT : ∀ (x : ℍ), A r (TernaryThetaCosetTranslation.translate x) = tph N r * A r x := fun x =>
      hA.translate x r
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have : shiftBy ((i + 1 : ℤ) : ℝ) τ = TernaryThetaCosetTranslation.translate (shiftBy (i : ℤ) τ)
        := by
      ext; simp [shiftBy, TernaryThetaCosetTranslation.translate]; ring
    rw [this, hT, ih, zpow_add_one₀ (tph_ne_zero' N r)]
    ring
  | pred i ih =>
    have : shiftBy ((-(i : ℤ) : ℤ) : ℝ) τ = TernaryThetaCosetTranslation.translate (shiftBy ((-(i :
        ℤ) - 1 : ℤ) : ℝ) τ) := by
      ext; simp [shiftBy, TernaryThetaCosetTranslation.translate]; ring
    have h2 := hT (shiftBy ((-(i : ℤ) - 1 : ℤ) : ℝ) τ)
    rw [← this, ih] at h2
    rw [zpow_sub_one₀ (tph_ne_zero' N r)]
    have h0 := tph_ne_zero' N r
    have e : A r (shiftBy ((-(i : ℤ) - 1 : ℤ) : ℝ) τ) =
        (tph N r)⁻¹ * (tph N r * A r (shiftBy ((-(i : ℤ) - 1 : ℤ) : ℝ) τ)) := by field_simp
    rw [e, ← h2]
    ring

/-! ### (A) Words -/

/-- The letters `S`, `T`, `T⁻¹`. -/
inductive Letter
  | sL | tL | tiL
  deriving DecidableEq

/-- The `SL₂(ℤ)`-matrix of a letter. -/
def Letter.mat : Letter → SL(2, ℤ)
  | .sL => ModularGroup.S
  | .tL => ModularGroup.T
  | .tiL => ModularGroup.T⁻¹

/-- The matrix `g_w = ℓ₁ ℓ₂ ⋯ ℓₙ` of a word. -/
def wordMat : List Letter → SL(2, ℤ)
  | [] => 1
  | l :: w => l.mat * wordMat w

/-- Inverse of the diagonal operator `T N`. -/
def Tinv : (Residues (width N) (period N) → ℂ) →ₗ[ℂ] (Residues (width N) (period N) → ℂ) where
  toFun U r := (TernaryThetaRectangularVectorTranslation.tPhase (width N) (period N) r)⁻¹ * U r
  map_add' U V := by funext r; exact mul_add _ _ _
  map_smul' c U := by funext r; change _ * (c * _) = c * (_ * _); ring

/-- The finite-dimensional operator of a letter (`S N`, `T N`, `Tinv N`). -/
def Letter.rho : Letter → ((Residues (width N) (period N) → ℂ) →ₗ[ℂ] (Residues (width N) (period N)
    → ℂ))
  | .sL => S N
  | .tL => T N
  | .tiL => Tinv N

/-- `ρ(w) = ρ(ℓ₁) ∘ ⋯ ∘ ρ(ℓₙ)`. -/
def wordRho : List Letter → ((Residues (width N) (period N) → ℂ) →ₗ[ℂ] (Residues (width N) (period
    N) → ℂ))
  | [] => LinearMap.id
  | l :: w => (l.rho N).comp (wordRho w)

/-- The automorphy factor of a letter at `τ` (`sFactor` for `S`, `1` for `T^{±1}`). -/
def Letter.J (b : Bool) : Letter → ℍ → ℂ
  | .sL, τ => sFactor N b τ
  | _, _ => 1

/-- `J_{ℓ::w}(τ) = J_ℓ(g_w • τ) · J_w(τ)`. -/
def wordJ (b : Bool) : List Letter → ℍ → ℂ
  | [] => fun _ => 1
  | l :: w => fun τ => l.J N b (wordMat w • τ) * wordJ b w τ

variable {N}

/-! ### Parity (`ι : r ↦ -r`)

Numerics (`scripts/weil_lean/`, N = 1, 2): with Lean's `S = e(+polar)`, `T = e(+Q)`, the relation
`(ST)³ ∝ S²` holds on
each `ι`-eigenspace of `fixed N` but **fails on all of `fixed N`** (`S_Lean = S_std ∘ ι`, `ι` is not
scalar on `fixed N`;
for `N = 1`: dims `14 + 2`).  Consequently every statement about `ρ(w)` below is restricted to a
parity eigenspace
`U(-r) = ε U(r)`; `IsWeil` forces `ε = epsOf b` (`isWeil_parity`: `S² = n·ι` and `s(Sτ)s(τ)·n =
ε_b`, checked numerically). -/

/-- The sign `ε_b` of the parity eigenspace of a parity-`b` Weil vector (`+1` even, `-1` odd). -/
def epsOf (b : Bool) : ℂ := if b then -1 else 1

/-- `U` lies in the `ε`-eigenspace of `ι : r ↦ -r`. -/
def HasParity (ε : ℂ) (U : Residues (width N) (period N) → ℂ) : Prop := ∀ r, U (-r) = ε * U r

lemma sPhase_comm' (A B : ℕ) [NeZero A] [NeZero B] (r s : Residues A B) :
    sPhase A B r s = sPhase A B s r := by
  simp only [TernaryThetaRectangularVectorCharacters.sPhase_character, mul_comm s.1 r.1,
    mul_comm s.2.1 r.2.2, mul_comm s.2.2 r.2.1]
  ring

lemma star_sPhase' (A B : ℕ) [NeZero A] [NeZero B] (r t : Residues A B) :
    star (sPhase A B r t) = sPhase A B r (-t) := by
  have h := TernaryThetaRectangularVectorCharacters.sPhase_mul_star A B r 0 t
  have h0 : sPhase A B r 0 = 1 := by
    simp [TernaryThetaRectangularVectorCharacters.sPhase_character]
  rw [h0, one_mul, zero_sub] at h
  exact h

lemma sum_sPhase_mul' (A B : ℕ) [NeZero A] [NeZero B] (r t : Residues A B) :
    ∑ s, sPhase A B r s * sPhase A B s t = if r = -t then 2 * (A : ℂ) ^ 2 * (B : ℂ) ^ 2 else 0 := by
  have h := TernaryThetaRectangularVectorCharacters.sPhase_orthogonality A B r (-t)
  rw [← h]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [star_sPhase', neg_neg, sPhase_comm' A B r s, sPhase_comm' A B s t]

lemma S_S_apply (U : Residues (width N) (period N) → ℂ) (r : Residues (width N) (period N)) :
    S N (S N U) r = (TernaryThetaAffineSourceUnitary.normalizer N : ℂ) ^ 2 * U (-r) := by
  have hn : (TernaryThetaAffineSourceUnitary.normalizer N : ℂ) ^ 2 =
      2 * (width N : ℂ) ^ 2 * (period N : ℂ) ^ 2 := by
    exact_mod_cast TernaryThetaAffineSourceUnitary.normalizer_sq N
  change ∑ s, sPhase (width N) (period N) r s * ∑ t, sPhase (width N) (period N) s t * U t = _
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ t, ∑ s, sPhase (width N) (period N) r s * (sPhase (width N) (period N) s t * U t) =
      (if r = -t then 2 * (width N : ℂ) ^ 2 * (period N : ℂ) ^ 2 else 0) * U t := by
    intro t
    rw [← sum_sPhase_mul', Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by ring
  simp_rw [this]
  rw [Finset.sum_eq_single (-r)]
  · simp [hn]
  · intro t _ ht
    have : ¬ r = -t := fun h => ht (by rw [h]; simp)
    simp [this]
  · simp

lemma cpow_half_pair (c c' : ℂ) (hc : 0 < c.re) (h : c * c' = 4 * (Real.pi : ℂ) ^ 2) :
    ((Real.pi : ℂ) / c) ^ (1 / 2 : ℂ) * ((Real.pi : ℂ) / c') ^ (1 / 2 : ℂ) = 1 / 2 := by
  have hπ := Real.pi_pos
  have hc0 : c ≠ 0 := fun h0 => by simp [h0] at hc
  have harg : c.arg ≠ Real.pi := by
    have := Complex.arg_le_pi_div_two_iff.2 (Or.inl hc.le)
    intro h'; linarith
  have hπ0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hπ.ne'
  have hc'0 : c' ≠ 0 := fun h0 => by simp [h0] at h
  have hx : (Real.pi : ℂ) / c = ((Real.pi : ℝ) : ℂ) * c⁻¹ := div_eq_mul_inv _ _
  have hy : (Real.pi : ℂ) / c' = (((4 * Real.pi)⁻¹ : ℝ) : ℂ) * c := by
    rw [div_eq_iff hc'0, mul_assoc, h]
    push_cast
    field_simp
  have hxne : c⁻¹ ≠ 0 := inv_ne_zero hc0
  have hx0 : (Real.pi : ℂ) / c ≠ 0 := div_ne_zero hπ0 hc0
  have hy0 : (Real.pi : ℂ) / c' ≠ 0 := div_ne_zero hπ0 hc'0
  rw [Complex.cpow_def_of_ne_zero hx0, Complex.cpow_def_of_ne_zero hy0, ← Complex.exp_add]
  have hlx : Complex.log ((Real.pi : ℂ) / c) = (Real.log Real.pi : ℂ) - Complex.log c := by
    rw [hx, Complex.log_ofReal_mul hπ hxne, Complex.log_inv _ harg]; ring
  have hly : Complex.log ((Real.pi : ℂ) / c') = (Real.log (4 * Real.pi)⁻¹ : ℂ) + Complex.log c := by
    rw [hy, Complex.log_ofReal_mul (by positivity) hc0]
  rw [hlx, hly]
  have hr : Real.log Real.pi + Real.log (4 * Real.pi)⁻¹ = -(2 * Real.log 2) := by
    rw [← Real.log_mul hπ.ne' (by positivity), show Real.pi * (4 * Real.pi)⁻¹ = (2 ^ 2)⁻¹ by
      field_simp; norm_num, Real.log_inv, Real.log_pow]
    push_cast; ring
  have hc2 := congrArg (fun x : ℝ => (x : ℂ)) hr
  simp only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul] at hc2
  have : ((Real.log Real.pi : ℂ) - Complex.log c) * (1 / 2) +
      ((Real.log (4 * Real.pi)⁻¹ : ℂ) + Complex.log c) * (1 / 2) = -(Real.log 2 : ℂ) := by
    push_cast at hc2 ⊢
    linear_combination (1 / 2) * hc2
  rw [this, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log two_pos]
  push_cast; ring

lemma coefficient_mul_inverted (τ : ℍ) (i : Fin 3) :
    TernaryThetaFourierIntegral.coefficient τ i *
      TernaryThetaFourierIntegral.coefficient (TernaryThetaFourierInversion.inverted τ) i = 4 *
          (Real.pi : ℂ) ^ 2 := by
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hi : (TernaryThetaFourierInversion.inverted τ : ℂ) = -(τ : ℂ)⁻¹ :=
      TernaryThetaFourierInversion.inverted_coe τ
  have h1 : ∀ w : ℍ, ((w.im : ℂ) - Complex.I * w.re) = -Complex.I * (w : ℂ) := fun w => by
    apply Complex.ext <;> simp
  have h2 : ∀ w : ℍ, ((w.im : ℂ) + Complex.I * w.re) = Complex.I * star (w : ℂ) := fun w => by
    apply Complex.ext <;> simp
  have hs : star (TernaryThetaFourierInversion.inverted τ : ℂ) = -(star (τ : ℂ))⁻¹ := by
    rw [hi]; simp
  have hτ' : star (τ : ℂ) ≠ 0 := by simpa using hτ
  fin_cases i <;> simp only [TernaryThetaFourierIntegral.coefficient, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h1, h2, hi] <;>
    ((field_simp; ring_nf; simp) <;> exact mul_inv_cancel₀ (by simpa using hτ))

lemma factor_mul_inverted (τ : ℍ) :
    TernaryThetaFourierInversion.factor τ * TernaryThetaFourierInversion.factor
        (TernaryThetaFourierInversion.inverted τ) = 1 / 2 := by
  have h : ∀ i, ((Real.pi : ℂ) / TernaryThetaFourierIntegral.coefficient τ i) ^ (1 / 2 : ℂ) *
      ((Real.pi : ℂ) / TernaryThetaFourierIntegral.coefficient
          (TernaryThetaFourierInversion.inverted τ) i) ^ (1 / 2 : ℂ) = 1 / 2 :=
    fun i => cpow_half_pair _ _ (TernaryThetaFourierIntegral.coefficient_re_pos τ i)
      (coefficient_mul_inverted τ i)
  unfold TernaryThetaFourierInversion.factor
  simp only [Fin.prod_univ_three]
  have e : ∀ a b c d e f : ℂ, 2 * (a * b * c) * (2 * (d * e * f)) = 4 * ((a * d) * (b * e) * (c *
      f)) := by
    intros; ring
  rw [e, h 0, h 1, h 2]; norm_num

lemma sFactor_inverted_mul (b : Bool) (τ : ℍ) :
    sFactor N b (TernaryThetaFourierInversion.inverted τ) * sFactor N b τ *
      (TernaryThetaAffineSourceUnitary.normalizer N : ℂ) ^ 2 = epsOf b := by
  have hn : (TernaryThetaAffineSourceUnitary.normalizer N : ℂ) ^ 2 =
      2 * (width N : ℂ) ^ 2 * (period N : ℂ) ^ 2 := by
    exact_mod_cast TernaryThetaAffineSourceUnitary.normalizer_sq N
  have hfac := factor_mul_inverted τ
  have ha : (width N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne (width N)
  have hc : (period N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne (period N)
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hi1 : 0 < Real.sqrt τ.im := Real.sqrt_pos.mpr τ.im_pos
  have hi2 : 0 < Real.sqrt (TernaryThetaFourierInversion.inverted τ).im :=
    Real.sqrt_pos.mpr (TernaryThetaFourierInversion.inverted τ).im_pos
  have hj1 : 0 < τ.im ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos τ.im_pos _
  have hj2 : 0 < (TernaryThetaFourierInversion.inverted τ).im ^ (3 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (TernaryThetaFourierInversion.inverted τ).im_pos _
  cases b
  · simp only [sFactor, epsOf, Bool.false_eq_true, ite_false,
      TernaryThetaRectangularEvenPoisson.normalizedSFactor,
          TernaryThetaFourierInversion.inverted_involutive, hn]
    have hs1 : ((Real.sqrt τ.im : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi1.ne'
    have hs2 : ((Real.sqrt (TernaryThetaFourierInversion.inverted τ).im : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hi2.ne'
    generalize TernaryThetaFourierInversion.factor τ = f at *
    generalize TernaryThetaFourierInversion.factor (TernaryThetaFourierInversion.inverted τ) =
        g at *
    field_simp
    linear_combination 2 * hfac
  · have hs1 : (((τ.im ^ (3 / 2 : ℝ) : ℝ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj1.ne'
    have hs2 : ((((TernaryThetaFourierInversion.inverted τ).im ^ (3 / 2 : ℝ) : ℝ)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hj2.ne'
    have hst : star (TernaryThetaFourierInversion.inverted τ : ℂ) * star (τ : ℂ) = -1 := by
      rw [TernaryThetaFourierInversion.inverted_coe]
      have : star (τ : ℂ) ≠ 0 := by simpa using hτ
      rw [star_neg, star_inv₀]
      field_simp
    simp only [sFactor, epsOf, ite_true,
      TernaryThetaRectangularVectorPoisson.normalizedSFactor,
          TernaryThetaFourierInversion.inverted_involutive, hn]
    have h1 : star (TernaryThetaFourierInversion.inverted τ : ℂ) ≠ 0 := by
      intro h0; rw [h0] at hst; simp at hst
    have h2 : star (τ : ℂ) ≠ 0 := by simpa using hτ
    generalize TernaryThetaFourierInversion.factor τ = f at *
    generalize TernaryThetaFourierInversion.factor (TernaryThetaFourierInversion.inverted τ) =
        g at *
    generalize star (TernaryThetaFourierInversion.inverted τ : ℂ) = u at *
    generalize star (τ : ℂ) = v at *
    field_simp
    linear_combination 2 * hfac + hst

/-- **(P)** A Weil vector function takes values in the `ε_b`-eigenspace of `ι`.
Proof: `A(τ) = A(S(Sτ)) = s(Sτ) s(τ) · S² A(τ)` and `S² U = n · (U ∘ neg)` with `n = normalizer²`
(Fourier orthogonality of `sPhase`), and `sFactor b (Sτ) * sFactor b τ * n = ε_b` (numerically
checked; use
`weight_inverted_mul` for the modulus, branch computation for the phase). -/
theorem isWeil_parity {b : Bool} {A : VecFun N} (hA : IsWeil N b A) (τ : ℍ) :
    HasParity (epsOf b) (fun s => A s τ) := by
  have key : ∀ r, A r τ = epsOf b * A (-r) τ := by
    intro r
    have h1 : A r τ = sFactor N b (TernaryThetaFourierInversion.inverted τ) *
        S N (fun s => A s (TernaryThetaFourierInversion.inverted τ)) r := by
      have := hA.inverted (TernaryThetaFourierInversion.inverted τ) r
      rwa [TernaryThetaFourierInversion.inverted_involutive] at this
    have h2 : (fun s => A s (TernaryThetaFourierInversion.inverted τ)) =
        sFactor N b τ • S N (fun s => A s τ) :=
      funext fun s => by simpa using hA.inverted τ s
    rw [h1, h2, map_smul]
    simp only [Pi.smul_apply, smul_eq_mul, S_S_apply]
    rw [← sFactor_inverted_mul (N := N) b τ]
    ring
  intro r
  have := key (-r)
  rw [neg_neg] at this
  exact this

/-- **(A1)** For a Weil vector function `A`, `A(g_w τ) = J_w(τ) · ρ(w) A(τ)`.
Proof: induction on `w`; letters `T`/`T⁻¹` by `IsWeil.translate` / `isWeil_shiftBy_int`
(WeilIntertwine; copy the
four small lemmas `T_zpow_smul_eq`, `T_smul_eq_translate`, `tph`, `isWeil_shiftBy_int` into this
file or a new
`Weil/Basic.lean` imported by both, to avoid the import cycle), letter `S` by `IsWeil.inverted` and
`TernaryThetaFourierInversion.inverted_eq_S`. -/
theorem isWeil_word {b : Bool} {A : VecFun N} (hA : IsWeil N b A) (w : List Letter) (τ : ℍ)
    (r : Residues (width N) (period N)) :
    A r (wordMat w • τ) = wordJ N b w τ * wordRho N w (fun s => A s τ) r := by
  induction w generalizing r with
  | nil => simp [wordMat, wordJ, wordRho]
  | cons l w ih =>
    have hvec : (fun s => A s (wordMat w • τ)) = wordJ N b w τ • wordRho N w (fun s => A s τ) := by
      funext s; exact ih s
    have hmul : wordMat (l :: w) • τ = l.mat • (wordMat w • τ) := by
      simp only [wordMat]; rw [mul_smul]
    rw [hmul]
    cases l with
    | sL =>
      have h1 : ModularGroup.S • (wordMat w • τ) = TernaryThetaFourierInversion.inverted (wordMat w
          • τ) :=
        (TernaryThetaFourierInversion.inverted_eq_S _).symm
      simp only [Letter.mat]
      rw [h1, hA.inverted, hvec, map_smul]
      simp only [wordJ, Letter.J, Letter.rho, wordRho, LinearMap.comp_apply, Pi.smul_apply,
          smul_eq_mul]
      ring
    | tL =>
      have h1 : ModularGroup.T • (wordMat w • τ) = TernaryThetaCosetTranslation.translate (wordMat w
          • τ) :=
        T_smul_eq_translate _
      simp only [Letter.mat]
      rw [h1, hA.translate, hvec, map_smul]
      simp only [wordJ, Letter.J, Letter.rho, wordRho, LinearMap.comp_apply, Pi.smul_apply,
          smul_eq_mul]
      ring
    | tiL =>
      have h1 : ModularGroup.T⁻¹ • (wordMat w • τ) = shiftBy ((-1 : ℤ) : ℝ) (wordMat w • τ) := by
        rw [← T_zpow_smul_eq, zpow_neg_one]
      simp only [Letter.mat]
      rw [h1, isWeil_shiftBy_int N hA, zpow_neg_one, ih]
      simp only [wordJ, Letter.J, Letter.rho, wordRho, LinearMap.comp_apply,
        Tinv]
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      ring

/-! ### (B) Existence of words -/

/-- **(B1)** Every element of `SL₂(ℤ)` is the matrix of a word
(`SpecialLinearGroup.SL2Z_generators`,
`S⁻¹ = S³`, closure induction). -/
theorem exists_word (g : SL(2, ℤ)) : ∃ w : List Letter, wordMat w = g := by
  have hmul : ∀ u v : List Letter, wordMat (u ++ v) = wordMat u * wordMat v := by
    intro u v
    induction u with
    | nil => simp [wordMat]
    | cons l u ih => simp [wordMat, ih, mul_assoc]
  have hSinv : ModularGroup.S⁻¹ = ModularGroup.S * ModularGroup.S * ModularGroup.S := by
    decide
  have hlinv : ∀ l : Letter, ∃ w : List Letter, wordMat w = l.mat⁻¹ := by
    intro l
    cases l with
    | sL => exact ⟨[.sL, .sL, .sL], by simp [wordMat, Letter.mat, hSinv, mul_assoc]⟩
    | tL => exact ⟨[.tiL], by simp [wordMat, Letter.mat]⟩
    | tiL => exact ⟨[.tL], by simp [wordMat, Letter.mat]⟩
  have hinv : ∀ w : List Letter, ∃ w' : List Letter, wordMat w' = (wordMat w)⁻¹ := by
    intro w
    induction w with
    | nil => exact ⟨[], by simp [wordMat]⟩
    | cons l w ih =>
      obtain ⟨w', hw'⟩ := ih
      obtain ⟨u, hu⟩ := hlinv l
      exact ⟨w' ++ u, by rw [hmul, hw', hu]; simp [wordMat]⟩
  have hg : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    simp [SpecialLinearGroup.SL2Z_generators]
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨[.sL], by simp [wordMat, Letter.mat]⟩
    · exact ⟨[.tL], by simp [wordMat, Letter.mat]⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u ++ v, hmul u v⟩
  | inv x _ hx =>
    obtain ⟨u, rfl⟩ := hx
    exact hinv u

/-! ### (C) Gauss kernel -/

/-- The level modulus used for the inverse of the lower-left entry. -/
def kernelLevel (N : ℕ) : ℕ := 2 * (4 * N) ^ 2

/-- The Gauss kernel of `[[a,b],[c,d]]` with `c * cInv ≡ 1 (mod kernelLevel N)`:
`K(r,s) = tPhase(r)^(a·cInv) · sPhase(r,s)^cInv · tPhase(s)^(d·cInv)` (`e(cInv(aQ(r) + B(r,s) +
dQ(s)))`). -/
def gaussKernel (a d cInv : ℤ) (r s : Residues (width N) (period N)) : ℂ :=
  TernaryThetaRectangularVectorTranslation.tPhase (width N) (period N) r ^ (a * cInv) *
    sPhase (width N) (period N) r s ^ cInv *
    TernaryThetaRectangularVectorTranslation.tPhase (width N) (period N) s ^ (d * cInv)

/-! #### Proof of (C1): Heisenberg intertwining (see `Kernel.lean`, `KernelConcrete.lean`) -/

/-- The concrete quadratic module `Residues (width N) (period N)` with exponent `kernelLevel N`. -/
def wq (N : ℕ) [NeZero N] : Heis.QuadData (Residues (width N) (period N)) :=
  Heis.quadData (width N) (period N) (kernelLevel N)
    ⟨2, by unfold width kernelLevel; ring⟩ ⟨8 * N, by unfold period kernelLevel; ring⟩

lemma wq_Sop : (wq N).Sop = S N := rfl
lemma wq_Top : (wq N).Top = T N := rfl
lemma wq_Tiop : (wq N).Tiop = Tinv N := rfl

lemma sl_mul_apply (g h : SL(2, ℤ)) (i j : Fin 2) : (g * h) i j = g i 0 * h 0 j + g i 1 *
    h 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma S_entries : (ModularGroup.S : SL(2, ℤ)) 0 0 = 0 ∧ (ModularGroup.S : SL(2, ℤ)) 0 1 = -1 ∧
    (ModularGroup.S : SL(2, ℤ)) 1 0 = 1 ∧ (ModularGroup.S : SL(2, ℤ)) 1 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ModularGroup.S]

lemma T_entries : (ModularGroup.T : SL(2, ℤ)) 0 0 = 1 ∧ (ModularGroup.T : SL(2, ℤ)) 0 1 = 1 ∧
    (ModularGroup.T : SL(2, ℤ)) 1 0 = 0 ∧ (ModularGroup.T : SL(2, ℤ)) 1 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ModularGroup.T]

lemma Ti_entries : (ModularGroup.T⁻¹ : SL(2, ℤ)) 0 0 = 1 ∧ (ModularGroup.T⁻¹ : SL(2, ℤ)) 0 1 = -1 ∧
    (ModularGroup.T⁻¹ : SL(2, ℤ)) 1 0 = 0 ∧ (ModularGroup.T⁻¹ : SL(2, ℤ)) 1 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [Matrix.SpecialLinearGroup.coe_inv]; simp [Matrix.adjugate_fin_two, ModularGroup.T])

/-- The sign `(-1)^{#S}` of a word. -/
def wordSign (w : List Letter) : ℤ := (-1) ^ w.count Letter.sL

lemma wordSign_mul_self (w : List Letter) : wordSign w * wordSign w = 1 := by
  unfold wordSign; rw [← mul_pow]; simp

/-- **(C1a)** `ρ(w) W(x,y) = λ · W(G_w (x,y)) ρ(w)` with `G_w = (-1)^{#S} [[d,-c],[-b,a]]`. -/
theorem wordRho_intertwines (w : List Letter) :
    (wq N).Intertwines (wordRho N w) (wordSign w * wordMat w 1 1) (-(wordSign w * wordMat w 1 0))
      (-(wordSign w * wordMat w 0 1)) (wordSign w * wordMat w 0 0) := by
  induction w with
  | nil =>
    refine (wq N).intertwines_congr (wq N).intertwines_id ?_ ?_ ?_ ?_ <;> simp [wordSign, wordMat]
  | cons l w ih =>
    have hdet : (wordMat w 0 0) * (wordMat w 1 1) - (wordMat w 0 1) * (wordMat w 1 0) = 1 := by
      have := (wordMat w).det_coe
      rw [Matrix.det_fin_two] at this
      exact this
    have hs : wordSign w * wordSign w = 1 := wordSign_mul_self w
    cases l with
    | sL =>
      have h := (wq N).intertwines_comp (wq N).intertwines_S ih (by norm_num)
      rw [wq_Sop] at h
      have hsg : wordSign (Letter.sL :: w) = - wordSign w := by simp [wordSign, pow_succ]
      refine (wq N).intertwines_congr h ?_ ?_ ?_ ?_ <;>
        simp only [wordMat, Letter.mat, hsg, sl_mul_apply, S_entries.1, S_entries.2.1,
            S_entries.2.2.1,
          S_entries.2.2.2] <;> ring
    | tL =>
      have h := (wq N).intertwines_comp (wq N).intertwines_T ih (by norm_num)
      rw [wq_Top] at h
      have hsg : wordSign (Letter.tL :: w) = wordSign w := by simp [wordSign]
      refine (wq N).intertwines_congr h ?_ ?_ ?_ ?_ <;>
        simp only [wordMat, Letter.mat, hsg, sl_mul_apply, T_entries.1, T_entries.2.1,
            T_entries.2.2.1,
          T_entries.2.2.2] <;> ring
    | tiL =>
      have h := (wq N).intertwines_comp (wq N).intertwines_Ti ih (by norm_num)
      rw [wq_Tiop] at h
      have hsg : wordSign (Letter.tiL :: w) = wordSign w := by simp [wordSign]
      refine (wq N).intertwines_congr h ?_ ?_ ?_ ?_ <;>
        simp only [wordMat, Letter.mat, hsg, sl_mul_apply, Ti_entries.1, Ti_entries.2.1,
            Ti_entries.2.2.1,
          Ti_entries.2.2.2] <;> ring

lemma S_injective : Function.Injective (S N) := by
  intro U V h
  apply TernaryThetaAffineSourceUnitary.norm_preserving_injective _
    (TernaryThetaAffineSourceUnitary.unitaryS_normSq N)
  change (TernaryThetaAffineSourceUnitary.normalizer N : ℂ)⁻¹ • S N U =
    (TernaryThetaAffineSourceUnitary.normalizer N : ℂ)⁻¹ • S N V
  rw [h]

lemma T_injective : Function.Injective (T N) :=
  TernaryThetaAffineSourceUnitary.norm_preserving_injective _
      (TernaryThetaAffineSourceUnitary.T_normSq N)

lemma Tinv_injective : Function.Injective (Tinv N) := by
  intro U V h
  funext r
  have := congrFun h r
  simp only [Tinv, LinearMap.coe_mk, AddHom.coe_mk] at this
  exact (mul_right_injective₀ (inv_ne_zero (tph_ne_zero' N r))) this

lemma wordRho_injective (w : List Letter) : Function.Injective (wordRho N w) := by
  induction w with
  | nil => exact fun _ _ h => h
  | cons l w ih =>
    have : Function.Injective (l.rho N) := by
      cases l
      · exact S_injective
      · exact T_injective
      · exact Tinv_injective
    exact this.comp ih

/-- The kernel constant `κ(w) = (ρ(w) δ₀)(0)` of a word (BLUEPRINT-POS-PHASE §4, L1). -/
def kappaW (N : ℕ) [NeZero N] (w : List Letter) : ℂ := wordRho N w (Pi.single 0 1) 0

/-- The constant of `wordRho_kernel` on the parity-`ε` eigenspace: `ε · κ(w)` if `#S(w)` is even,
else `κ(w)`. -/
def kapEps (N : ℕ) [NeZero N] (w : List Letter) (ε : ℂ) : ℂ :=
  if Even (w.count Letter.sL) then ε * kappaW N w else kappaW N w

lemma wordSign_eq_one_iff (w : List Letter) : wordSign w = 1 ↔ Even (w.count Letter.sL) := by
  unfold wordSign
  exact neg_one_pow_eq_one_iff_even (by norm_num)

/-- **(C1)** Gauss-kernel formula for `ρ(w)` on a parity eigenspace of `fixed N`.

*Numerically verified (`scripts/weil_lean/t2.py`; Lean conventions `T = e(+Q)`, `S =
e(+polar)`, Lean's
`Γ₀(N)`-action, `N = 1, 2`; random words `S T^{k₁} S ⋯` with `c = ±3, ±5, ±7, ±9, ±13, ±15, ±17`,
any word with
`c` prime to `2N`)*: for each `ε = ±1` there is `κ ≠ 0` (`|κ|` a power of `√n`, `n =
2·width²·period²`) with
`ρ(w) U = κ · K U` on `fixed N ∩ {U(-r) = ε U(r)}`, `K = [e(c̄(aQ(r) + B(r,s) + dQ(s)))]`.  On a
parity eigenspace
the sign of the `B` term is immaterial (`K_{+B} U = ε K_{-B} U`).  **Without the parity restriction
the statement
is false**: on all of `fixed N` the correct sign of `B` is `(-1)^{#S(w)}`-dependent, and `#S` is not
determined by
`wordMat w` (e.g. `(ST)³` vs `S²`). -/
theorem wordRho_kernel (w : List Letter) (_hc : ((wordMat w) 1 0).natAbs.Coprime (2 * N)) (cInv : ℤ)
    (hcInv : (kernelLevel N : ℤ) ∣ (wordMat w) 1 0 * cInv - 1) (ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    kapEps N w ε ≠ 0 ∧ ∀ U ∈ fixed N, HasParity ε U → ∀ r, wordRho N w U r =
      kapEps N w ε * ∑ s, gaussKernel (wordMat w 0 0) (wordMat w 1 1) cInv r s * U s := by
  have hdet : (wordMat w 0 0) * (wordMat w 1 1) - (wordMat w 0 1) * (wordMat w 1 0) = 1 := by
    have := (wordMat w).det_coe
    rw [Matrix.det_fin_two] at this
    exact this
  obtain ⟨κ0, hκ0, hκ⟩ := (wq N).kernel_of_word (X := wordRho N w) hdet (wordSign_mul_self w) hcInv
    (wordRho_intertwines w)
  have hκne : κ0 ≠ 0 := by
    intro h0
    have hz : wordRho N w (Pi.single 0 1) = wordRho N w 0 := by
      funext r
      rw [hκ, h0, zero_mul]; simp
    have := congrFun (wordRho_injective w hz) 0
    simp at this
  have hsq := wordSign_mul_self w
  have hsg : wordSign w = 1 ∨ wordSign w = -1 := Int.eq_one_or_neg_one_of_mul_eq_one' hsq |>.elim
    (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hκ0' : κ0 = kappaW N w := hκ0
  rcases hsg with hsg | hsg
  · -- even number of `S`: kernel with `s^{-C}`; flip `s ↦ -s` using the parity of `U`
    have hev : Even (w.count Letter.sL) := (wordSign_eq_one_iff w).1 hsg
    have hke : kapEps N w ε = κ0 * ε := by rw [kapEps, ite_eq_left hev, hκ0', mul_comm]
    rw [hke]
    refine ⟨mul_ne_zero hκne (by rcases hε with rfl | rfl <;> simp), fun U _ hU r => ?_⟩
    rw [hκ, hsg]
    have : ∑ s, (wq N).kern (wordMat w 0 0) (wordMat w 1 1) cInv (-(1 * cInv)) r s * U s =
        ε * ∑ s, gaussKernel (wordMat w 0 0) (wordMat w 1 1) cInv r s * U s := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.neg _) _ _ fun s => ?_
      have hg : gaussKernel (wordMat w 0 0) (wordMat w 1 1) cInv r (-s) =
          (wq N).kern (wordMat w 0 0) (wordMat w 1 1) cInv (-(1 * cInv)) r s := by
        simp only [gaussKernel, Heis.QuadData.kern, wq, Heis.quadData]
        have ht : TernaryThetaRectangularVectorTranslation.tPhase (width N) (period N) (-s) =
            TernaryThetaRectangularVectorTranslation.tPhase (width N) (period N) s := (wq N).t_neg s
        have hs' : sPhase (width N) (period N) r (-s) = (sPhase (width N) (period N) r s)⁻¹ :=
          (wq N).s_neg_right r s
        rw [ht, hs', inv_zpow', one_mul]
      have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
      change _ = ε * (gaussKernel _ _ cInv r (-s) * U (-s))
      rw [hg, hU s]
      linear_combination (-(((wq N).kern (wordMat w 0 0) (wordMat w 1 1) cInv (-(1 * cInv)) r s) *
          U s)) * hε2
    rw [this]; ring
  · have hev : ¬ Even (w.count Letter.sL) := fun h => by
      have := (wordSign_eq_one_iff w).2 h
      rw [hsg] at this; omega
    have hke : kapEps N w ε = κ0 := by rw [kapEps, ite_eq_right hev, hκ0']
    rw [hke]
    refine ⟨hκne, fun U _ _ r => ?_⟩
    rw [hκ, hsg]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [gaussKernel, Heis.QuadData.kern, wq, Heis.quadData]

end Weil
end DirichletWeylBound.POS.Equiv
