module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Cosets
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.Skeleton
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.CpowWrap
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.PhaseAssembly
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.CosetPhase
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.WeilInvariance
public import LeanEval.DirichletWeyl.WeylBoundDraft.HalfPlaneRapidDecay
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

set_option maxSynthPendingDepth 3

/-!
# EQ-T3, step (W): per-coset Weil intertwining

For Weil vectors `A, B` of the same parity `b` the *per-coset densities*
`Φ_c(A,B)(τ) = w_b(τ) Σ_r coeff_c A_{π_c r}(M_c τ) conj B_r(τ)` (a single term of `⟨𝒯A,B⟩`) and
`Ψ_c(A,B)(τ) = w_b(τ) Σ_r A_r(τ) conj(coeff_c B_{π_c r}(M_c τ))` (a single term of `⟨A,𝒯B⟩`)
are permuted by the right `SL₂(ℤ)`-action on cosets: `Φ_c(γτ) = Φ_{c·γ}(τ)`.  The proof is a finite check on the
generators `T`, `S` (ported `T`/`S` laws of `IsWeil`, the permutations `δ, σ` of `FullThetaPrimeResidue`, and the
weight factors `ρ_c` — even: `dil: p^{-1}`, `shift: p`, `twist: 1`, odd the inverses — which are exactly the ratios of
the coefficients `Coset.coeff`).  Sanity check at `c = dil`, `γ = S`, even parity: `A(p²·(-1/τ)) = A(S(τ/p²))`
contributes `|s(τ/p²)| = |τ|^{1/2}/p`, `B(Sτ)` contributes `|τ|^{1/2}`, `w(Sτ) = √y/|τ|`, so
`|Φ_dil(Sτ)| ~ √y p^{-3/2}`, `= |coeff_shift| w(τ)`, matching `Φ_{shift 0}(τ)`.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Equiv
open UpperHalfPlane RapidPeterssonPairing
open scoped MatrixGroups

/-- Polynomial growth at the cusp (on the region `Im τ ≥ 1/2`). -/
def PolyGrowth (F : ℍ → ℂ) : Prop := ∃ (C : ℝ) (k : ℕ), ∀ τ : ℍ, 1 / 2 ≤ τ.im → ‖F τ‖ ≤ C * τ.im ^ k

variable (p N : ℕ) [Fact p.Prime] [NeZero N] (h : p.Coprime (2 * N))

/-- Per-coset density of `⟨𝒯_p A, B⟩`. -/
def cosetDensity (b : Bool) (c : Coset p) (A B : VecFun N) (τ : ℍ) : ℂ :=
  (weight b τ : ℂ) * ∑ r, Coset.coeff p b c * A (Coset.perm p N h c r) (Coset.point p N c τ) * star (B r τ)

/-- Per-coset density of `⟨A, 𝒯_p B⟩`. -/
def cosetDensityStar (b : Bool) (c : Coset p) (A B : VecFun N) (τ : ℍ) : ℂ :=
  (weight b τ : ℂ) * ∑ r, A r τ * star (Coset.coeff p b c * B (Coset.perm p N h c r) (Coset.point p N c τ))

lemma cosetDensityStar_eq_star (b : Bool) (c : Coset p) (A B : VecFun N) (τ : ℍ) :
    cosetDensityStar p N h b c A B τ = star (cosetDensity p N h b c B A τ) := by
  simp only [cosetDensityStar, cosetDensity, star_mul', star_sum, star_star, Complex.star_def,
    Complex.conj_ofReal]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [map_mul, Complex.conj_conj]
  ring

variable {p N h}

omit [Fact p.Prime] in
lemma unit_mul_inv {p : ℕ} {M : ℕ} (hc : p.Coprime M) :
    (p : ZMod M) * ((ZMod.unitOfCoprime p hc)⁻¹ : (ZMod M)ˣ) = 1 := by
  have := (ZMod.unitOfCoprime p hc).mul_inv
  rwa [ZMod.coe_unitOfCoprime] at this

section TranslatePhases

open TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates

/-- The `T`-phase on `Residues (width N) (period N)`. -/
abbrev tph (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) : ℂ :=
  TernaryThetaRectangularVectorTranslation.tPhase (width N) (period N) r

lemma e_nat_mul (n : ℕ) (x : ℝ) :
    TernaryThetaCosetTranslation.e ((n : ℝ) * x) = TernaryThetaCosetTranslation.e x ^ n := by
  unfold TernaryThetaCosetTranslation.e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma norm_e (x : ℝ) : ‖TernaryThetaCosetTranslation.e x‖ = 1 := by
  unfold TernaryThetaCosetTranslation.e
  exact Complex.norm_exp_ofReal_mul_I _

variable (N) in
lemma norm_tph (r : Residues (width N) (period N)) : ‖tph N r‖ = 1 := by
  rw [tph, TernaryThetaRectangularVectorTranslation.tPhase_formula]
  exact norm_e _

variable (N) in
lemma tph_ne_zero (r : Residues (width N) (period N)) : tph N r ≠ 0 :=
  norm_pos_iff.mp (by rw [norm_tph]; exact one_pos)

variable (N) in
lemma tph_mul_star (r : Residues (width N) (period N)) : tph N r * star (tph N r) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_tph]
  simp

variable (N) in
lemma tph_residue (v : Fin 3 → ℤ) :
    tph N (TernaryThetaRectangularDiscriminant.residue (width N) (period N) v) =
      TernaryThetaCosetTranslation.e ((v 0 : ℝ) ^ 2 / (4 * (width N : ℝ) ^ 2) +
        (v 1 : ℝ) * (v 2 : ℝ) / (period N : ℝ)) := by
  rw [tph, ← TernaryThetaAffineSourcePhases.tPhase_residue,
    TernaryThetaRectangularVectorKernel.quadratic_realParameter,
    TernaryThetaRectangularDual.quadratic_parameter]
  push_cast
  rfl

variable (N) in
lemma tph_pow_sixteen (r : Residues (width N) (period N)) : tph N r ^ (16 * N ^ 2) = 1 := by
  obtain ⟨v, rfl⟩ := TernaryThetaRectangularDiscriminant.residue_surjective (width N) (period N) r
  rw [tph_residue, ← e_nat_mul]
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have : ((16 * N ^ 2 : ℕ) : ℝ) * ((v 0 : ℝ) ^ 2 / (4 * (width N : ℝ) ^ 2) +
        (v 1 : ℝ) * (v 2 : ℝ) / (period N : ℝ)) = ((v 0 ^ 2 + 4 * N * v 1 * v 2 : ℤ) : ℝ) := by
    simp only [width, period]
    push_cast
    field_simp
    ring
  rw [this]
  exact TernaryThetaCosetTranslation.e_int _

variable (N) in
lemma tph_scalar (p : ℕ) [Fact p.Prime] (h : p.Coprime (2 * N)) (r : Residues (width N) (period N)) :
    tph N (FullThetaPrimeScalar.scalar p N h r) = tph N r ^ (p ^ 2) := by
  obtain ⟨v, rfl⟩ := TernaryThetaRectangularDiscriminant.residue_surjective (width N) (period N) r
  rw [FullThetaPrimeScalar.scalar_residue, tph_residue, tph_residue, ← e_nat_mul]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

variable (N) in
lemma tph_delta (p : ℕ) [Fact p.Prime] (h : p.Coprime (2 * N)) (r : Residues (width N) (period N)) :
    tph N (FullThetaPrimeResidue.delta p N h r) = tph N r := by
  obtain ⟨v, rfl⟩ := TernaryThetaRectangularDiscriminant.residue_surjective (width N) (period N) r
  set q : ℤ := ((((ZMod.unitOfCoprime p (FullThetaPrimeScalar.good_second p N h))⁻¹ : (ZMod (period N))ˣ) :
    ZMod (period N)).val : ℤ) with hq
  have hqp : ((q * p : ℤ) : ZMod (period N)) = 1 := by
    have := unit_mul_inv (p := p) (FullThetaPrimeScalar.good_second p N h)
    simp only [hq]
    push_cast
    rw [ZMod.natCast_zmod_val]
    rw [mul_comm]; exact this
  have hr : FullThetaPrimeResidue.delta p N h (TernaryThetaRectangularDiscriminant.residue (width N) (period N) v) =
      TernaryThetaRectangularDiscriminant.residue (width N) (period N) ![v 0, q * v 1, p * v 2] := by
    simp only [FullThetaPrimeResidue.delta, TernaryThetaRectangularDiscriminant.residue,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp [FullThetaPrimeScalar.unitMul, hq]
    · simp [FullThetaPrimeScalar.unitMul]
  rw [hr, tph_residue, tph_residue]
  apply TernaryThetaCosetTranslation.e_eq_of_integral_sub
  have hd : ((period N : ℕ) : ℤ) ∣ q * p - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast at hqp ⊢; rw [hqp]; simp
  obtain ⟨t, ht⟩ := hd
  refine ⟨(v 1) * (v 2) * t, ?_⟩
  have hR : (period N : ℝ) ≠ 0 := by
    have : NeZero (period N) := inferInstance
    exact_mod_cast this.ne
  have ht' : (q : ℝ) * p - 1 = (period N : ℝ) * t := by exact_mod_cast ht
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  field_simp
  linear_combination (4 * (v 1 : ℝ) * v 2) * ht'

end TranslatePhases

section TranslateCosets

open TernaryThetaCosetTranslation (translate)
open TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates

lemma T_zpow_smul_eq (m : ℤ) (τ : ℍ) : ModularGroup.T ^ m • τ = shiftBy m τ := by
  ext
  rw [UpperHalfPlane.modular_T_zpow_smul]
  simp [shiftBy, UpperHalfPlane.coe_vadd, add_comm]

lemma T_smul_eq_translate (τ : ℍ) : ModularGroup.T • τ = translate τ := by
  ext
  rw [UpperHalfPlane.modular_T_smul]
  simp [TernaryThetaCosetTranslation.translate, add_comm]

lemma isWeil_shiftBy_int {b : Bool} {A : VecFun N} (hA : IsWeil N b A) (m : ℤ) (τ : ℍ)
    (r : Residues (width N) (period N)) : A r (shiftBy m τ) = tph N r ^ m * A r τ := by
  have hT : ∀ (x : ℍ), A r (translate x) = tph N r * A r x := fun x => hA.translate x r
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have : shiftBy ((i + 1 : ℤ) : ℝ) τ = translate (shiftBy (i : ℤ) τ) := by
      ext; simp [shiftBy, translate]; ring
    rw [this, hT, ih, zpow_add_one₀ (tph_ne_zero N r)]
    ring
  | pred i ih =>
    have : shiftBy ((-(i : ℤ) : ℤ) : ℝ) τ = translate (shiftBy ((-(i : ℤ) - 1 : ℤ) : ℝ) τ) := by
      ext; simp [shiftBy, translate]; ring
    have h2 := hT (shiftBy ((-(i : ℤ) - 1 : ℤ) : ℝ) τ)
    rw [← this, ih] at h2
    rw [zpow_sub_one₀ (tph_ne_zero N r)]
    have h0 := tph_ne_zero N r
    have e : A r (shiftBy ((-(i : ℤ) - 1 : ℤ) : ℝ) τ) =
        (tph N r)⁻¹ * (tph N r * A r (shiftBy ((-(i : ℤ) - 1 : ℤ) : ℝ) τ)) := by field_simp
    rw [e, ← h2]
    ring

/-- Right translation by `T` on cosets is determined by `M_c (τ+1) = T^m M_{c'} τ`. -/
lemma act_T_eq_of_point {c c' : Coset p} (m : ℤ)
    (hpt : ∀ τ, Coset.point p N c (translate τ) = shiftBy m (Coset.point p N c' τ)) :
    Coset.act p N h ModularGroup.T c = c' := by
  obtain ⟨g', hg'⟩ := Coset.act_spec p N h ModularGroup.T c
  refine coset_eq_of_point p N h _ c' (g'⁻¹ * ModularGroup.T ^ m) fun τ => ?_
  have h1 := hg' τ
  rw [T_smul_eq_translate, hpt, ← T_zpow_smul_eq] at h1
  rw [mul_smul, h1, inv_smul_smul]

lemma cosetDensity_translate_of {b : Bool} {A B : VecFun N} (hA : IsWeil N b A) (hB : IsWeil N b B)
    {c c' : Coset p} (m : ℤ)
    (hpt : ∀ τ, Coset.point p N c (translate τ) = shiftBy m (Coset.point p N c' τ))
    (hperm : ∀ r, Coset.perm p N h c' r = Coset.perm p N h c r)
    (hcoef : Coset.coeff p b c' = Coset.coeff p b c)
    (hph : ∀ r, tph N (Coset.perm p N h c r) ^ m = tph N r) (τ : ℍ) :
    cosetDensity p N h b c A B (translate τ) = cosetDensity p N h b c' A B τ := by
  unfold cosetDensity
  have hw : weight b (translate τ) = weight b τ := by simp [weight]
  rw [hw]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  have hBt : B r (translate τ) = tph N r * B r τ := hB.translate τ r
  rw [hpt, isWeil_shiftBy_int hA, hBt, hperm, hcoef, hph r]
  rw [star_mul']
  have := tph_mul_star N r
  linear_combination (Coset.coeff p b c * A (Coset.perm p N h c r) (Coset.point p N c' τ) * star (B r τ)) * this

omit h in
lemma exists_shift_translate (β : ZMod (p ^ 2)) (h : p.Coprime (2 * N)) :
    ∃ (β' : ZMod (p ^ 2)) (m : ℤ),
      ((p ^ 2 : ℕ) : ℤ) * m = 1 + 16 * (N : ℤ) ^ 2 * ((β.val : ℤ) - (β'.val : ℤ)) := by
  obtain ⟨u, hu⟩ := (isUnit_fourN_sq (N := N) (p ^ 2) (h.pow_left 2)).exists_right_inv
  have hdvd : ((p ^ 2 : ℕ) : ℤ) ∣ 1 + 16 * (N : ℤ) ^ 2 * ((β.val : ℤ) - ((β + u).val : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [ZMod.natCast_zmod_val] at hu ⊢
    linear_combination (-1 : ZMod (p ^ 2)) * hu
  obtain ⟨m, hm⟩ := hdvd
  exact ⟨β + u, m, hm.symm⟩

theorem cosetDensity_translate_dil {b : Bool} {A B : VecFun N} (hA : IsWeil N b A) (hB : IsWeil N b B)
    (τ : ℍ) :
    cosetDensity p N h b .dil A B (TernaryThetaCosetTranslation.translate τ) =
      cosetDensity p N h b (Coset.act p N h (ModularGroup.T) .dil) A B τ := by
  have hpt : ∀ τ, Coset.point p N (.dil : Coset p) (translate τ) =
      shiftBy (((p ^ 2 : ℕ) : ℤ) : ℝ) (Coset.point p N (.dil : Coset p) τ) := by
    intro τ
    ext
    simp only [Coset.point, coe_up, shiftBy]
    simp [translate]
    ring
  rw [act_T_eq_of_point (h := h) _ hpt]
  refine cosetDensity_translate_of hA hB _ hpt (fun _ => rfl) rfl (fun r => ?_) τ
  have := tph_scalar N p h ((Coset.perm p N h .dil r))
  rw [zpow_natCast]
  simp only [Coset.perm, Coset.permEquiv, Equiv.trans_apply, Equiv.apply_symm_apply] at this ⊢
  rw [← this, tph_delta]

theorem cosetDensity_translate_shift {b : Bool} {A B : VecFun N} (hA : IsWeil N b A) (hB : IsWeil N b B)
    (β : ZMod (p ^ 2)) (τ : ℍ) :
    cosetDensity p N h b (.shift β) A B (TernaryThetaCosetTranslation.translate τ) =
      cosetDensity p N h b (Coset.act p N h (ModularGroup.T) (.shift β)) A B τ := by
  obtain ⟨β', m, hm⟩ := exists_shift_translate (N := N) β h
  have hpt : ∀ τ, Coset.point p N (.shift β : Coset p) (translate τ) =
      shiftBy (m : ℝ) (Coset.point p N (.shift β' : Coset p) τ) := by
    intro τ
    have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hm' : ((p : ℂ) ^ 2) * m = 1 + 16 * (N : ℂ) ^ 2 * ((β.val : ℂ) - (β'.val : ℂ)) := by
      exact_mod_cast hm
    ext
    simp only [Coset.point, FullThetaPrimeFilter.target_coe, shiftBy]
    simp [translate, -ZMod.natCast_val]
    field_simp
    linear_combination (-1 : ℂ) * hm'
  rw [act_T_eq_of_point (h := h) _ hpt]
  refine cosetDensity_translate_of hA hB _ hpt (fun _ => rfl) rfl (fun r => ?_) τ
  have h1 := tph_scalar N p h (FullThetaPrimeResidue.delta p N h r)
  have h2 : tph N (Coset.perm p N h (.shift β : Coset p) r) = tph N r ^ (p ^ 2) := by
    simp only [Coset.perm, Coset.permEquiv, Equiv.trans_apply]
    rw [h1, tph_delta]
  rw [h2, ← zpow_natCast, ← zpow_mul]
  have ht := tph_pow_sixteen N r
  have : ((p ^ 2 : ℕ) : ℤ) * m = 1 + ((16 * N ^ 2 : ℕ) : ℤ) * ((β.val : ℤ) - (β'.val : ℤ)) := by
    rw [hm]; push_cast; ring
  rw [this, zpow_add₀ (tph_ne_zero N r), zpow_mul, zpow_natCast, ht]
  simp

theorem cosetDensity_translate_twist {b : Bool} {A B : VecFun N} (hA : IsWeil N b A) (hB : IsWeil N b B)
    (k : ZMod p) (τ : ℍ) :
    cosetDensity p N h b (.twist k) A B (TernaryThetaCosetTranslation.translate τ) =
      cosetDensity p N h b (Coset.act p N h (ModularGroup.T) (.twist k)) A B τ := by
  have hpt : ∀ τ, Coset.point p N (.twist k : Coset p) (translate τ) =
      shiftBy (((1 : ℤ)) : ℝ) (Coset.point p N (.twist k : Coset p) τ) := by
    intro τ
    ext
    simp [Coset.point, shiftBy, translate]
    ring
  rw [act_T_eq_of_point (h := h) _ hpt]
  refine cosetDensity_translate_of hA hB _ hpt (fun _ => rfl) rfl (fun r => ?_) τ
  simp [Coset.perm, Coset.permEquiv, tph_delta]

end TranslateCosets

/-- **(W, generator `T`)** `Φ_c(τ+1) = Φ_{c·T}(τ)` for Weil `A, B` of parity `b`. -/
theorem cosetDensity_translate {b : Bool} {A B : VecFun N} (hA : IsWeil N b A) (hB : IsWeil N b B)
    (c : Coset p) (τ : ℍ) :
    cosetDensity p N h b c A B (TernaryThetaCosetTranslation.translate τ) =
      cosetDensity p N h b (Coset.act p N h (ModularGroup.T) c) A B τ := by
  cases c with
  | dil => exact cosetDensity_translate_dil hA hB τ
  | shift β => exact cosetDensity_translate_shift hA hB β τ
  | twist k => exact cosetDensity_translate_twist hA hB k τ

section SPairing

open TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates TernaryThetaAffineSourceSpace TernaryThetaRectangularVectorIsometry
  TernaryThetaRectangularVectorPhase TernaryThetaRectangularVectorCharacters FullThetaPrimeResidue FullThetaPrimeScalar

/-- Finite Fourier pairing under a permutation intertwining the phase matrix. -/
lemma S_pairing_perm (π π' : Equiv.Perm (Residues (width N) (period N)))
    (hπ : ∀ r u, sPhase (width N) (period N) (π r) (π' u) = sPhase (width N) (period N) r u)
    (U V : Residues (width N) (period N) → ℂ) :
    ∑ r, S N U (π r) * star (S N V r) =
      (2 * (width N : ℂ) ^ 2 * (period N : ℂ) ^ 2) * ∑ u, U (π' u) * star (V u) := by
  have e1 : ∀ r, S N U (π r) = transform (width N) (period N) (fun u => U (π' u)) r := by
    intro r
    show ∑ s, sPhase (width N) (period N) (π r) s * U s = ∑ u, sPhase (width N) (period N) r u * U (π' u)
    rw [← Equiv.sum_comp π' (fun s => sPhase (width N) (period N) (π r) s * U s)]
    simp only [hπ]
  simp only [e1]
  exact transform_hermitian (width N) (period N) _ _

lemma perm_dil_apply (r : Residues (width N) (period N)) :
    Coset.perm p N h .dil r =
      (((ZMod.unitOfCoprime p (good_first p N h))⁻¹ : (ZMod (2 * (width N) ^ 2))ˣ) * r.1,
        ((ZMod.unitOfCoprime p (good_second p N h))⁻¹ : (ZMod (period N))ˣ) *
          (((ZMod.unitOfCoprime p (good_second p N h))⁻¹ : (ZMod (period N))ˣ) * r.2.1),
        ((ZMod.unitOfCoprime p (good_second p N h))⁻¹ : (ZMod (period N))ˣ) *
          ((ZMod.unitOfCoprime p (good_second p N h) : (ZMod (period N))ˣ) * r.2.2)) := rfl

lemma perm_shift_zero_apply (r : Residues (width N) (period N)) :
    Coset.perm p N h (.shift 0) r =
      ((ZMod.unitOfCoprime p (good_first p N h) : (ZMod (2 * (width N) ^ 2))ˣ) * r.1,
        (ZMod.unitOfCoprime p (good_second p N h) : (ZMod (period N))ˣ) *
          (((ZMod.unitOfCoprime p (good_second p N h))⁻¹ : (ZMod (period N))ˣ) * r.2.1),
        (ZMod.unitOfCoprime p (good_second p N h) : (ZMod (period N))ˣ) *
          ((ZMod.unitOfCoprime p (good_second p N h) : (ZMod (period N))ˣ) * r.2.2)) := rfl

lemma sPhase_dil_perm :
    ∀ r u, sPhase (width N) (period N) (Coset.perm p N h .dil r)
      (Coset.perm p N h (.shift 0) u) = sPhase (width N) (period N) r u := by
  intro r u
  rw [perm_dil_apply, perm_shift_zero_apply, sPhase_character, sPhase_character]
  have h1 := (ZMod.unitOfCoprime p (good_first p N h)).inv_mul
  have h2 := (ZMod.unitOfCoprime p (good_second p N h)).inv_mul
  have h3 := (ZMod.unitOfCoprime p (good_second p N h)).mul_inv
  simp only
  generalize ((ZMod.unitOfCoprime p (good_first p N h))⁻¹ : (ZMod (2 * (width N) ^ 2))ˣ) = a at *
  generalize ((ZMod.unitOfCoprime p (good_first p N h)) : (ZMod (2 * (width N) ^ 2))ˣ) = a' at *
  generalize ((ZMod.unitOfCoprime p (good_second p N h))⁻¹ : (ZMod (period N))ˣ) = c at *
  generalize ((ZMod.unitOfCoprime p (good_second p N h)) : (ZMod (period N))ˣ) = c' at *
  have e1 : (a : ZMod (2 * (width N) ^ 2)) * r.1 * (a' * u.1) = r.1 * u.1 := by
    linear_combination (r.1 * u.1) * h1
  have e2 : (c : ZMod (period N)) * ((c : ZMod (period N)) * r.2.1) * (c' * (c' * u.2.2)) =
      r.2.1 * u.2.2 := by
    linear_combination (r.2.1 * u.2.2 * ((c : ZMod (period N)) * c' + 1)) * h2
  have e3 : (c : ZMod (period N)) * ((c' : ZMod (period N)) * r.2.2) * (c' * ((c : ZMod (period N)) * u.2.1)) =
      r.2.2 * u.2.1 := by
    linear_combination (r.2.2 * u.2.1 * ((c : ZMod (period N)) * c' + 1)) * h2
  rw [e1, e2, e3]

lemma sPhase_shift_perm :
    ∀ r u, sPhase (width N) (period N) (Coset.perm p N h (.shift 0) r)
      (Coset.perm p N h .dil u) = sPhase (width N) (period N) r u := by
  intro r u
  rw [perm_dil_apply, perm_shift_zero_apply, sPhase_character, sPhase_character]
  have h1 := (ZMod.unitOfCoprime p (good_first p N h)).inv_mul
  have h2 := (ZMod.unitOfCoprime p (good_second p N h)).inv_mul
  simp only
  generalize ((ZMod.unitOfCoprime p (good_first p N h))⁻¹ : (ZMod (2 * (width N) ^ 2))ˣ) = a at *
  generalize ((ZMod.unitOfCoprime p (good_first p N h)) : (ZMod (2 * (width N) ^ 2))ˣ) = a' at *
  generalize ((ZMod.unitOfCoprime p (good_second p N h))⁻¹ : (ZMod (period N))ˣ) = c at *
  generalize ((ZMod.unitOfCoprime p (good_second p N h)) : (ZMod (period N))ˣ) = c' at *
  have e1 : (a' : ZMod (2 * (width N) ^ 2)) * r.1 * (a * u.1) = r.1 * u.1 := by
    linear_combination (r.1 * u.1) * h1
  have e2 : (c' : ZMod (period N)) * ((c : ZMod (period N)) * r.2.1) * (c * (c' * u.2.2)) =
      r.2.1 * u.2.2 := by
    linear_combination (r.2.1 * u.2.2 * ((c : ZMod (period N)) * c' + 1)) * h2
  have e3 : (c' : ZMod (period N)) * ((c' : ZMod (period N)) * r.2.2) * (c * ((c : ZMod (period N)) * u.2.1)) =
      r.2.2 * u.2.1 := by
    linear_combination (r.2.2 * u.2.1 * ((c : ZMod (period N)) * c' + 1)) * h2
  rw [e1, e2, e3]

end SPairing

section SFactorScale

open TernaryThetaFourierInversion TernaryThetaFourierIntegral

lemma cpow_ofReal_mul_pos (q : ℝ) (hq : 0 < q) (z : ℂ) (hz : z ≠ 0) (s : ℂ) :
    ((q : ℂ) * z) ^ s = (q : ℂ) ^ s * z ^ s := by
  have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hq' hz), Complex.cpow_def_of_ne_zero hq',
    Complex.cpow_def_of_ne_zero hz, Complex.log_ofReal_mul hq hz, add_mul, Complex.exp_add,
    Complex.ofReal_log hq.le]

lemma sqrt_cpow_aux (t : ℝ) (ht : 0 < t) (c : ℂ) (hc : c ≠ 0) :
    ((Real.pi : ℂ) / (((t ^ 2 : ℝ) : ℂ) * c)) ^ (1 / 2 : ℂ) = (t : ℂ)⁻¹ * ((Real.pi : ℂ) / c) ^ (1 / 2 : ℂ) := by
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have e : (Real.pi : ℂ) / (((t ^ 2 : ℝ) : ℂ) * c) = (((t⁻¹) ^ 2 : ℝ) : ℂ) * ((Real.pi : ℂ) / c) := by
    push_cast
    field_simp
  rw [e, cpow_ofReal_mul_pos _ (by positivity) _ (div_ne_zero hpi hc)]
  congr 1
  have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  have h0 : (0 : ℝ) ≤ (t⁻¹) ^ 2 := by positivity
  have : ((t⁻¹) ^ 2 : ℝ) ^ (1 / 2 : ℝ) = t⁻¹ := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (inv_nonneg.mpr ht.le)]
  rw [h12, ← Complex.ofReal_cpow h0, this]
  simp

/-- Scaling of the Fourier factor: `factor (t² σ) = t⁻³ factor σ`. -/
lemma factor_scale (t : ℝ) (ht : 0 < t) (σ σ' : ℍ) (h : (σ' : ℂ) = ((t ^ 2 : ℝ) : ℂ) * σ) :
    factor σ' = ((t : ℂ)⁻¹) ^ 3 * factor σ := by
  have hre : σ'.re = t ^ 2 * σ.re := by
    have := congrArg Complex.re h
    rwa [Complex.re_ofReal_mul] at this
  have him : σ'.im = t ^ 2 * σ.im := by
    have := congrArg Complex.im h
    rwa [Complex.im_ofReal_mul] at this
  have hc : ∀ i, coefficient σ' i = ((t ^ 2 : ℝ) : ℂ) * coefficient σ i := by
    intro i
    fin_cases i <;> simp [coefficient, hre, him] <;> ring
  unfold factor
  simp only [Fin.prod_univ_three, hc]
  rw [sqrt_cpow_aux t ht _ (coefficient_ne_zero σ 0), sqrt_cpow_aux t ht _ (coefficient_ne_zero σ 1),
    sqrt_cpow_aux t ht _ (coefficient_ne_zero σ 2)]
  ring

lemma sqrt_sq_mul (t x : ℝ) (ht : 0 < t) : Real.sqrt (t ^ 2 * x) = t * Real.sqrt x := by
  rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]

lemma rpow_three_halves_sq_mul (t x : ℝ) (ht : 0 < t) (hx : 0 ≤ x) :
    (t ^ 2 * x) ^ (3 / 2 : ℝ) = t ^ 3 * x ^ (3 / 2 : ℝ) := by
  rw [Real.mul_rpow (sq_nonneg t) hx]
  congr 1
  rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le, ← Real.rpow_natCast t 3]
  norm_num

/-- Scaling of the `S`-multiplier: if `τ' = τ / t²` then `sFactor τ' = t^{∓1} sFactor τ`
(even: `t⁻¹`, odd: `t`). -/
lemma sFactor_scale (b : Bool) (t : ℝ) (ht : 0 < t) (τ τ' : ℍ) (h : (τ' : ℂ) = (τ : ℂ) / ((t ^ 2 : ℝ) : ℂ)) :
    sFactor N b τ' = (if b then (t : ℂ) else (t : ℂ)⁻¹) * sFactor N b τ := by
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have ht2 : ((t ^ 2 : ℝ) : ℂ) ≠ 0 := by push_cast; exact pow_ne_zero 2 ht'
  have hσ : ((inverted τ' : ℍ) : ℂ) = ((t ^ 2 : ℝ) : ℂ) * (inverted τ : ℂ) := by
    rw [inverted_coe, inverted_coe, h]
    push_cast
    have : (τ : ℂ) ≠ 0 := τ.ne_zero
    field_simp
  have hτ : τ'.im = τ.im / t ^ 2 := by
    have := congrArg Complex.im h
    rw [Complex.div_ofReal_im] at this
    exact this
  have hσim : (inverted τ').im = t ^ 2 * (inverted τ).im := by
    have := congrArg Complex.im hσ
    rwa [Complex.im_ofReal_mul] at this
  have hfac := factor_scale t ht _ _ hσ
  have hy := τ.im_pos
  have hy' := (inverted τ).im_pos
  have hconj : star ((inverted τ' : ℍ) : ℂ) = ((t ^ 2 : ℝ) : ℂ) * star (inverted τ : ℂ) := by
    rw [hσ, star_mul']
    simp
  cases b
  · simp only [sFactor, TernaryThetaRectangularEvenPoisson.normalizedSFactor, hfac, hσim, hτ,
      Bool.false_eq_true, if_false]
    rw [sqrt_sq_mul t _ ht]
    have hs : Real.sqrt τ.im ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    have : Real.sqrt (τ.im / t ^ 2) = Real.sqrt τ.im / t := by
      rw [Real.sqrt_div hy.le, Real.sqrt_sq ht.le]
    rw [this]
    push_cast
    field_simp
  · simp only [sFactor, TernaryThetaRectangularVectorPoisson.normalizedSFactor, hfac, hσim, hτ, hconj, if_true]
    rw [rpow_three_halves_sq_mul t _ ht hy'.le, Real.div_rpow hy.le (sq_nonneg t)]
    have : ((t ^ 2) ^ (3 / 2 : ℝ)) = t ^ 3 := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le, ← Real.rpow_natCast t 3]
      norm_num
    rw [this]
    have hp : (0 : ℝ) < τ.im ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hy _
    have hp' : (0 : ℝ) < (inverted τ).im ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hy' _
    have hs : star (inverted τ : ℂ) ≠ 0 := by
      simpa using (inverted τ).ne_zero
    push_cast
    have : ((τ.im ^ (3 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    field_simp

end SFactorScale

section SCosets

open TernaryThetaFourierInversion TernaryThetaAffineCoordinates

lemma point_dil_inverted (τ : ℍ) :
    Coset.point p N (.dil : Coset p) (inverted τ) = inverted (Coset.point p N (.shift 0 : Coset p) τ) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : (τ : ℂ) ≠ 0 := τ.ne_zero
  ext
  show ((AffinePrimeKernelReindex.up p (inverted τ) : ℍ) : ℂ) =
    ((inverted (Coset.point p N (.shift 0 : Coset p) τ) : ℍ) : ℂ)
  rw [coe_up, inverted_coe, inverted_coe, coe_point_shift_zero]
  field_simp

lemma point_shift_zero_inverted (τ : ℍ) :
    Coset.point p N (.shift 0 : Coset p) (inverted τ) = inverted (Coset.point p N (.dil : Coset p) τ) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : (τ : ℂ) ≠ 0 := τ.ne_zero
  ext
  show ((Coset.point p N (.shift 0 : Coset p) (inverted τ) : ℍ) : ℂ) =
    ((inverted (AffinePrimeKernelReindex.up p τ) : ℍ) : ℂ)
  rw [coe_point_shift_zero, inverted_coe, inverted_coe, coe_up]
  field_simp

lemma act_S_dil : Coset.act p N h ModularGroup.S (.dil : Coset p) = .shift 0 := by
  obtain ⟨g', hg'⟩ := Coset.act_spec p N h ModularGroup.S (.dil : Coset p)
  refine coset_eq_of_point p N h _ _ (g'⁻¹ * ModularGroup.S) fun τ => ?_
  have h1 := hg' τ
  rw [← inverted_eq_S, point_dil_inverted, inverted_eq_S] at h1
  rw [mul_smul, h1, inv_smul_smul]

lemma act_S_shift_zero : Coset.act p N h ModularGroup.S (.shift 0 : Coset p) = .dil := by
  obtain ⟨g', hg'⟩ := Coset.act_spec p N h ModularGroup.S (.shift 0 : Coset p)
  refine coset_eq_of_point p N h _ _ (g'⁻¹ * ModularGroup.S) fun τ => ?_
  have h1 := hg' τ
  rw [← inverted_eq_S, point_shift_zero_inverted, inverted_eq_S] at h1
  rw [mul_smul, h1, inv_smul_smul]

lemma weight_inverted_mul_complex (b : Bool) (τ : ℍ) :
    (weight b (inverted τ) : ℂ) * (sFactor N b τ * star (sFactor N b τ)) *
      (2 * (width N : ℂ) ^ 2 * (period N : ℂ) ^ 2) = (weight b τ : ℂ) := by
  have hk := weight_inverted_mul N b τ
  have hn := TernaryThetaAffineSourceUnitary.normalizer_sq N
  have hm : sFactor N b τ * star (sFactor N b τ) = ((‖sFactor N b τ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : (weight b (inverted τ) : ℂ) * ((‖sFactor N b τ‖ ^ 2 : ℝ) : ℂ) *
      ((TernaryThetaAffineSourceUnitary.normalizer N ^ 2 : ℝ) : ℂ) = (weight b τ : ℂ) := by
    exact_mod_cast hk
  rw [hn] at h2
  rw [hm]
  push_cast at h2 ⊢
  exact h2

lemma scalar_dil (b : Bool) (τ τ' : ℍ) (hτ' : (τ' : ℂ) = (τ : ℂ) / ((p : ℂ) ^ 2)) :
    (weight b (inverted τ) : ℂ) * (Coset.coeff p b .dil *
      (sFactor N b τ' * star (sFactor N b τ)) * (2 * (width N : ℂ) ^ 2 * (period N : ℂ) ^ 2)) =
      (weight b τ : ℂ) * Coset.coeff p b (.shift 0) := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hs : (Real.sqrt p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  have hsc := sFactor_scale (N := N) b (p : ℝ) hp τ τ' (by rw [hτ']; push_cast; rfl)
  have hk := weight_inverted_mul_complex (N := N) b τ
  rw [hsc]
  cases b
  · simp only [Coset.coeff, Bool.false_eq_true, if_false]
    linear_combination ((Real.sqrt p : ℂ)⁻¹ * (p : ℂ)⁻¹) * hk
  · simp only [Coset.coeff, if_true]
    have hpp : (p : ℂ) * (p : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hp'
    linear_combination ((Real.sqrt p : ℂ)⁻¹ * (p : ℂ)⁻¹ * p) * hk +
      ((Real.sqrt p : ℂ)⁻¹ * (weight true τ : ℂ)) * hpp

lemma scalar_shift (b : Bool) (τ σ : ℍ) (hτ : (τ : ℂ) = (σ : ℂ) / ((p : ℂ) ^ 2)) :
    (weight b (inverted τ) : ℂ) * (Coset.coeff p b (.shift 0) *
      (sFactor N b σ * star (sFactor N b τ)) * (2 * (width N : ℂ) ^ 2 * (period N : ℂ) ^ 2)) =
      (weight b τ : ℂ) * Coset.coeff p b .dil := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hsc := sFactor_scale (N := N) b (p : ℝ) hp σ τ (by rw [hτ]; push_cast; rfl)
  have hk := weight_inverted_mul_complex (N := N) b τ
  cases b
  · have hX : sFactor N false σ = (p : ℂ) * sFactor N false τ := by
      rw [hsc]; simp only [Bool.false_eq_true, if_false, Complex.ofReal_natCast]; field_simp
    rw [hX]
    simp only [Coset.coeff, Bool.false_eq_true, if_false]
    have hpp : (p : ℂ)⁻¹ * (p : ℂ) = 1 := inv_mul_cancel₀ hp'
    linear_combination ((Real.sqrt p : ℂ)⁻¹) * hk +
      ((Real.sqrt p : ℂ)⁻¹ * ((weight false (inverted τ) : ℂ) * (sFactor N false τ * star (sFactor N false τ)) *
        (2 * (width N : ℂ) ^ 2 * (period N : ℂ) ^ 2))) * hpp
  · have hX : sFactor N true σ = (p : ℂ)⁻¹ * sFactor N true τ := by
      rw [hsc]; simp only [if_true, Complex.ofReal_natCast]; field_simp
    rw [hX]
    simp only [Coset.coeff, if_true]
    linear_combination ((Real.sqrt p : ℂ)⁻¹ * (p : ℂ)⁻¹) * hk

end SCosets

open TernaryThetaFourierInversion TernaryThetaAffineCoordinates TernaryThetaAffineSourceSpace in
/-- **(W, `S`, dil)** `p²·(-1/τ) = -1/(τ/p²)`, so `act S dil = shift 0`; the residue-level step is the Fourier
identity `Σ_r (S U)_{π r} conj (S V)_r ∝ Σ_s U_{π' s} conj V_s` on `fixed N` (`π = σ⁻¹δ`, `π' = σδ`). -/
theorem cosetDensity_inverted_dil {b : Bool} {A B : VecFun N} (hA : IsWeil N b A) (hB : IsWeil N b B)
    (τ : ℍ) :
    cosetDensity p N h b .dil A B (TernaryThetaFourierInversion.inverted τ) =
      cosetDensity p N h b (Coset.act p N h (ModularGroup.S) .dil) A B τ := by
  rw [act_S_dil (h := h)]
  have hpc : (Coset.point p N (.shift 0 : Coset p) τ : ℂ) = (τ : ℂ) / (p : ℂ) ^ 2 :=
    coe_point_shift_zero (p := p) (N := N) τ
  set τ' := Coset.point p N (.shift 0 : Coset p) τ with hτ'
  have hA' := hA.inverted τ'
  have hB' := hB.inverted τ
  have hsc := scalar_dil (N := N) (p := p) b τ τ' hpc
  unfold cosetDensity
  rw [point_dil_inverted]
  have hsum : ∑ r, Coset.coeff p b .dil * A (Coset.perm p N h .dil r) (inverted τ') * star (B r (inverted τ)) =
      Coset.coeff p b .dil * (sFactor N b τ' * star (sFactor N b τ)) *
        ((2 * (width N : ℂ) ^ 2 * (period N : ℂ) ^ 2) *
          ∑ u, A (Coset.perm p N h (.shift 0) u) τ' * star (B u τ)) := by
    have key : ∑ r, S N (fun s => A s τ') (Coset.perm p N h .dil r) * star (S N (fun s => B s τ) r) =
        (2 * (width N : ℂ) ^ 2 * (period N : ℂ) ^ 2) *
          ∑ u, A (Coset.perm p N h (.shift 0) u) τ' * star (B u τ) :=
      S_pairing_perm (Coset.permEquiv p N h .dil) (Coset.permEquiv p N h (.shift 0))
        (sPhase_dil_perm (h := h)) (fun s => A s τ') (fun s => B s τ)
    rw [← key, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [hA', hB', star_mul']
    ring
  have hsum2 : ∑ r, Coset.coeff p b (.shift 0) * A (Coset.perm p N h (.shift 0) r) τ' * star (B r τ) =
      Coset.coeff p b (.shift 0) * ∑ u, A (Coset.perm p N h (.shift 0) u) τ' * star (B u τ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  rw [hsum, hsum2]
  linear_combination (∑ u, A (Coset.perm p N h (.shift 0) u) τ' * star (B u τ)) * hsc

open TernaryThetaFourierInversion TernaryThetaAffineCoordinates TernaryThetaAffineSourceSpace in
/-- **(W, `S`, shift 0)** `act S (shift 0) = dil` (`-1/(p²τ) = S(up τ)`). -/
theorem cosetDensity_inverted_shift_zero {b : Bool} {A B : VecFun N} (hA : IsWeil N b A)
    (hB : IsWeil N b B) (τ : ℍ) :
    cosetDensity p N h b (.shift 0) A B (TernaryThetaFourierInversion.inverted τ) =
      cosetDensity p N h b (Coset.act p N h (ModularGroup.S) (.shift 0)) A B τ := by
  rw [act_S_shift_zero (h := h)]
  have hpc : (τ : ℂ) = ((AffinePrimeKernelReindex.up p τ : ℍ) : ℂ) / (p : ℂ) ^ 2 := by
    have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    rw [coe_up]; field_simp
  set σ := AffinePrimeKernelReindex.up p τ with hσ
  have hA' := hA.inverted σ
  have hB' := hB.inverted τ
  have hsc := scalar_shift (N := N) (p := p) b τ σ hpc
  unfold cosetDensity
  rw [point_shift_zero_inverted]
  have hup : Coset.point p N (.dil : Coset p) τ = σ := rfl
  rw [hup]
  have hsum : ∑ r, Coset.coeff p b (.shift 0) * A (Coset.perm p N h (.shift 0) r) (inverted σ) *
        star (B r (inverted τ)) =
      Coset.coeff p b (.shift 0) * (sFactor N b σ * star (sFactor N b τ)) *
        ((2 * (width N : ℂ) ^ 2 * (period N : ℂ) ^ 2) *
          ∑ u, A (Coset.perm p N h .dil u) σ * star (B u τ)) := by
    have key : ∑ r, S N (fun s => A s σ) (Coset.perm p N h (.shift 0) r) * star (S N (fun s => B s τ) r) =
        (2 * (width N : ℂ) ^ 2 * (period N : ℂ) ^ 2) *
          ∑ u, A (Coset.perm p N h .dil u) σ * star (B u τ) :=
      S_pairing_perm (Coset.permEquiv p N h (.shift 0)) (Coset.permEquiv p N h .dil)
        (sPhase_shift_perm (h := h)) (fun s => A s σ) (fun s => B s τ)
    rw [← key, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [hA', hB', star_mul']
    ring
  have hsum2 : ∑ r, Coset.coeff p b .dil * A (Coset.perm p N h .dil r) σ * star (B r τ) =
      Coset.coeff p b .dil * ∑ u, A (Coset.perm p N h .dil u) σ * star (B u τ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  rw [hsum, hsum2]
  linear_combination (∑ u, A (Coset.perm p N h .dil u) σ * star (B u τ)) * hsc

/-- **(W, `S`, remaining cosets)** `shift β` (`β ≠ 0`) and `twist k` (`k ≠ 0`): `M_c S = g' M_{c'}` with
`g' ∈ SL₂(ℤ)` non-elementary (`shift β ↦ shift β'` for `β` a unit, `shift (p β₁) ↦ twist`, `twist k ↦ shift`);
needs the Weil law for `g'` (words in `S, T`) and the quadratic Gauss-sum phase. -/
theorem cosetDensity_inverted_other {b : Bool} {A B : VecFun N} (hA : IsWeil N b A)
    (hB : IsWeil N b B) (c : Coset p) (hc1 : c ≠ .dil) (hc2 : c ≠ .shift 0) (hc3 : c ≠ .twist 0)
    (τ : ℍ) :
    cosetDensity p N h b c A B (TernaryThetaFourierInversion.inverted τ) =
      cosetDensity p N h b (Coset.act p N h (ModularGroup.S) c) A B τ :=
  Weil.coset_S_law p h hA hB c hc1 hc2 hc3 τ

/-- **(W, generator `S`)** `Φ_c(-1/τ) = Φ_{c·S}(τ)` for Weil `A, B` of parity `b`. -/
theorem cosetDensity_inverted {b : Bool} {A B : VecFun N} (hA : IsWeil N b A) (hB : IsWeil N b B)
    (c : Coset p) (τ : ℍ) :
    cosetDensity p N h b c A B (TernaryThetaFourierInversion.inverted τ) =
      cosetDensity p N h b (Coset.act p N h (ModularGroup.S) c) A B τ := by
  by_cases h1 : c = .dil
  · subst h1; exact cosetDensity_inverted_dil hA hB τ
  by_cases h2 : c = .shift 0
  · subst h2; exact cosetDensity_inverted_shift_zero hA hB τ
  by_cases h3 : c = .twist 0
  · subst h3
    rw [Coset.act_twist_zero]
    simp [cosetDensity, Coset.coeff, twistWeight]
  exact cosetDensity_inverted_other hA hB c h1 h2 h3 τ

/-- **(W)** `Φ_c(γτ) = Φ_{c·γ}(τ)` for all `γ ∈ SL₂(ℤ)` (generation of `SL₂(ℤ)` by `S, T`
(`SpecialLinearGroup.SL2Z_generators`) from the two generator laws and the action laws `Coset.act_mul`;
the inverse generators follow from `act_mul`). -/
theorem cosetDensity_smul {b : Bool} {A B : VecFun N} (hA : IsWeil N b A) (hB : IsWeil N b B)
    (γ : SL(2, ℤ)) (c : Coset p) (τ : ℍ) :
    cosetDensity p N h b c A B (γ • τ) = cosetDensity p N h b (Coset.act p N h γ c) A B τ := by
  have hT : ∀ τ : ℍ, ModularGroup.T • τ = TernaryThetaCosetTranslation.translate τ := by
    intro τ
    ext
    rw [UpperHalfPlane.modular_T_smul]
    simp [TernaryThetaCosetTranslation.translate, add_comm]
  have hS : ∀ τ : ℍ, ModularGroup.S • τ = TernaryThetaFourierInversion.inverted τ := fun τ =>
    (TernaryThetaFourierInversion.inverted_eq_S τ).symm
  have hγ : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    simp [SpecialLinearGroup.SL2Z_generators]
  induction hγ using Subgroup.closure_induction generalizing c τ with
  | mem x hx =>
    rcases hx with rfl | rfl
    · rw [hS]; exact cosetDensity_inverted hA hB c τ
    · rw [hT]; exact cosetDensity_translate hA hB c τ
  | one => simp [Coset.act_one]
  | mul x y _ _ hx hy =>
    rw [mul_smul, hx, hy, Coset.act_mul]
  | inv x _ hx =>
    have := hx (Coset.act p N h x⁻¹ c) (x⁻¹ • τ)
    rw [smul_inv_smul] at this
    have h2 : Coset.act p N h x (Coset.act p N h x⁻¹ c) = c := by
      rw [← Coset.act_mul, inv_mul_cancel, Coset.act_one]
    rw [h2] at this
    exact this.symm

theorem cosetDensityStar_smul {b : Bool} {A B : VecFun N} (hA : IsWeil N b A) (hB : IsWeil N b B)
    (γ : SL(2, ℤ)) (c : Coset p) (τ : ℍ) :
    cosetDensityStar p N h b c A B (γ • τ) = cosetDensityStar p N h b (Coset.act p N h γ c) A B τ := by
  rw [cosetDensityStar_eq_star, cosetDensityStar_eq_star, cosetDensity_smul hB hA]

/-- The scalar coset has coefficient `0` (`χ(0) = 0`), so its densities vanish. -/
theorem cosetDensity_twist_zero (b : Bool) (A B : VecFun N) (τ : ℍ) :
    cosetDensity p N h b (.twist 0) A B τ = 0 := by
  simp [cosetDensity, Coset.coeff, twistWeight]

theorem cosetDensityStar_twist_zero (b : Bool) (A B : VecFun N) (τ : ℍ) :
    cosetDensityStar p N h b (.twist 0) A B τ = 0 := by
  simp [cosetDensityStar, Coset.coeff, twistWeight]

open CongruenceSubgroup TernaryThetaAffineSourceDual TernaryThetaAffineSourceAction
  TernaryThetaAffineSourceLattice TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates
  TernaryThetaRectangularCosetArithmetic in
/-- A `Γ₀(N)` element acting on residues by `(a, b, c) ↦ (a, q² b, p² c)` where `p q ≡ 1`
(a lift of `diag(q, p)` modulo `16N²`). -/
lemma exists_gamma0_act_diag (hp : p.Coprime (2 * N)) (q : ZMod (period N))
    (hq : (p : ZMod (period N)) * q = 1) :
    ∃ g : Gamma0 N, ∀ r : Residues (width N) (period N),
      act g r = (r.1, q ^ 2 * r.2.1, (p : ZMod (period N)) ^ 2 * r.2.2) := by
  have h2 : p.Coprime 2 := hp.coprime_dvd_right (dvd_mul_right 2 N)
  have hN : p.Coprime N := hp.coprime_dvd_right (dvd_mul_left N 2)
  have hK : p.Coprime ((2 ^ 4 * N ^ 2) ^ 3) := ((h2.pow_right 4).mul_right (hN.pow_right 2)).pow_right 3
  obtain ⟨q', s, hqs⟩ := Nat.isCoprime_iff_coprime.mpr hK
  set M : ℤ := 16 * (N : ℤ) ^ 2 with hMdef
  have hM3 : (((2 ^ 4 * N ^ 2) ^ 3 : ℕ) : ℤ) = M ^ 3 := by rw [hMdef]; push_cast; ring
  rw [hM3] at hqs
  have hqp : q' * p = 1 - s * M ^ 3 := by linear_combination hqs
  have hdet : (!![q', M; -s * M ^ 2, (p : ℤ)] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
    rw [Matrix.det_fin_two_of]; linear_combination hqs
  let g0 : SL(2, ℤ) := ⟨!![q', M; -s * M ^ 2, (p : ℤ)], hdet⟩
  have hmem : g0 ∈ Gamma0 N := by
    rw [Gamma0_mem]
    show ((-s * M ^ 2 : ℤ) : ZMod N) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨-s * 256 * N ^ 3, by rw [hMdef]; ring⟩
  refine ⟨⟨g0, hmem⟩, ?_⟩
  have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hL : lower (⟨g0, hmem⟩ : Gamma0 N) = -256 * s * N ^ 3 := by
    refine mul_left_cancel₀ hN0 ?_
    rw [lower_mul]
    show -s * M ^ 2 = _
    rw [hMdef]; ring
  have hqq : (q' : ZMod (period N)) = q := by
    have : ((q' * p : ℤ) : ZMod (period N)) = 1 := by
      rw [hqp, Int.cast_sub, Int.cast_one, Int.cast_mul, Int.cast_pow]
      have : (M : ZMod (period N)) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact ⟨4 * N, by simp only [period]; rw [hMdef]; push_cast; ring⟩
      simp [this]
    push_cast at this
    linear_combination (-(q' : ZMod (period N))) * hq + q * this
  intro r
  show residue (width N) (period N) (action ⟨g0, hmem⟩ (representative (width N) (period N) r)) = _
  set v := representative (width N) (period N) r with hv
  have hr : residue (width N) (period N) v = r := residue_representative _ _ r
  have e1 : ((v 0 : ℤ) : ZMod (2 * width N ^ 2)) = r.1 := by rw [← hr]; rfl
  have e2 : ((v 1 : ℤ) : ZMod (period N)) = r.2.1 := by rw [← hr]; rfl
  have e3 : ((v 2 : ℤ) : ZMod (period N)) = r.2.2 := by rw [← hr]; rfl
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show (((action ⟨g0, hmem⟩ v) 0 : ℤ) : ZMod (2 * width N ^ 2)) = r.1
    rw [← e1, ZMod.intCast_eq_intCast_iff_dvd_sub]
    have hX : (action ⟨g0, hmem⟩ v) 0 - v 0 = M * (-2 * s * M ^ 2 * v 0 + 2 * N * p * v 2 + 2 * q' * s * M * v 1) := by
      simp [action, g0]
      linear_combination (v 0) * hqp
    rw [dvd_sub_comm, hX]
    exact Dvd.dvd.mul_right ⟨2, by simp only [width, hMdef]; push_cast; ring⟩ _
  · show (((action ⟨g0, hmem⟩ v) 1 : ℤ) : ZMod (period N)) = q ^ 2 * r.2.1
    rw [← e2, ← hqq, show (q' : ZMod (period N)) ^ 2 * ((v 1 : ℤ) : ZMod (period N)) =
      ((q' ^ 2 * v 1 : ℤ) : ZMod (period N)) by push_cast; ring, ZMod.intCast_eq_intCast_iff_dvd_sub]
    have hX : q' ^ 2 * v 1 - (action ⟨g0, hmem⟩ v) 1 = M * (q' * v 0 + N * M * v 2) := by
      simp [action, g0]
      ring
    rw [hX]
    exact Dvd.dvd.mul_right (show ((period N : ℕ) : ℤ) ∣ M from ⟨4 * N, by rw [hMdef, show period N = 4 * N from rfl]; push_cast; ring⟩) _
  · show (((action ⟨g0, hmem⟩ v) 2 : ℤ) : ZMod (period N)) = (p : ZMod (period N)) ^ 2 * r.2.2
    rw [← e3, show (p : ZMod (period N)) ^ 2 * ((v 2 : ℤ) : ZMod (period N)) =
      ((p ^ 2 * v 2 : ℤ) : ZMod (period N)) by push_cast; ring, ZMod.intCast_eq_intCast_iff_dvd_sub]
    have hX : (p : ℤ) ^ 2 * v 2 - (action ⟨g0, hmem⟩ v) 2 =
        (-256 * s * N ^ 3) * (-(p : ℤ) * v 0 + N * (-256 * s * N ^ 3) * v 1) := by
      simp [action, g0]
      simp [g0] at hL
      rw [hL]
      ring
    rw [hX]
    exact Dvd.dvd.mul_right (show ((period N : ℕ) : ℤ) ∣ -256 * s * N ^ 3 from ⟨-64 * s * N ^ 2, by rw [show period N = 4 * N from rfl]; push_cast; ring⟩) _

open TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates in
/-- Vectors in `fixed N` are invariant under `π_{shift} ∘ π_{dil} = (a, p⁻²b, p²c)`. -/
lemma perm_shift_perm_dil_fixed {U : Residues (width N) (period N) → ℂ}
    (hU : U ∈ TernaryThetaAffineSourceSpace.fixed N) (r : Residues (width N) (period N)) :
    U (Coset.perm p N h (.shift 0 : Coset p) (Coset.perm p N h .dil r)) = U r := by
  obtain ⟨g, hg⟩ := exists_gamma0_act_diag (p := p) (N := N) h
    ((FullThetaPrimeScalar.good_second p N h |> ZMod.unitOfCoprime p)⁻¹ : (ZMod (period N))ˣ)
    (unit_mul_inv (p := p) _)
  rw [← (TernaryThetaAffineSourceSpace.mem_fixed N U).mp hU g r, hg]
  congr 1
  rcases r with ⟨a, b, c⟩
  simp [Coset.perm, Coset.permEquiv, FullThetaPrimeResidue.delta, FullThetaPrimeScalar.scalar,
    FullThetaPrimeScalar.unitMul]
  have h1 := unit_mul_inv (p := p) (FullThetaPrimeScalar.good_first p N h)
  have h2 := unit_mul_inv (p := p) (FullThetaPrimeScalar.good_second p N h)
  refine ⟨?_, ?_, ?_⟩
  · linear_combination a * h1
  · linear_combination (↑(ZMod.unitOfCoprime p (FullThetaPrimeScalar.good_second p N h))⁻¹ : ZMod (period N)) ^ 2 * b * h2
  · linear_combination (p : ZMod (period N)) ^ 2 * c * h2

/-- **(W2) The adjugate identity (the only place the double coset `Γ adj(M) Γ = Γ M Γ` and the
residue permutations enter).**  `adj(dil) = p² · M_{shift 0}`: `Φ_dil(τ) = Ψ_{shift 0}(p²τ)` for Weil `A, B`.
Weight factors: even `w(τ) p^{-1/2} = w(p²τ) · conj(p^{-1/2} p^{-1})`, i.e. `√y p^{-1/2} = p√y · p^{-3/2}`; odd
`y^{-1/2} p^{-3/2} = (p y)^{-1/2}… = p^{-1} y^{-1/2} p^{-1/2}`.  Residue side: summing over `r ↦ s = π_dil r`
needs `π_dil⁻¹ = π_{shift 0}` **on `fixed N`-vectors** (as literal permutations `π_dil⁻¹ = (pa, p²b, c)` and
`π_{shift 0} = (pa, b, p²c)` differ by the `b ↔ c` swap, so this uses the `fixed N` membership / the
Weil `S`-law (Fourier duality swaps the `b` and `c` pairing slots); the prover must check this and, if it fails
as literal pointwise statement, replace it by the `S`-conjugated version `Φ_dil(τ) = Ψ_{dil·S…}`). -/
theorem cosetDensity_dil_eq_star_shift_zero {b : Bool} {A B : VecFun N} (hA : IsWeil N b A) (hB : IsWeil N b B)
    (τ : ℍ) :
    cosetDensity p N h b .dil A B τ =
      cosetDensityStar p N h b (.shift 0) A B (AffinePrimeKernelReindex.up p τ) := by
  have hp2 : (p : ℝ) ≠ 0 := (AffinePrimeKernelReindex.positive p).ne'
  have hpt : Coset.point p N (.shift 0 : Coset p) (AffinePrimeKernelReindex.up p τ) = τ := by
    apply UpperHalfPlane.ext
    show ((FullThetaPrimeFilter.target N (p ^ 2) 0 (AffinePrimeKernelReindex.up p τ) : ℍ) : ℂ) = τ
    rw [FullThetaPrimeFilter.target_coe]
    have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp2
    simp [AffinePrimeKernelReindex.up, ThetaPrimeRealScaling.point]
    field_simp
  have hperm : ∀ r, B (Coset.perm p N h (.shift 0 : Coset p) (Coset.perm p N h .dil r)) τ = B r τ :=
    fun r => perm_shift_perm_dil_fixed (hB.fixed τ) r
  have hw : (weight b (AffinePrimeKernelReindex.up p τ) : ℂ) * star (Coset.coeff p b (.shift 0 : Coset p)) =
      (weight b τ : ℂ) * Coset.coeff p b .dil := by
    have him : (AffinePrimeKernelReindex.up p τ).im = (p : ℝ) ^ 2 * τ.im := by
      simp [AffinePrimeKernelReindex.up, ThetaPrimeRealScaling.point_im]
    have hsq : Real.sqrt (AffinePrimeKernelReindex.up p τ).im = p * Real.sqrt τ.im := by
      rw [him, Real.sqrt_mul (by positivity), Real.sqrt_sq (AffinePrimeKernelReindex.positive p).le]
    have hy : 0 < Real.sqrt τ.im := Real.sqrt_pos.mpr τ.im_pos
    have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr (AffinePrimeKernelReindex.positive p)
    have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp2
    have hyC : (Real.sqrt τ.im : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    have hspC : (Real.sqrt p : ℂ) ≠ 0 := by exact_mod_cast hsp.ne'
    cases b <;> simp [weight, Coset.coeff, hsq] <;> field_simp
  unfold cosetDensity cosetDensityStar
  rw [hpt]
  have key := (Equiv.sum_comp (Coset.permEquiv p N h (.dil : Coset p))
    (fun s => A s (AffinePrimeKernelReindex.up p τ) *
      star (Coset.coeff p b (.shift 0 : Coset p) * B (Coset.perm p N h (.shift 0 : Coset p) s) τ))).symm
  rw [key]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hp' : B (Coset.perm p N h (.shift 0 : Coset p) (Coset.permEquiv p N h (.dil : Coset p) r)) τ = B r τ :=
    hperm r
  have hq : Coset.perm p N h (.dil : Coset p) r = Coset.permEquiv p N h (.dil : Coset p) r := rfl
  have hd : Coset.point p N (.dil : Coset p) τ = AffinePrimeKernelReindex.up p τ := rfl
  rw [hp', star_mul', hd]
  change _ = _ * (A (Coset.perm p N h .dil r) _ * _)
  linear_combination (-(A (Coset.perm p N h .dil r) (AffinePrimeKernelReindex.up p τ) * star (B r τ))) * hw

end DirichletWeylBound.POS.Equiv
