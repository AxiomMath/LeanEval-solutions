module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.Skeleton

set_option maxSynthPendingDepth 3

/-!
# Weil D2, modulus half: `coset_phase_norm`

The modulus of both sides of `coset_phase`.  The proof only uses

* `weight_inverted_mul` (`weight(Sτ)·|s(τ)|²·n² = weight τ`), telescoped along the word
(`wordJ_norm_sq`):
  `|J_w(σ)|²·(n²)^{#S}·weight(g_w σ) = weight σ`;
* the scaling `Im (M_c τ) = A_c · Im τ` of the cosets (`A_dil = p²`, `A_shift = p⁻²`, `A_twist = 1`)
and
  `|coeff_c|² = p⁻² · wfac(A_c)` for `c ≠ twist 0` (Gauss sum modulus `|G_p|² = p`);
* `|lam|² = (n²)^{#S+1}` (`exists_lam_norm`, a sorried leaf, see its docstring).
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Equiv
open UpperHalfPlane RapidPeterssonPairing
open scoped MatrixGroups
open TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates TernaryThetaAffineSourceSpace
  TernaryThetaRectangularVectorPhase

namespace Weil

variable {N : ℕ} [NeZero N]

lemma weight_pos (b : Bool) (τ : ℍ) : 0 < weight b τ := by
  have := Real.sqrt_pos.mpr τ.im_pos
  unfold weight; split_ifs <;> positivity

/-- The factor by which `weight b` changes when the imaginary part is multiplied by `a`. -/
def wfac (b : Bool) (a : ℝ) : ℝ := if b then (Real.sqrt a)⁻¹ else Real.sqrt a

lemma wfac_pos (b : Bool) {a : ℝ} (ha : 0 < a) : 0 < wfac b a := by
  have := Real.sqrt_pos.mpr ha
  unfold wfac; split_ifs <;> positivity

lemma weight_of_im (b : Bool) (τ τ' : ℍ) (a : ℝ) (ha : 0 < a) (h : τ'.im = a * τ.im) :
    weight b τ' = wfac b a * weight b τ := by
  unfold weight wfac
  rw [h, Real.sqrt_mul ha.le]
  split_ifs <;> simp [mul_comm]

lemma weight_T (b : Bool) (τ : ℍ) : weight b (ModularGroup.T • τ) = weight b τ := by
  have := T_zpow_smul_eq 1 τ
  rw [zpow_one] at this
  rw [this]; simp [weight]

lemma weight_Tinv (b : Bool) (τ : ℍ) : weight b (ModularGroup.T⁻¹ • τ) = weight b τ := by
  have := T_zpow_smul_eq (-1) τ
  rw [zpow_neg_one] at this
  rw [this]; simp [weight]

/-- Telescoping of the modulus of the automorphy factor along a word. -/
lemma wordJ_norm_sq (b : Bool) (w : List Letter) (σ : ℍ) :
    ‖wordJ N b w σ‖ ^ 2 * ((TernaryThetaAffineSourceUnitary.normalizer N) ^ 2) ^ (w.count Letter.sL)
        *
      weight b (wordMat w • σ) = weight b σ := by
  induction w with
  | nil => simp [wordJ, wordMat]
  | cons l w ih =>
    set τ' := wordMat w • σ with hτ'
    have hm : wordMat (l :: w) • σ = l.mat • τ' := by simp [wordMat, mul_smul, τ']
    cases l with
    | sL =>
      have hJ : wordJ N b (Letter.sL :: w) σ = sFactor N b τ' * wordJ N b w σ := rfl
      have h1 := weight_inverted_mul N b τ'
      rw [TernaryThetaFourierInversion.inverted_eq_S] at h1
      rw [hm, hJ, List.count_cons_self]
      change ‖sFactor N b τ' * wordJ N b w σ‖ ^ 2 * _ * weight b (ModularGroup.S • τ') = _
      rw [norm_mul]
      linear_combination
        (‖wordJ N b w σ‖ ^ 2 * ((TernaryThetaAffineSourceUnitary.normalizer N) ^ 2) ^ (w.count
            Letter.sL)) * h1 + ih
    | tL =>
      have hJ : wordJ N b (Letter.tL :: w) σ = wordJ N b w σ := by
        change (1 : ℂ) * _ = _; rw [one_mul]
      rw [hm, hJ]
      have := weight_T b τ'
      have hc : (Letter.tL :: w).count Letter.sL = w.count Letter.sL := by simp
      rw [hc]
      change _ * weight b (ModularGroup.T • τ') = _
      rw [this]; exact ih
    | tiL =>
      have hJ : wordJ N b (Letter.tiL :: w) σ = wordJ N b w σ := by
        change (1 : ℂ) * _ = _; rw [one_mul]
      rw [hm, hJ]
      have := weight_Tinv b τ'
      have hc : (Letter.tiL :: w).count Letter.sL = w.count Letter.sL := by simp
      rw [hc]
      change _ * weight b (ModularGroup.T⁻¹ • τ') = _
      rw [this]; exact ih

section Cosets

variable (p : ℕ) [Fact p.Prime] (h : p.Coprime (2 * N))

/-- The factor by which `M_c` multiplies imaginary parts. -/
def cosetScale : Coset p → ℝ
  | .dil => (p : ℝ) ^ 2
  | .shift _ => ((p : ℝ) ^ 2)⁻¹
  | .twist _ => 1

lemma cosetScale_pos (c : Coset p) : 0 < cosetScale p c := by
  have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  cases c <;> simp [cosetScale] <;> positivity

lemma point_im (c : Coset p) (τ : ℍ) : (Coset.point p N c τ).im = cosetScale p c * τ.im := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  cases c with
  | dil =>
    have h2 := congrArg Complex.im (coe_up p τ)
    have h3 : ((p : ℂ) ^ 2 * (τ : ℂ)).im = (p : ℝ) ^ 2 * τ.im := by
      have : ((p : ℂ) ^ 2) = (((p : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.im_ofReal_mul]; rfl
    simp only [Coset.point, cosetScale]
    exact h2.trans h3
  | shift b =>
    have h2 := FullThetaPrimeFilter.target_coe (N := N) (p ^ 2) b τ
    have h3 : ((τ : ℂ) + (b.val : ℂ) * (4 * (N : ℂ)) ^ 2) =
        (τ : ℂ) + ((((b.val : ℝ) * (4 * N) ^ 2 : ℝ)) : ℂ) := by push_cast; ring
    simp only [Coset.point, cosetScale]
    have h4 := congrArg Complex.im h2
    rw [h3, Complex.div_natCast_im] at h4
    have h5 : ((τ : ℂ) + ((((b.val : ℝ) * (4 * N) ^ 2 : ℝ)) : ℂ)).im = τ.im := by
      rw [Complex.add_im, Complex.ofReal_im, add_zero]; rfl
    rw [h5] at h4
    change (FullThetaPrimeFilter.target N (p ^ 2) b τ : ℂ).im = _
    rw [h4]; push_cast; ring
  | twist k => simp [Coset.point, cosetScale]

omit [NeZero N] in
lemma gaussP_norm_sq (hp2 : p ≠ 2) : ‖gaussP p‖ ^ 2 = p := by
  have hp : p.Prime := Fact.out
  have hne : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  set χ : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) with hχ
  have hχa : ∀ a, χ a = ((quadraticChar (ZMod p) a : ℤ) : ℂ) := fun a => rfl
  have hχ1 : χ ≠ 1 := by
    intro h
    obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hne
    have := congrArg (fun f : MulChar (ZMod p) ℂ => f a) h
    simp only [hχa, ha, MulChar.one_apply a.isUnit] at this
    norm_num at this
  have hχq : χ.IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp _
  have hψ := ZMod.isPrimitive_stdAddChar p
  have key := gaussSum_sq hχ1 hχq hψ
  have hG : gaussP p = gaussSum χ ZMod.stdAddChar := rfl
  have hm1 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hn1 : ‖χ (-1)‖ = 1 := by
    rcases quadraticChar_dichotomy hm1 with h | h <;> simp [hχa, h]
  rw [← norm_pow, hG, key, norm_mul, hn1, one_mul]
  simp [ZMod.card]

omit [NeZero N] in
lemma coeff_norm_sq (hp2 : p ≠ 2) (b : Bool) (c : Coset p) (hc : c ≠ .twist 0) :
    ‖Coset.coeff p b c‖ ^ 2 = ((p : ℝ) ^ 2)⁻¹ * wfac b (cosetScale p c) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp.le
  have hs0 : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have hn : ‖((Real.sqrt p : ℝ) : ℂ)⁻¹‖ = (Real.sqrt p)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
  cases c with
  | dil =>
    have hq : Real.sqrt ((p : ℝ) ^ 2) = p := Real.sqrt_sq hp.le
    cases b <;> simp [Coset.coeff, wfac, cosetScale, hn, hq, mul_pow, inv_pow, hs] <;>
      field_simp
  | shift b' =>
    have hq : Real.sqrt (((p : ℝ) ^ 2)⁻¹) = (p : ℝ)⁻¹ := by
      rw [Real.sqrt_inv, Real.sqrt_sq hp.le]
    cases b <;> simp [Coset.coeff, wfac, cosetScale, hn, hq, mul_pow, inv_pow, hs] <;>
      field_simp
  | twist k =>
    have hk : k ≠ 0 := fun hk => hc (by rw [hk])
    have h1 : ‖((quadraticChar (ZMod p) k : ℤ) : ℂ)‖ = 1 := by
      rcases quadraticChar_dichotomy hk with h | h <;> simp [h]
    have hG := gaussP_norm_sq p hp2
    have hG0 : 0 < ‖gaussP p‖ := by
      rcases (norm_nonneg (gaussP p)).lt_or_eq with h | h
      · exact h
      · rw [← h] at hG; nlinarith
    simp only [Coset.coeff, twistWeight, cosetScale, wfac, norm_mul, mul_pow, norm_inv, inv_pow, h1,
        hn]
    simp [hs, hG, Real.sqrt_one]
    field_simp

include h in
lemma ne_twist_zero_of_act (c c' : Coset p) (hc3 : c ≠ .twist 0)
    (g' : SL(2, ℤ))
    (hg' : ∀ τ : ℍ, Coset.point p N c (ModularGroup.S • τ) = g' • Coset.point p N c' τ) :
    c' ≠ .twist 0 := by
  intro e
  apply hc3
  have h0 : ∀ τ, Coset.point p N (.twist 0 : Coset p) τ = τ := by
    intro τ; ext; simp [Coset.point, shiftBy, twistShift]
  refine coset_eq_of_point p N h c (.twist 0) (g' * ModularGroup.S⁻¹) fun τ => ?_
  have := hg' (ModularGroup.S⁻¹ • τ)
  rw [e, h0] at this
  rw [h0, mul_smul, ← this, ← mul_smul, mul_inv_cancel, one_smul]

/-! ### Norms along words and Gauss kernels -/

section Norms

omit [NeZero N] in
lemma normSq_smul' {R : Type*} [Fintype R] (c : ℂ) (V : R → ℂ) :
    TernaryThetaAffineSourceUnitary.normSq (c • V) = ‖c‖ ^ 2 *
        TernaryThetaAffineSourceUnitary.normSq V := by
  unfold TernaryThetaAffineSourceUnitary.normSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [mul_pow]

lemma normSq_S (U : Residues (width N) (period N) → ℂ) :
    TernaryThetaAffineSourceUnitary.normSq (S N U) =
      (TernaryThetaAffineSourceUnitary.normalizer N) ^ 2 * TernaryThetaAffineSourceUnitary.normSq U
          := by
  have h := TernaryThetaAffineSourceUnitary.unitaryS_normSq N U
  have e : TernaryThetaAffineSourceUnitary.unitaryS N U =
      (TernaryThetaAffineSourceUnitary.normalizer N : ℂ)⁻¹ • S N U :=
    rfl
  rw [e, normSq_smul'] at h
  have hn := (TernaryThetaAffineSourceUnitary.normalizer_pos N)
  have h2 : ‖(TernaryThetaAffineSourceUnitary.normalizer N : ℂ)⁻¹‖ ^ 2 =
      ((TernaryThetaAffineSourceUnitary.normalizer N) ^ 2)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn, inv_pow]
  rw [h2] at h
  have : (TernaryThetaAffineSourceUnitary.normalizer N) ^ 2 ≠ 0 := by positivity
  field_simp at h
  linarith

lemma norm_tph (r : Residues (width N) (period N)) : ‖tph N r‖ = 1 := by
  simp [tph, TernaryThetaRectangularVectorTranslation.tPhase, TernaryThetaCosetTranslation.e,
      Complex.norm_exp]

lemma normSq_Tinv (U : Residues (width N) (period N) → ℂ) :
    TernaryThetaAffineSourceUnitary.normSq (Tinv N U) = TernaryThetaAffineSourceUnitary.normSq U
        := by
  unfold TernaryThetaAffineSourceUnitary.normSq
  refine Finset.sum_congr rfl fun r _ => ?_
  change ‖(tph N r)⁻¹ * U r‖ ^ 2 = _
  rw [norm_mul, norm_inv, norm_tph, inv_one, one_mul]

/-- `ρ(w)` multiplies the squared norm by `(n²)^{#S(w)}`. -/
lemma wordRho_normSq (w : List Letter) (U : Residues (width N) (period N) → ℂ) :
    TernaryThetaAffineSourceUnitary.normSq (wordRho N w U) =
      ((TernaryThetaAffineSourceUnitary.normalizer N) ^ 2) ^ (w.count Letter.sL) *
        TernaryThetaAffineSourceUnitary.normSq U := by
  induction w with
  | nil => simp [wordRho]
  | cons l w ih =>
    have e : wordRho N (l :: w) U = l.rho N (wordRho N w U) := rfl
    rw [e]
    cases l with
    | sL =>
      change TernaryThetaAffineSourceUnitary.normSq (S N _) = _
      rw [normSq_S, ih, List.count_cons_self, pow_succ]; ring
    | tL =>
      change TernaryThetaAffineSourceUnitary.normSq (T N _) = _
      rw [TernaryThetaAffineSourceUnitary.T_normSq, ih]; simp
    | tiL =>
      change TernaryThetaAffineSourceUnitary.normSq (Tinv N _) = _
      rw [normSq_Tinv, ih]; simp

lemma wq_s_zsmul (x y : Residues (width N) (period N)) (m : ℤ) :
    (wq N).s x (m • y) = (wq N).s x y ^ m := by
  induction m using Int.induction_on with
  | zero => simp [(wq N).s_zero_right]
  | succ i ih =>
    rw [add_zsmul, one_zsmul, (wq N).s_add_right, ih, zpow_add_one₀ ((wq N).s_ne x y)]
  | pred i ih =>
    have e : (-(i : ℤ) - 1) • y = (-(i : ℤ)) • y + (-1 : ℤ) • y := by rw [← add_zsmul]; ring_nf
    rw [e, (wq N).s_add_right, ih, neg_one_zsmul, (wq N).s_neg_right,
        zpow_sub_one₀ ((wq N).s_ne x y)]

lemma norm_gauss_s (r s : Residues (width N) (period N)) : ‖sPhase (width N) (period N) r s‖ = 1 :=
  TernaryThetaRectangularVectorPhase.norm_sPhase _ _ r s

/-- Parseval for the Gauss kernel: `K = D_a ∘ S^{(m)} ∘ D_d` has `‖K U‖² = n² ‖U‖²` when `m` is
invertible. -/
lemma gauss_normSq (a d m m' : ℤ) (hmm : (kernelLevel N : ℤ) ∣ m * m' - 1)
    (U : Residues (width N) (period N) → ℂ) :
    TernaryThetaAffineSourceUnitary.normSq (fun r => ∑ s, gaussKernel a d m r s * U s) =
      (TernaryThetaAffineSourceUnitary.normalizer N) ^ 2 * TernaryThetaAffineSourceUnitary.normSq U
          := by
  have hs : ∀ s : Residues (width N) (period N), (m * m') • s = s := by
    intro s
    obtain ⟨k, hk⟩ := hmm
    have : m * m' = (kernelLevel N : ℤ) * k + 1 := by linarith
    rw [this, add_zsmul, one_zsmul, mul_smul, natCast_zsmul]
    have := (wq N).L_smul (k • s)
    simp only [wq, Heis.quadData] at this
    rw [this, zero_add]
  let e : Residues (width N) (period N) ≃ Residues (width N) (period N) :=
    { toFun := fun s => m • s
      invFun := fun s => m' • s
      left_inv := fun s => by
        simp only; rw [← mul_smul]; exact (congrArg (· • s) (mul_comm m' m)).trans (hs s)
      right_inv := fun s => by simp only; rw [← mul_smul]; exact hs s }
  set V : Residues (width N) (period N) → ℂ := fun s => tph N s ^ (d * m) * U s with hV
  set W : Residues (width N) (period N) → ℂ := fun s => V (m' • s) with hW
  have hVn : TernaryThetaAffineSourceUnitary.normSq V = TernaryThetaAffineSourceUnitary.normSq U
      := by
    unfold TernaryThetaAffineSourceUnitary.normSq
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [hV, norm_zpow, norm_tph]
  have hWn : TernaryThetaAffineSourceUnitary.normSq W = TernaryThetaAffineSourceUnitary.normSq V
      := by
    unfold TernaryThetaAffineSourceUnitary.normSq
    exact Equiv.sum_comp e.symm (fun s => ‖V s‖ ^ 2)
  have key : ∀ r, ∑ s, gaussKernel a d m r s * U s = tph N r ^ (a * m) * S N W r := by
    intro r
    have h1 : ∀ s, gaussKernel a d m r s * U s = tph N r ^ (a * m) *
        (sPhase (width N) (period N) r (m • s) * V s) := by
      intro s
      have : sPhase (width N) (period N) r (m • s) = sPhase (width N) (period N) r s ^ m :=
          wq_s_zsmul r s m
      rw [this]
      simp only [gaussKernel, hV, tph]
      ring
    simp_rw [h1]
    rw [← Finset.mul_sum]
    congr 1
    change _ = ∑ s, sPhase (width N) (period N) r s * W s
    refine Eq.trans ?_ (Equiv.sum_comp e (fun s => sPhase (width N) (period N) r s * W s))
    refine Finset.sum_congr rfl fun s _ => ?_
    have h3 : m' • m • s = s := by
      rw [← mul_smul]; exact (congrArg (· • s) (mul_comm m' m)).trans (hs s)
    simp only [e, Equiv.coe_fn_mk, hW, h3]
  have : (fun r => ∑ s, gaussKernel a d m r s * U s) = fun r => tph N r ^ (a * m) * S N W r :=
      funext key
  rw [this]
  calc TernaryThetaAffineSourceUnitary.normSq (fun r => tph N r ^ (a * m) * S N W r)
      = TernaryThetaAffineSourceUnitary.normSq (S N W) := by
        unfold TernaryThetaAffineSourceUnitary.normSq
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [norm_mul, norm_zpow, norm_tph, one_zpow, one_mul]
    _ = _ := by rw [normSq_S, hWn, hVn]

omit [NeZero N] in
lemma exists_cInv_of_coprime [NeZero N] (z : ℤ) (hz : z.natAbs.Coprime (2 * N)) :
    ∃ k : ℤ, (kernelLevel N : ℤ) ∣ z * k - 1 := by
  have h2 : z.natAbs.Coprime 2 := hz.coprime_dvd_right (dvd_mul_right 2 N)
  have hN : z.natAbs.Coprime N := hz.coprime_dvd_right (dvd_mul_left N 2)
  have h4 : z.natAbs.Coprime (4 * N) := by
    have : 4 * N = 2 * (2 * N) := by ring
    rw [this]; exact Nat.Coprime.mul_right h2 hz
  have hc : z.natAbs.Coprime (kernelLevel N) := Nat.Coprime.mul_right h2 (h4.pow_right 2)
  have : IsCoprime z (kernelLevel N : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]
    simpa using hc
  obtain ⟨u, v, huv⟩ := this
  exact ⟨u, -v, by linarith⟩

/-- Modulus of the constant `κ` on a nonzero vector of the parity-`ε` fixed space. -/
lemma kapEps_norm_sq (w : List Letter) (hc : ((wordMat w) 1 0).natAbs.Coprime (2 * N)) (ε : ℂ)
    (hε : ε = 1 ∨ ε = -1) (U : Residues (width N) (period N) → ℂ) (hU : U ∈ fixed N)
    (hUp : HasParity ε U) (hU0 : U ≠ 0) :
    ‖kapEps N w ε‖ ^ 2 * (TernaryThetaAffineSourceUnitary.normalizer N) ^ 2 =
      ((TernaryThetaAffineSourceUnitary.normalizer N) ^ 2) ^ (w.count Letter.sL) := by
  obtain ⟨cInv, hcInv⟩ := exists_cInv_of_coprime _ hc
  obtain ⟨-, hker⟩ := wordRho_kernel w hc cInv hcInv ε hε
  have e : wordRho N w U = (kapEps N w ε) • fun r => ∑ s, gaussKernel (wordMat w 0 0) (wordMat w 1
      1) cInv r s * U s :=
    funext fun r => hker U hU hUp r
  have h1 := wordRho_normSq (N := N) w U
  rw [e, normSq_smul', gauss_normSq _ _ cInv ((wordMat w) 1 0) (by rwa [mul_comm])] at h1
  have hpos : 0 < TernaryThetaAffineSourceUnitary.normSq U := by
    rcases (Finset.sum_nonneg (fun r _ => sq_nonneg ‖U r‖) : 0 ≤
        TernaryThetaAffineSourceUnitary.normSq U).lt_or_eq with h | h
    · exact h
    · exact absurd ((TernaryThetaAffineSourceUnitary.normSq_eq_zero U).1 h.symm) hU0
  have h3 : (‖kapEps N w ε‖ ^ 2 * (TernaryThetaAffineSourceUnitary.normalizer N) ^ 2 -
      ((TernaryThetaAffineSourceUnitary.normalizer N) ^ 2) ^ (w.count Letter.sL)) *
      TernaryThetaAffineSourceUnitary.normSq U = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h | h
  · linarith
  · exact absurd h hpos.ne'

end Norms

lemma perm_zero_of_coset (c : Coset p) : Coset.perm p N h c 0 = 0 := by
  cases c <;>
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
  simp [Coset.perm, Coset.permEquiv, FullThetaPrimeResidue.delta, FullThetaPrimeScalar.scalar,
    FullThetaPrimeScalar.unitMul]

lemma single_zero_mem_fixed : (Pi.single 0 1 : Residues (width N) (period N) → ℂ) ∈ fixed N := by
  rw [mem_fixed]
  intro g r
  have h0 : TernaryThetaAffineSourceAction.act g (0 : Residues (width N) (period N)) = 0 := by
    have := TernaryThetaAffineSourceAction.act_residue g 0
    have ha : TernaryThetaAffineSourceDual.action g 0 = 0 := by
      funext i; fin_cases i <;> simp [TernaryThetaAffineSourceDual.action]
    simpa [ha] using this
  by_cases hr : r = 0
  · subst hr; rw [h0]
  · have : TernaryThetaAffineSourceAction.act g r ≠ 0 := by
      intro h'
      apply hr
      exact (TernaryThetaAffineSourceAction.perm g).injective (h'.trans h0.symm)
    simp [hr, this]

section OddFixed

open TernaryThetaAffineSourceAction TernaryThetaAffineSourceDual TernaryThetaAffineIndex

lemma act_neg (g : CongruenceSubgroup.Gamma0 N) (r : Residues (width N) (period N)) :
    act g (-r) = -act g r := by
  obtain ⟨v, rfl⟩ : ∃ v, residue (width N) (period N) v = r := ⟨_,
      TernaryThetaRectangularCosetArithmetic.residue_representative _ _ r⟩
  rw [← map_neg, act_residue, act_residue, ← map_neg]
  congr 1
  funext i; fin_cases i <;> simp [action] <;> ring

lemma act_nsmul (g : CongruenceSubgroup.Gamma0 N) (k : ℕ) (r : Residues (width N) (period N)) :
    act g (k • r) = k • act g r := by
  obtain ⟨v, rfl⟩ : ∃ v, residue (width N) (period N) v = r := ⟨_,
      TernaryThetaRectangularCosetArithmetic.residue_representative _ _ r⟩
  rw [← map_nsmul, act_residue, act_residue, ← map_nsmul]
  congr 1
  funext i; fin_cases i <;> simp [action] <;> ring

/-- The odd vector `δ_y - δ_{-y}`. -/
def oddDelta (y : Residues (width N) (period N)) : Residues (width N) (period N) → ℂ :=
  Pi.single y 1 - Pi.single (-y) 1

lemma oddDelta_parity (y : Residues (width N) (period N)) : HasParity (-1 : ℂ) (oddDelta y) := by
  intro r
  simp only [oddDelta, Pi.sub_apply, Pi.single_apply]
  have h1 : (-r = y) ↔ (r = -y) := neg_eq_iff_eq_neg
  have h2 : (-r = -y) ↔ (r = y) := neg_inj
  simp only [h1, h2]; ring

lemma single_act (y : Residues (width N) (period N)) (hy : ∀ g : CongruenceSubgroup.Gamma0 N,
    act g y = y)
    (g : CongruenceSubgroup.Gamma0 N) (r : Residues (width N) (period N)) :
    (Pi.single y (1 : ℂ) : Residues (width N) (period N) → ℂ) (act g r) =
      (Pi.single y (1 : ℂ) : Residues (width N) (period N) → ℂ) r := by
  by_cases hr : r = y
  · subst hr; rw [hy]
  · have : act g r ≠ y := fun he => hr (by
      have := congrArg (act g⁻¹) he
      rwa [← act_mul, inv_mul_cancel, act_one, hy] at this)
    simp [hr, this]

lemma oddDelta_mem_fixed (y : Residues (width N) (period N)) (hy : ∀ g : CongruenceSubgroup.Gamma0
    N, act g y = y) :
    oddDelta y ∈ fixed N := by
  rw [mem_fixed]; intro g r
  have hy' : ∀ g : CongruenceSubgroup.Gamma0 N, act g (-y) = -y := fun g => by rw [act_neg, hy]
  simp only [oddDelta, Pi.sub_apply, single_act y hy, single_act (-y) hy']

lemma index_ne_neg (hN : 1 < N) : residueIndex N ≠ -residueIndex N := by
  intro h
  have h1 := congrArg Prod.fst h
  rw [affine_index_residue] at h1
  simp only [residue, Fin.isValue, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.cons_val_zero,
      Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Matrix.cons_val_one, Int.cast_zero,
      Matrix.cons_val, Prod.neg_mk, neg_zero] at h1
  have h2 : (((8 * N : ℕ) : ZMod (2 * (width N) ^ 2))) = 0 := by
    push_cast at h1 ⊢
    linear_combination h1
  rw [ZMod.natCast_eq_zero_iff] at h2
  have h3 := Nat.le_of_dvd (by have := NeZero.pos N; omega) h2
  simp only [width] at h3
  nlinarith

/-- Odd nondegeneracy for `N > 1`: pairing `δ_{πx} - δ_{-πx}` with `δ_x - δ_{-x}`, `x =
residueIndex`. -/
lemma pairing_odd_gt (hN : 1 < N) (π : Residues (width N) (period N) →
    Residues (width N) (period N))
    (a0 : ZMod (2 * (width N) ^ 2)) (a1 a2 : ZMod (period N))
    (hπ : ∀ r, π r = (a0 * r.1, a1 * r.2.1, a2 * r.2.2)) (hinj : Function.Injective π) :
    ∃ U ∈ fixed N, HasParity (-1 : ℂ) U ∧ ∃ V ∈ fixed N, HasParity (-1 : ℂ) V ∧
      ∑ u, U (π u) * star (V u) ≠ 0 := by
  have hneg : ∀ r, π (-r) = -π r := fun r => by
    rw [hπ, hπ]; ext <;> simp
  have hx0 : (residueIndex N).2.1 = 0 ∧ (residueIndex N).2.2 = 0 := by
    rw [affine_index_residue]; simp [residue]
  have hy : π (residueIndex N) = a0.val • residueIndex N := by
    rw [hπ, hx0.1, hx0.2]
    ext <;> simp [hx0.1, hx0.2]
  have hyfix : ∀ g : CongruenceSubgroup.Gamma0 N, act g (π (residueIndex N)) = π (residueIndex N) :=
      fun g => by
    rw [hy, act_nsmul, affine_index_fixed]
  have hyne : π (residueIndex N) ≠ -π (residueIndex N) := by
    intro he
    rw [← hneg] at he
    exact index_ne_neg hN (hinj he)
  refine ⟨oddDelta (π (residueIndex N)), oddDelta_mem_fixed _ hyfix, oddDelta_parity _,
    oddDelta (residueIndex N), oddDelta_mem_fixed _ affine_index_fixed, oddDelta_parity _, ?_⟩
  have key : ∑ u, oddDelta (π (residueIndex N)) (π u) * star (oddDelta (residueIndex N) u) =
      oddDelta (π (residueIndex N)) (π (residueIndex N)) -
        oddDelta (π (residueIndex N)) (π (-residueIndex N)) := by
    have hs : ∀ u, star (oddDelta (residueIndex N) u) = oddDelta (residueIndex N) u := by
      intro u; simp only [oddDelta, Pi.sub_apply, Pi.single_apply]; split_ifs <;> simp
    simp only [hs]
    simp only [oddDelta, Pi.sub_apply, Pi.single_apply, mul_sub, mul_ite, mul_one, mul_zero,
      Finset.sum_sub_distrib]
    simp
  rw [key, hneg]
  have hp := oddDelta_parity (π (residueIndex N)) (π (residueIndex N))
  rw [hp]
  simp only [oddDelta, Pi.sub_apply, Pi.single_apply]
  simp [hyne]

end OddFixed

section N1

open TernaryThetaAffineSourceAction TernaryThetaAffineSourceDual

/-- `Residues (width 1) (period 1)`. -/
abbrev M8 := ZMod (2 * (width 1) ^ 2)

/-- `ZMod (period 1)`. -/
abbrev M4 := ZMod (period 1)

abbrev R1 := Residues (width 1) (period 1)

/-- Integer representatives of the `Γ₀(1) = SL₂(ℤ)`-orbit of `(0,0,1)` (6 elements, `N = 1`). -/
def W1 : List (ℤ × ℤ × ℤ) := [(0,0,1),(0,3,0),(2,3,1),(4,0,1),(4,3,0),(6,3,1)]

def res1 (w : ℤ × ℤ × ℤ) : R1 := ((w.1 : M8), (w.2.1 : M4), (w.2.2 : M4))

def O1 : Finset R1 := (W1.map res1).toFinset

def U1 (r : R1) : ℤ := (if r ∈ O1 then 1 else 0) - (if -r ∈ O1 then 1 else 0)

def c84 : M8 →+* M4 := ZMod.castHom (by simp [width, period]) (ZMod (period 1))

/-- The action of `[[a,b],[c,d]] ∈ SL₂` on the residue of `w` (`N = 1`), computed mod `8`. -/
def E1 (a b c d : M8) (w : ℤ × ℤ × ℤ) : R1 :=
  ((a*d+b*c)*(w.1 : M8) + 2*b*d*(w.2.2 : M8) - 2*a*c*(w.2.1 : M8),
   c84 (a^2*(w.2.1 : M8) - a*b*(w.1 : M8) - b^2*(w.2.2 : M8)),
   c84 (d^2*(w.2.2 : M8) + c*d*(w.1 : M8) - c^2*(w.2.1 : M8)))

lemma closure1 : ∀ a b c d : M8, a*d - b*c = 1 → ∀ w ∈ W1, E1 a b c d w ∈ O1 := by
  decide +kernel

lemma pair1 : ∀ a0 : M8, (∃ b, a0*b=1) → ∀ a1 a2 : M4, a1*a2=1 →
    ∑ u : R1, U1 (a0*u.1, a1*u.2.1, a2*u.2.2) * U1 u ≠ 0 := by
  decide +kernel

lemma act_E1 (g : CongruenceSubgroup.Gamma0 1) (w : ℤ × ℤ × ℤ) :
    act g (res1 w) =
      E1 (g.val 0 0) (g.val 0 1) (g.val 1 0) (g.val 1 1) w := by
  have hl : TernaryThetaAffineSourceLattice.lower g = g.val 1 0 := by
    have := TernaryThetaAffineSourceLattice.lower_mul g
    simpa using this
  have : (res1 w) =
      residue (width 1) (period 1) ![w.1, w.2.1, w.2.2] := by
    simp [res1, residue]
  rw [this, act_residue]
  have hr : ∀ v : Fin 3 → ℤ, residue (width 1) (period 1) v = ((v 0 : M8), (v 1 : M4),
      (v 2 : M4)) :=
    fun v => rfl
  rw [hr]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [action, E1, hl]
  · simp [action, E1, hl]
  · simp [action, E1, hl]

lemma act_mem_O1 (g : CongruenceSubgroup.Gamma0 1) (r : R1) (hr : r ∈ O1) :
    (act g r) ∈ O1 := by
  simp only [O1, List.mem_toFinset, List.mem_map] at hr
  obtain ⟨w, hw, rfl⟩ := hr
  rw [act_E1]
  refine closure1 _ _ _ _ ?_ w hw
  have hd : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using g.val.property
  have := congrArg (Int.cast : ℤ → M8) hd
  push_cast at this
  exact this

lemma act_mem_O1_iff (g : CongruenceSubgroup.Gamma0 1) (r : R1) :
    (act g r) ∈ O1 ↔ r ∈ O1 := by
  refine ⟨fun h => ?_, act_mem_O1 g r⟩
  have := act_mem_O1 g⁻¹ _ h
  rwa [← act_mul, inv_mul_cancel, act_one] at this

lemma U1_act (g : CongruenceSubgroup.Gamma0 1) (r : R1) :
    U1 (act g r) = U1 r := by
  have h2 : (-(act g r)) = act g (-r) := (act_neg g r).symm
  unfold U1
  rw [h2]
  simp only [act_mem_O1_iff]

lemma U1_neg (r : R1) : U1 (-r) = - U1 r := by
  unfold U1; rw [neg_neg]; ring

/-- Odd nondegeneracy for `N = 1`: the odd fixed vector `1_O - 1_{-O}` of the orbit `O ∋ (0,0,1)`.
-/
lemma pairing_odd_one (π : R1 → R1)
    (a0 : M8) (a1 a2 : M4) (hπ : ∀ r, π r = (a0 * r.1, a1 * r.2.1, a2 * r.2.2))
    (hu : ∃ b, a0 * b = 1) (h12 : a1 * a2 = 1) :
    ∃ U ∈ fixed 1, HasParity (-1 : ℂ) U ∧ ∃ V ∈ fixed 1, HasParity (-1 : ℂ) V ∧
      ∑ u, U (π u) * star (V u) ≠ 0 := by
  have hF : (fun r : R1 => ((U1 r : ℤ) : ℂ)) ∈ fixed 1 :=
    (mem_fixed 1 _).2 fun g r => by simp only [U1_act]
  have hP : HasParity (-1 : ℂ) (fun r : R1 => ((U1 r : ℤ) : ℂ)) := by
    intro r; simp [U1_neg]
  refine ⟨_, hF, hP, _, hF, hP, ?_⟩
  have h := pair1 a0 hu a1 a2 h12
  have e : ∑ u : R1, ((U1 (π u) : ℤ) : ℂ) * star ((U1 u : ℤ) : ℂ) =
      ((∑ u : R1, U1 (a0*u.1, a1*u.2.1, a2*u.2.2) * U1 u : ℤ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hπ]; simp
  rw [e]
  exact_mod_cast h

end N1

omit [NeZero N] in
lemma unit_sq_one (hN : N = 1) (u b : ZMod (period N)) (hub : u * b = 1) : u * u = 1 := by
  subst hN
  have : ∀ u b : ZMod (period 1), u * b = 1 → u * u = 1 := by decide
  exact this u b hub

/-- Every coset permutation `π_c` is a diagonal multiplication; for `N = 1` the last two factors are
inverse. -/
lemma perm_diag (c : Coset p) : ∃ (a0 : ZMod (2 * (width N) ^ 2)) (a1 a2 : ZMod (period N)),
    (∀ r, Coset.perm p N h c r = (a0 * r.1, a1 * r.2.1, a2 * r.2.2)) ∧ (N = 1 → a1 * a2 = 1) := by
  have hu := ZMod.coe_mul_inv_eq_one p (FullThetaPrimeScalar.good_second p N h)
  cases c with
  | dil =>
    set u := ZMod.unitOfCoprime p (FullThetaPrimeScalar.good_second p N h) with hu'
    refine ⟨((ZMod.unitOfCoprime p (FullThetaPrimeScalar.good_first p N h))⁻¹ : (ZMod (2 *
        (width N) ^ 2))ˣ),
      ((u⁻¹ : (ZMod (period N))ˣ) : ZMod (period N)) * ((u⁻¹ : (ZMod (period N))ˣ) : ZMod (period
          N)),
      ((u⁻¹ : (ZMod (period N))ˣ) : ZMod (period N)) * (u : ZMod (period N)), fun r => ?_,
          fun hN => ?_⟩
    · have e : Coset.perm p N h .dil r =
          (((ZMod.unitOfCoprime p (FullThetaPrimeScalar.good_first p N h))⁻¹ : (ZMod (2 *
              (width N) ^ 2))ˣ) * r.1,
            ((u⁻¹ : (ZMod (period N))ˣ) : ZMod (period N)) * (((u⁻¹ : (ZMod (period N))ˣ) : ZMod
                (period N)) * r.2.1),
            ((u⁻¹ : (ZMod (period N))ˣ) : ZMod (period N)) * ((u : ZMod (period N)) * r.2.2)) := rfl
      rw [e]; simp only [mul_assoc]
    · rw [mul_mul_mul_comm]
      rw [Units.inv_mul, mul_one]
      exact unit_sq_one hN _ (u : ZMod (period N)) (Units.inv_mul u)
  | shift b =>
    refine ⟨p, 1, (p : ZMod (period N)) ^ 2, fun r => ?_, fun hN => ?_⟩
    · rw [perm_shift]; simp
    · rw [one_mul, sq]; exact unit_sq_one hN _ _ hu
  | twist k =>
    obtain ⟨v, hv, hf⟩ := perm_twist p h k
    exact ⟨1, v, p, fun r => by rw [hf]; simp, fun _ => hv⟩

/-- **Odd nondegeneracy.**  The compressed pairing of `π_{c'}` on the *odd* part of `fixed N`
is not identically zero.  For `N > 1` use `δ_{πx} - δ_{-πx}` and `δ_x - δ_{-x}` for the
`Γ₀(N)`-fixed point
`x = residueIndex N` (`x ≠ -x`); for `N = 1` (`x = -x`) use the odd vector `1_O - 1_{-O}` of the
explicit
`SL₂(ℤ)`-orbit `O ∋ (0,0,1)` (checked mod `8` by `decide`). -/
theorem pairing_ne_zero_odd (c' : Coset p) (_hc'3 : c' ≠ .twist 0) :
    ∃ U ∈ fixed N, HasParity (-1 : ℂ) U ∧ ∃ V ∈ fixed N, HasParity (-1 : ℂ) V ∧
      ∑ u, U (Coset.perm p N h c' u) * star (V u) ≠ 0 := by
  obtain ⟨a0, a1, a2, hπ, h12⟩ := perm_diag p h c'
  by_cases hN : N = 1
  · subst hN
    obtain ⟨r, hr⟩ := (Coset.permEquiv p 1 h c').surjective ((1 : ZMod (2 * (width 1) ^ 2)), 0, 0)
    have h1 : a0 * r.1 = 1 := by
      have := congrArg Prod.fst ((hπ r).symm.trans hr)
      simpa using this
    exact pairing_odd_one (Coset.perm p 1 h c') a0 a1 a2 hπ ⟨r.1, h1⟩ (h12 rfl)
  · have : 1 < N := by have := NeZero.pos N; omega
    exact pairing_odd_gt this _ a0 a1 a2 hπ (Coset.permEquiv p N h c').injective

/-- Nondegeneracy of the compressed pairing on the parity-`ε_b` part of `fixed N`. -/
theorem pairing_ne_zero (b : Bool) (c' : Coset p) (hc'3 : c' ≠ .twist 0) :
    ∃ U ∈ fixed N, HasParity (epsOf b) U ∧ ∃ V ∈ fixed N, HasParity (epsOf b) V ∧
      ∑ u, U (Coset.perm p N h c' u) * star (V u) ≠ 0 := by
  cases b
  · refine ⟨_, single_zero_mem_fixed, fun r => by simp [epsOf, Pi.single_apply, neg_eq_zero], _,
                                                    single_zero_mem_fixed,
      fun r => by simp [epsOf, Pi.single_apply, neg_eq_zero], ?_⟩
    rw [Finset.sum_eq_single (0 : Residues (width N) (period N))]
    · simp [perm_zero_of_coset p h c']
    · intro u _ hu; simp [Pi.single_apply, hu]
    · simp
  · simpa [epsOf] using pairing_ne_zero_odd p h c' hc'3

/-- **Leaf (modulus of `lam`, b).**  For the data of `coset_intertwine` there is a
constant `lam₀`
satisfying the intertwining identity for `ε = epsOf b`, of modulus `|lam₀|² = (n²)^{#S(w)+1}`
(`n = normalizer N`, `n² = |Residues|`), and the compressed pairing `Σ_u U(π_{c'} u)·conj(V u)` is
not identically
zero on the parity-`ε` part of `fixed N` (so `lam` is uniquely determined by the identity).
Proof idea: `lam₀ = κ·|Residues|·ε'` from `coset_intertwine`/`wordRho_kernel`; `|κ|` from the
unitarity of `ρ(w)/n^{#S}`
and of `gaussKernel` (or from the explicit `κ` of BLUEPRINT-POS-PHASE, (G2)); nonvanishing as in
`t3.py`. -/
theorem exists_lam_norm (b : Bool) (c c' : Coset p) (hc1 : c ≠ .dil) (hc2 : c ≠ .shift 0)
    (hc3 : c ≠ .twist 0) (hc' : c' = Coset.act p N h ModularGroup.S c) (g' : SL(2, ℤ))
    (hg' : ∀ τ : ℍ, Coset.point p N c (ModularGroup.S • τ) = g' • Coset.point p N c' τ)
    (w : List Letter) (hw : wordMat w = g') :
    ∃ lam₀ : ℂ, ‖lam₀‖ ^ 2 = ((TernaryThetaAffineSourceUnitary.normalizer N) ^ 2) ^ (w.count
        Letter.sL + 1) ∧
      (∀ U ∈ fixed N, HasParity (epsOf b) U → ∀ V ∈ fixed N, HasParity (epsOf b) V →
        ∑ r, wordRho N w U (Coset.perm p N h c r) * star (S N V r) =
          lam₀ * ∑ u, U (Coset.perm p N h c' u) * star (V u)) ∧
      ∃ U ∈ fixed N, HasParity (epsOf b) U ∧ ∃ V ∈ fixed N, HasParity (epsOf b) V ∧
        ∑ u, U (Coset.perm p N h c' u) * star (V u) ≠ 0 := by
  classical
  have hε : epsOf b = 1 ∨ epsOf b = -1 := by cases b <;> simp [epsOf]
  obtain ⟨lam, hlamdef, -, hlam⟩ :=
    coset_intertwine p h (epsOf b) hε c c' hc1 hc2 hc3 hc' g' hg' w hw
  have hc'3 := ne_twist_zero_of_act p h c c' hc3 g' hg'
  obtain ⟨U, hU, hUp, V, hV, hVp, hP⟩ := pairing_ne_zero p h b c' hc'3
  refine ⟨lam, ?_, hlam, U, hU, hUp, V, hV, hVp, hP⟩
  have hU0 : U ≠ 0 := by
    rintro rfl; apply hP; simp
  have hcop : ((wordMat w) 1 0).natAbs.Coprime (2 * N) := by
    have hnat := coset_lowerLeft p h c c' hc1 hc2 hc3 hc' g' hg'
    rw [hw]
    rcases hnat with h1 | h1 <;> rw [h1]
    · exact h.pow_left 2
    · exact h
  have hk := kapEps_norm_sq w hcop (epsOf b) hε U hU hUp hU0
  have hcard : (Fintype.card (Residues (width N) (period N)) : ℝ) =
      (TernaryThetaAffineSourceUnitary.normalizer N) ^ 2 := by
    rw [TernaryThetaAffineSourceUnitary.normalizer_sq]
    simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
        mul_eq_mul_left_iff, mul_eq_zero, OfNat.ofNat_ne_zero, ne_eq, not_false_eq_true,
        pow_eq_zero_iff, Nat.cast_eq_zero, false_or]
    left; ring
  have hε' : ‖(if 0 < g' 1 0 then (1 : ℂ) else epsOf b)‖ = 1 := by
    split_ifs
    · simp
    · rcases hε with h' | h' <;> rw [h'] <;> simp
  rw [hlamdef, norm_mul, norm_mul, hε', mul_one, mul_pow, Complex.norm_natCast, hcard]
  rw [pow_succ _ (w.count Letter.sL), ← hk]; ring

/-- **Weil D2, modulus half.**  Both sides of `coset_phase` have the same norm. -/
theorem coset_phase_norm (b : Bool) (c c' : Coset p) (hc1 : c ≠ .dil) (hc2 : c ≠ .shift 0)
    (hc3 : c ≠ .twist 0) (hc' : c' = Coset.act p N h ModularGroup.S c) (g' : SL(2, ℤ))
    (hg' : ∀ τ : ℍ, Coset.point p N c (ModularGroup.S • τ) = g' • Coset.point p N c' τ)
    (w : List Letter) (hw : wordMat w = g') (lam : ℂ)
    (hlam : ∀ U ∈ fixed N, HasParity (epsOf b) U → ∀ V ∈ fixed N, HasParity (epsOf b) V →
      ∑ r, wordRho N w U (Coset.perm p N h c r) * star (S N V r) =
        lam * ∑ u, U (Coset.perm p N h c' u) * star (V u)) (τ : ℍ) :
    ‖(weight b (TernaryThetaFourierInversion.inverted τ) : ℂ) * Coset.coeff p b c *
        wordJ N b w (Coset.point p N c' τ) * star (sFactor N b τ) * lam‖ =
      ‖(weight b τ : ℂ) * Coset.coeff p b c'‖ := by
  obtain ⟨lam₀, hn0, hl0, U, hU, hUp, V, hV, hVp, hP⟩ :=
    exists_lam_norm p h b c c' hc1 hc2 hc3 hc' g' hg' w hw
  have hlam_eq : lam = lam₀ := by
    have := (hlam U hU hUp V hV hVp).symm.trans (hl0 U hU hUp V hV hVp)
    exact mul_right_cancel₀ hP this
  subst hlam_eq
  have hp2 : p ≠ 2 := by
    rintro rfl
    have := Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 N) h
    simp at this
  have hc'3 := ne_twist_zero_of_act p h c c' hc3 g' hg'
  set n2 := (TernaryThetaAffineSourceUnitary.normalizer N) ^ 2 with hn2
  have hn2pos : 0 < n2 := by
    have := TernaryThetaAffineSourceUnitary.normalizer_pos N
    positivity
  set σ := Coset.point p N c' τ with hσ
  set k := w.count Letter.sL with hk
  set W0 := weight b τ with hW0
  set W1 := weight b (TernaryThetaFourierInversion.inverted τ) with hW1
  have hW0p := weight_pos b τ
  have hW1p := weight_pos b (TernaryThetaFourierInversion.inverted τ)
  -- the three modulus identities
  have E1 : W1 * ‖sFactor N b τ‖ ^ 2 * n2 = W0 := weight_inverted_mul N b τ
  have hπ : wordMat w • σ = Coset.point p N c (TernaryThetaFourierInversion.inverted τ) := by
    rw [hw, ← hg', TernaryThetaFourierInversion.inverted_eq_S]
  have E2 := wordJ_norm_sq (N := N) b w σ
  rw [hπ] at E2
  have hWσ : weight b σ = wfac b (cosetScale p c') * W0 :=
    weight_of_im b τ σ _ (cosetScale_pos p c') (point_im p c' τ)
  have hWπ : weight b (Coset.point p N c (TernaryThetaFourierInversion.inverted τ)) =
      wfac b (cosetScale p c) * W1 :=
    weight_of_im b _ _ _ (cosetScale_pos p c) (point_im p c _)
  rw [hWσ, hWπ] at E2
  have E4 := coeff_norm_sq p hp2 b c hc3
  have E4' := coeff_norm_sq p hp2 b c' hc'3
  have fp := wfac_pos b (cosetScale_pos p c)
  have fp' := wfac_pos b (cosetScale_pos p c')
  have hnorm : ‖(W1 : ℂ) * Coset.coeff p b c * wordJ N b w σ * star (sFactor N b τ) * lam‖ =
      W1 * ‖Coset.coeff p b c‖ * ‖wordJ N b w σ‖ * ‖sFactor N b τ‖ * ‖lam‖ := by
    simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hW1 ▸ hW1p)]
  have hnorm' : ‖(W0 : ℂ) * Coset.coeff p b c'‖ = W0 * ‖Coset.coeff p b c'‖ := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hW0 ▸ hW0p)]
  rw [hnorm, hnorm']
  have hpos : 0 ≤ W1 * ‖Coset.coeff p b c‖ * ‖wordJ N b w σ‖ * ‖sFactor N b τ‖ * ‖lam‖ :=
      by positivity
  refine (sq_eq_sq₀ hpos (by positivity)).mp ?_
  have hL : ‖lam‖ ^ 2 = n2 ^ (k + 1) := hn0
  have hs2 : ‖sFactor N b τ‖ ^ 2 = W0 / (W1 * n2) := by
    rw [eq_div_iff (by positivity)]; linarith
  have hJ2 : ‖wordJ N b w σ‖ ^ 2 =
      wfac b (cosetScale p c') * W0 / (wfac b (cosetScale p c) * W1 * n2 ^ k) := by
    rw [eq_div_iff (by positivity)]; linarith
  have hc2' : ‖Coset.coeff p b c‖ ^ 2 =
      ‖Coset.coeff p b c'‖ ^ 2 * (wfac b (cosetScale p c) / wfac b (cosetScale p c')) := by
    rw [E4, E4']; field_simp
  have hW1ne : W1 ≠ 0 := ne_of_gt hW1p
  have hW0ne : W0 ≠ 0 := ne_of_gt hW0p
  have hn2ne : n2 ≠ 0 := ne_of_gt hn2pos
  calc (W1 * ‖Coset.coeff p b c‖ * ‖wordJ N b w σ‖ * ‖sFactor N b τ‖ * ‖lam‖) ^ 2
      = W1 ^ 2 * ‖Coset.coeff p b c‖ ^ 2 * ‖wordJ N b w σ‖ ^ 2 * ‖sFactor N b τ‖ ^ 2 * ‖lam‖ ^ 2 :=
          by ring
    _ = (W0 * ‖Coset.coeff p b c'‖) ^ 2 := by
      rw [hL, hs2, hJ2, hc2', pow_succ]
      field_simp
      ring

end Cosets

end Weil
end DirichletWeylBound.POS.Equiv
