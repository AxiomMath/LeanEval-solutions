module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Eigenspace
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Two.AtkinLehner
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussTwistFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompleteCharacterSumIntermediate
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeSmoothRepresentative
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalClassicalEigenvector
public import LeanEval.DirichletWeyl.WeylBoundDraft.ClassicalSeedEigenEquation
public import LeanEval.DirichletWeyl.WeylBoundDraft.WeakEigenCuspRealization
public import LeanEval.DirichletWeyl.WeylBoundDraft.ClassicalTwistTileDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.ClassicalTwistCuspMeans
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Two.TwistAdjKey

set_option maxSynthPendingDepth 3

/-!
# POS-2 / twist adjointness for every `q` (odd `q` via Atkin–Lehner vanishing)

For `v` in the joint eigenspace `V` (level `q²`, trivial character) with smooth representative `F`, let
`w = dualTwist χ F = GaussTwist.apply χ⁻¹ F = Σ_a τ(χ)⁻¹ χ(a) F(· + a/q)`, the twist of `v` by `χ̄`:
a level-`q²` form with character `χ̄²` and Fourier coefficients `χ̄(n) ρ_v(n)`.

* `⟪twistL2 χ u, v⟫ = c ⟪u, w⟫` (twist adjointness), so `w = 0 ⟹ v ⟂ twistL2 χ u`;
* if `ρ_v(n) = 0` for all `n` coprime to `2q`, then the coefficients of `w` at odd `n` vanish
  (`χ̄(n) = 0` unless `n` is coprime to `q`).  For `2 ∣ q` all coefficients vanish ⟹ `w = 0`.
  For `2 ∤ q`, `w(z + 1/2) = w(z)` and `POS.Two.eq_zero_of_halfPeriod` gives `w = 0`.
This replaces the 2-depletion and the `T_2`-equivariance of `Mop` (see `BLUEPRINT-POS-2.md`).
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Two
open UpperHalfPlane Complex CongruenceSubgroup MeasureTheory CompactQuotientL2 HyperbolicQuotient EffectiveNebentypus AutomorphicLaplacian
open scoped InnerProductSpace MatrixGroups ContDiff

variable {q : ℕ} [NeZero q]

/-- **Fourier uniqueness**: a continuous `1`-periodic function with all unit-interval Fourier
coefficients zero vanishes identically (Parseval). -/
theorem eq_zero_of_coeff_eq_zero {f : ℝ → ℂ} (hc : Continuous f) (hp : Function.Periodic f 1)
    (h : ∀ n : ℤ, UnitIntervalFourier.coeff f n = 0) : f = 0 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := f) (s := Set.Icc (0:ℝ) 1)
    hc.continuousOn
  have hmem : MemLp f 2 (volume.restrict (Set.Ico (0:ℝ) 1)) := by
    refine MemLp.of_bound hc.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    exact hC x (Set.Ico_subset_Icc_self hx)
  have hs := UnitIntervalFourier.parseval hmem
  simp only [h, norm_zero] at hs
  have h0 : ∫ x in Set.Ico (0:ℝ) 1, ‖f x‖ ^ 2 = 0 := hs.unique (by simpa using hasSum_zero)
  have hint : IntegrableOn (fun x => ‖f x‖ ^ 2) (Set.Ico (0:ℝ) 1) :=
    ((hc.norm.pow 2).integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
  have hae : (fun x => ‖f x‖ ^ 2) =ᵐ[volume.restrict (Set.Ico (0:ℝ) 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => by positivity) hint).1 h0
  have hae' : f =ᵐ[volume.restrict (Set.Ico (0:ℝ) 1)] (0 : ℝ → ℂ) := by
    filter_upwards [hae] with x hx
    simpa using hx
  have heq : Set.EqOn f 0 (Set.Ico (0:ℝ) 1) := by
    refine Measure.eqOn_of_ae_eq hae' hc.continuousOn continuousOn_const ?_
    rw [interior_Ico, closure_Ioo (by norm_num)]
    exact Set.Ico_subset_Icc_self
  funext x
  have hx : f x = f (Int.fract x) := by
    have := hp.sub_int_mul_eq (⌊x⌋) (x := x)
    rw [Int.fract]; simpa using this.symm
  rw [hx]
  exact heq ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩

/-- The twist of `F` by the inverse character `χ̄`. -/
def dualTwist (χ : DirichletCharacter ℂ q) (F : ℍ → ℂ) : ℍ → ℂ := GaussTwist.apply χ⁻¹ F

/-- `F` tends to `0` at every cusp `σ ∞` (`σ ∈ SL₂(ℤ)`), uniformly in the real part. -/
def VanishesAtCusps (F : ℍ → ℂ) : Prop :=
  ∀ σ : SL(2, ℤ), ∀ ε : ℝ, 0 < ε → ∃ Y : ℝ, ∀ z : ℍ, Y ≤ (σ⁻¹ • z).im → ‖F z‖ ≤ ε

/-- Smooth, continuous, `Γ₀(q²)`-invariant, `1`-periodic, cusp-vanishing representative. -/
structure RegularV (F : ℍ → ℂ) : Prop where
  continuous : Continuous F
  smooth : ContDiffOn ℝ ∞ (CompactQuotientGreen.coord F) CompactPoincareSeries.upper
  invariant : ∀ γ ∈ Gamma0 (q * q), ∀ z, F (γ • z) = F z
  periodic : ∀ y : ℝ, 0 < y →
    Function.Periodic (fun x : ℝ => F (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ))) 1
  cusps : VanishesAtCusps F

section Reg
open Matrix.SpecialLinearGroup FrickeSmoothRepresentative CuspNebentypus KloostermanCosets HyperbolicQuotient CuspTailEnergy CuspScaling CuspWidthArithmetic

variable (lam : ℝ) (u : Domain (character (1 : DirichletCharacter ℂ (q * q)))
    (norm_character (1 : DirichletCharacter ℂ (q * q))))
  (he : laplacian (character (1 : DirichletCharacter ℂ (q * q)))
    (norm_character (1 : DirichletCharacter ℂ (q * q))) u = (lam : ℂ) • u.val)
  (hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule (1 : DirichletCharacter ℂ (q * q)))

include hc in
/-- Decay of the Fricke representative at the cusp `σ ∞`, `σ ∈ SL₂(ℤ)`. -/
lemma fricke_cusp_decay (σ : SL(2, ℤ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℍ, (width (q * q) σ : ℝ) ≤ z.im →
      ‖function (1 : DirichletCharacter ℂ (q * q)) u lam he (σ • z)‖ ≤
        C * Real.exp (-(Real.pi / (4 * (width (q * q) σ : ℝ))) * z.im) := by
  let ψ : DirichletCharacter ℂ (q * q) := 1
  let F := function ψ u lam he
  have hrep := ae_eq ψ u lam he hc
  have hw : ClassicalSeedEigenEquation.Equation ψ u.val lam :=
    ClassicalSeedEigenEquation.of_smooth ψ u.val lam F (smooth ψ u lam he) hrep
      (OriginalClassicalEigenvector.Delta_function ψ u lam he (index (q * q)) (singular ψ))
  have hauto (g : CongruenceSubgroup.Gamma0 (q * q)) (z : ℍ) :
      F (g • z) = nebentypus ψ g * F z := by
    have h := automorphic ψ u lam he hc (gamma0Projection (q * q) g) z
    rw [character_projection] at h
    rw [← HyperbolicQuotient.gamma0Projection_smul]
    exact h
  obtain ⟨i, g, hg⟩ := CuspCompactCore.integral_cusp_complete (q := q * q) σ
  obtain ⟨a, ha⟩ := CuspScalingTransition.exists_slice_shift ψ hauto
    (RationalCuspAtlas.matrix i) σ g hg
  have hs : Singular ψ (RationalCuspAtlas.matrix i) := fun g _ =>
    ClassicalTwistCuspMeans.trivial_nebentypus g
  obtain ⟨C, hC, hb⟩ := WeakEigenCuspExponentialDecay.norm_function_exp_decay ψ u.val lam hw i hs
  refine ⟨C, hC, fun z hz => ?_⟩
  let w : ℍ := mapGL ℝ ((dilation (q * q) σ)⁻¹) • z
  have hwi : w.im = z.im / (width (q * q) σ : ℝ) := CuspCompactCore.dilation_inverse_im σ z
  have hp : 0 < (width (q * q) σ : ℝ) := by exact_mod_cast width_pos (q * q) σ
  have hw1 : 1 ≤ w.im := by rw [hwi]; exact (le_div_iff₀ hp).mpr (by simpa using hz)
  have hs' : scaling (q * q) σ • w = σ • z := by
    dsimp [w, scaling]
    rw [map_inv, mul_smul, smul_inv_smul]
    rfl
  have e := ha w.im (by linarith) w.re
  rw [ClassicalTwistCuspMeans.trivial_nebentypus, one_mul] at e
  have e2 := WeakEigenCuspRealization.cusp_eq ψ u.val lam hw hc F (continuous ψ u lam he) hrep i hs
    (w.re + a) w.im (by linarith)
  have h1 : slice (q := q * q) F σ w.im w.re = F (σ • z) := by
    rw [ClassicalTwistTileDecay.slice_point (q := q * q), hs']
  have e3 : F (σ • z) = WeakEigenCuspBesselSmooth.function ψ u.val lam hw i hs (w.re + a, w.im) :=
    h1.symm.trans (e.trans e2)
  show ‖F (σ • z)‖ ≤ _
  rw [e3]
  convert hb (w.re + a) w.im hw1 using 2
  rw [hwi]
  congr 1
  field_simp

include hc in
/-- The Fricke representative is `Γ₀(q²)`-invariant. -/
lemma fricke_invariant (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 (q * q)) (z : ℍ) :
    function (1 : DirichletCharacter ℂ (q * q)) u lam he (γ • z) =
      function (1 : DirichletCharacter ℂ (q * q)) u lam he z := by
  have h := automorphic (1 : DirichletCharacter ℂ (q * q)) u lam he hc
    (gamma0Projection (q * q) ⟨γ, hγ⟩) z
  rw [character_projection, ClassicalTwistCuspMeans.trivial_nebentypus, one_mul,
    HyperbolicQuotient.gamma0Projection_smul] at h
  exact h

include hc in
/-- The Fricke representative vanishes at all cusps. -/
lemma fricke_vanishesAtCusps :
    VanishesAtCusps (function (1 : DirichletCharacter ℂ (q * q)) u lam he) := by
  intro σ ε hε
  obtain ⟨C, hC, hb⟩ := fricke_cusp_decay lam u he hc σ
  have hp : 0 < (width (q * q) σ : ℝ) := by exact_mod_cast width_pos (q * q) σ
  have hr : 0 < Real.pi / (4 * (width (q * q) σ : ℝ)) := by positivity
  have ht : Filter.Tendsto (fun t : ℝ => C * Real.exp (-(Real.pi / (4 * (width (q * q) σ : ℝ))) * t))
      Filter.atTop (nhds 0) := by
    have := (Real.tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hr))).const_mul C
    simpa using this
  obtain ⟨Y0, hY0⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
  refine ⟨max Y0 (width (q * q) σ : ℝ), fun z hz => ?_⟩
  have hz' : σ⁻¹ • z = σ⁻¹ • z := rfl
  have hzz : z = σ • (σ⁻¹ • z) := by rw [smul_inv_smul]
  rw [hzz]
  exact (hb _ ((le_max_right _ _).trans hz)).trans (hY0 _ ((le_max_left _ _).trans hz)).le

include hc in
/-- The Fricke representative is `1`-periodic horizontally. -/
lemma fricke_periodic (y : ℝ) (hy : 0 < y) :
    Function.Periodic (fun x : ℝ => function (1 : DirichletCharacter ℂ (q * q)) u lam he
      (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ))) 1 := by
  intro x
  have hT : ModularGroup.T ∈ Gamma0 (q * q) := by
    rw [Gamma0_mem]; simp [ModularGroup.T]
  have := fricke_invariant lam u he hc _ hT (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ))
  rw [UpperHalfPlane.modular_T_smul] at this
  show function _ u lam he (UpperHalfPlane.ofComplex (⟨x + 1, y⟩ : ℂ)) =
    function _ u lam he (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ))
  rw [← this]
  congr 1
  apply UpperHalfPlane.ext
  simp [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy,
    UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x + 1, y⟩ : ℂ)) hy]
  apply Complex.ext <;> simp [add_comm]

end Reg

/-- **TW-reg** (elliptic regularity + automorphy + cusp decay).  An element of the joint eigenspace `V` has a regular
representative.  Ported ingredients: `FrickeSmoothRepresentative` (at modulus `q*q`: `continuous`, `smooth`, `ae_eq`,
`automorphic`, `norm_exp_decay` at `∞`); decay at the other cusps: `OriginalCuspExponentialDecay` /
`AllCuspDecay` (`ActualClassicalThetaLift.all_cusp_decay`). -/
theorem exists_regular_rep (lam par : ℝ) (μ : ℕ → ℝ) (v : DomainL2 (q * q))
    (hv : v ∈ jointEigenspace (q := q) lam par μ) :
    ∃ F : ℍ → ℂ, RegularV (q := q) F ∧
      CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q * q)) v =ᵐ[volume] F := by
  obtain ⟨hc, ⟨hd, he⟩, -, -⟩ := hv
  refine ⟨FrickeSmoothRepresentative.function (1 : DirichletCharacter ℂ (q * q)) ⟨v, hd⟩ lam he, ?_,
    FrickeSmoothRepresentative.ae_eq _ _ lam he hc⟩
  exact ⟨FrickeSmoothRepresentative.continuous _ _ lam he, FrickeSmoothRepresentative.smooth _ _ lam he,
    fricke_invariant lam ⟨v, hd⟩ he hc, fricke_periodic lam ⟨v, hd⟩ he hc,
    fricke_vanishesAtCusps lam ⟨v, hd⟩ he hc⟩

/-- Conjugation of the shift `z ↦ z + n/q` by an element of `Γ₀(q²)`. -/
theorem exists_gamma0_smul_vadd (γ : SL(2, ℤ)) (g : ℤ) (hg : γ 1 0 = (q : ℤ) * q * g) (m n k : ℤ)
    (hk : m * γ 1 1 - γ 0 0 * n = q * k) (z : ℍ) :
    ∃ γ' ∈ Gamma0 (q * q), γ' • (((n : ℝ) / q) +ᵥ z) = ((m : ℝ) / q) +ᵥ (γ • z) := by
  have hdet := γ.2
  rw [Matrix.det_fin_two] at hdet
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hden : ((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
    have := UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) z
    simpa [UpperHalfPlane.denom] using this
  obtain ⟨γ', h00, h01, h10, h11⟩ : ∃ γ' : SL(2, ℤ), γ' 0 0 = γ 0 0 + m * q * g ∧
      γ' 0 1 = γ 0 1 + k - m * g * n ∧ γ' 1 0 = (q : ℤ) * q * g ∧ γ' 1 1 = γ 1 1 - q * g * n := by
    refine ⟨⟨!![γ 0 0 + m * q * g, γ 0 1 + k - m * g * n; (q : ℤ) * q * g, γ 1 1 - q * g * n], ?_⟩,
      rfl, rfl, rfl, rfl⟩
    simp only [Matrix.det_fin_two_of]
    rw [hg] at hdet
    linear_combination hdet + (q * g : ℤ) * hk
  refine ⟨γ', ?_, ?_⟩
  · rw [Gamma0_mem, h10, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨g, by push_cast; ring⟩
  · ext
    have hden' : (((γ' 1 0 : ℤ) : ℂ) * ((n : ℝ) / q +ᵥ z : ℍ) + ((γ' 1 1 : ℤ) : ℂ)) =
        ((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ) := by
      rw [h10, h11, hg, coe_vadd]; push_cast; field_simp; ring
    rw [coe_specialLinearGroup_apply]
    simp only [coe_vadd, UpperHalfPlane.coe_smul, coe_specialLinearGroup_apply, h00, h01, h10, h11, hg] at hden' ⊢
    simp only [eq_intCast, algebraMap_int_eq, Int.cast_id] at *
    rw [hg] at hden
    push_cast at hden hden' ⊢
    rw [hden']
    have hden3 : (q : ℂ) ^ 2 * g * z + (γ 1 1 : ℤ) ≠ 0 := by
      intro h; apply hden; linear_combination h
    have hkC : (m : ℂ) * (γ 1 1 : ℤ) - (γ 0 0 : ℤ) * n = q * k := by exact_mod_cast hk
    field_simp
    linear_combination (-1 : ℂ) * hkC

/-- **TW-inv** (Shimura, Prop. 3.64: twisting a level-`q²` trivial-character form by a primitive character mod `q`
gives level `q²` and character `χ̄²`).  Only `‖·‖`-invariance is needed.  Proof: for `γ = (α β; γ₀ δ) ∈ Γ₀(q²)` and
`a ∈ ℤ/q` one has `T^{a/q} γ = γ_a T^{a'/q}` with `γ_a ∈ Γ₀(q²)`, `a' ≡ a δ²  (q)` (entries are integral since
`q² ∣ γ₀`); reindex the sum, the character gives `χ(δ)⁻²`. -/
theorem dualTwist_norm_gamma0 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (F : ℍ → ℂ)
    (hinv : ∀ γ ∈ Gamma0 (q * q), ∀ z, F (γ • z) = F z) :
    ∀ γ ∈ Gamma0 (q * q), ∀ z, ‖dualTwist χ F (γ • z)‖ = ‖dualTwist χ F z‖ := by
  intro γ hγ z
  have hdet := γ.2
  rw [Matrix.det_fin_two] at hdet
  have h10 : ((γ 1 0 : ℤ) : ZMod (q * q)) = 0 := Gamma0_mem.mp hγ
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h10
  obtain ⟨g, hg⟩ := h10
  have hg' : γ 1 0 = (q : ℤ) * q * g := by rw [hg]; push_cast; ring
  -- `δ` is a unit mod `q`
  have h1 : ((γ 0 0 : ℤ) : ZMod q) * (γ 1 1 : ℤ) = 1 := by
    have := congrArg (fun x : ℤ => (x : ZMod q)) hdet
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_one, hg', Int.cast_zero] at this
    simpa using this
  let w : (ZMod q)ˣ := ⟨((γ 1 1 : ℤ) : ZMod q), ((γ 0 0 : ℤ) : ZMod q), by rw [mul_comm]; exact h1, h1⟩
  have key : ∀ a : ZMod q, F (((a.val : ℝ) / q) +ᵥ (γ • z)) =
      F ((((w ^ 2 • a).val : ℝ) / q) +ᵥ z) := by
    intro a
    have hd : (q : ℤ) ∣ (a.val : ℤ) * γ 1 1 - γ 0 0 * ((w ^ 2 • a).val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Units.smul_def]
      simp only [pow_two, Units.val_mul, w]
      linear_combination (a * (γ 1 1 : ZMod q)) * (-h1)
    obtain ⟨k, hk⟩ := hd
    obtain ⟨γ', hγ', he⟩ := exists_gamma0_smul_vadd γ g hg' (a.val : ℤ) ((w ^ 2 • a).val : ℤ) k hk z
    have := hinv γ' hγ' ((((w ^ 2 • a).val : ℤ) : ℝ) / q +ᵥ z)
    rw [he] at this
    push_cast at this ⊢
    exact this
  have hsum : GaussTwist.sum χ⁻¹ F (γ • z) = (χ (w ^ 2 : (ZMod q)ˣ))⁻¹ * GaussTwist.sum χ⁻¹ F z := by
    unfold GaussTwist.sum
    simp only [inv_inv, key]
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (MulAction.toPerm (w ^ 2)) _ _ (fun a => ?_)
    have hne : χ (w ^ 2 : (ZMod q)ˣ) ≠ 0 := by
      intro h; have := χ.unit_norm_eq_one (w ^ 2); rw [h] at this; simp at this
    have : χ ((w ^ 2 : (ZMod q)ˣ) • a) = χ (w ^ 2 : (ZMod q)ˣ) * χ a := by
      rw [Units.smul_def, smul_eq_mul, map_mul]
    simp only [MulAction.toPerm_apply, this]
    field_simp
  unfold dualTwist GaussTwist.apply
  rw [hsum]
  simp [norm_mul, norm_inv]

/-- Key computation for `dualTwist_vanishesAtCusps`: `T^{n/q} σ = σ' B` with `B` upper triangular, so the
imaginary part at the cusp `σ'∞` of the shifted point is at least `1/q²` times the one at `σ∞`. -/
theorem exists_cusp_shift (n : ℤ) (σ : SL(2, ℤ)) :
    ∃ τ : SL(2, ℤ), ∀ z : ℍ, (σ⁻¹ • z).im / (q : ℝ) ^ 2 ≤ (τ⁻¹ • (((n : ℝ) / q) +ᵥ z)).im := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  set a := σ 0 0 with ha
  set b := σ 0 1 with hb
  set c := σ 1 0 with hc
  set d := σ 1 1 with hd
  have hdet : a * d - b * c = 1 := by
    have := σ.det_coe
    rw [Matrix.det_fin_two] at this; simpa using this
  have hqZ : (q : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne q
  obtain ⟨A, hA⟩ : ∃ A : ℤ, A = q * a + n * c := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℤ, C = q * c := ⟨_, rfl⟩
  have hg0 : Int.gcd A C ≠ 0 := by
    intro h
    rw [Int.gcd_eq_zero_iff] at h
    obtain ⟨h1, h2⟩ := h
    have hc0 : c = 0 := by
      rcases mul_eq_zero.mp (hC ▸ h2 : (q : ℤ) * c = 0) with h | h
      · exact absurd h hqZ
      · exact h
    have : (q : ℤ) * a = 0 := by rw [hc0] at hA; simpa [hA] using h1
    have ha0 : a = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hqZ
      · exact h
    simp [hc0, ha0] at hdet
  set g := Int.gcd A C with hg
  obtain ⟨A', hA'⟩ := Int.gcd_dvd_left A C
  obtain ⟨C', hC'⟩ := Int.gcd_dvd_right A C
  have hgZ : (g : ℤ) ≠ 0 := by exact_mod_cast hg0
  have hcop : IsCoprime (-C') A' := by
    have := Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd (i := A) (j := C) (Nat.pos_of_ne_zero hg0))
    have e1 : A / (g : ℤ) = A' := by rw [hA']; exact Int.mul_ediv_cancel_left _ hgZ
    have e2 : C / (g : ℤ) = C' := by rw [hC']; exact Int.mul_ediv_cancel_left _ hgZ
    rw [e1, e2] at this
    exact (this.symm).neg_left
  obtain ⟨τ, h10, h11⟩ := hcop.exists_SL2_row 1
  refine ⟨τ⁻¹, fun z => ?_⟩
  rw [inv_inv]
  have hdetτ : τ 0 0 * τ 1 1 - τ 0 1 * τ 1 0 = 1 := by
    have := τ.det_coe
    rw [Matrix.det_fin_two] at this; simpa using this
  rw [h10, h11] at hdetτ
  obtain ⟨u, hu⟩ : ∃ u : ℍ, u = σ⁻¹ • z := ⟨_, rfl⟩
  have hz : z = σ • u := by rw [hu, smul_inv_smul]
  have hgpos : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hg0
  have key : ∃ β0 : ℝ, ((τ • (((n : ℝ) / q) +ᵥ z) : ℍ) : ℂ) =
      ((g : ℝ) ^ 2 / (q : ℝ) ^ 2 : ℝ) * (u : ℂ) + β0 := by
    refine ⟨(τ 0 0 * (b + n * d / q) + τ 0 1 * d) * g / q, ?_⟩
    have hD : (c : ℂ) * u + d ≠ 0 := by
      have := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ σ) u
      simpa [UpperHalfPlane.denom] using this
    have e1 : (q : ℂ) * a + n * c = g * (A' : ℂ) := by
      have := hA.symm.trans hA'
      exact_mod_cast this
    have e2 : (q : ℂ) * c = g * (C' : ℂ) := by
      have := hC.symm.trans hC'
      exact_mod_cast this
    have e3 : (a : ℂ) * d - b * c = 1 := by exact_mod_cast hdet
    have e4 : (τ 0 0 : ℂ) * A' + τ 0 1 * C' = 1 := by
      have : τ 0 0 * A' + τ 0 1 * C' = 1 := by linarith
      exact_mod_cast this
    rw [hz, UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_vadd,
      UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [eq_intCast, h10, h11, algebraMap_int_eq, Int.coe_castRingHom, Int.cast_neg]
    rw [← ha, ← hb, ← hc, ← hd]
    push_cast
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq
    have hgC : (g : ℂ) ≠ 0 := by exact_mod_cast hg0
    have hD2 : (u : ℂ) * c + d ≠ 0 := by rwa [mul_comm]
    have hden : -(C' : ℂ) * ((n : ℂ) / q + ((a : ℂ) * u + b) / ((c : ℂ) * u + d)) + A' =
        ((q : ℂ) / g) / ((c : ℂ) * u + d) := by
      field_simp
      linear_combination ((n : ℂ) * ((u : ℂ) * c + d) + q * (a * u + b)) * e2
        - (q : ℂ) * ((u : ℂ) * c + d) * e1 + (q : ℂ) ^ 2 * e3
    rw [hden]
    field_simp
    linear_combination (u : ℂ) * ((τ 0 0 : ℂ) * e1 + (τ 0 1 : ℂ) * e2 + (g : ℂ) * e4)
  obtain ⟨β0, hβ⟩ := key
  have him : (τ • (((n : ℝ) / q) +ᵥ z) : ℍ).im = (g : ℝ) ^ 2 / (q : ℝ) ^ 2 * u.im := by
    have := congrArg Complex.im hβ
    rw [UpperHalfPlane.coe_im] at this
    rw [this, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
    simp
  rw [him, ← hu]
  have hqpos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ hqpos]
  have : u.im * 1 ≤ u.im * (g : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) u.im_pos.le
  have h2 : (g : ℝ) ^ 2 / (q : ℝ) ^ 2 * u.im * (q : ℝ) ^ 2 = u.im * (g : ℝ) ^ 2 := by
    field_simp
  rw [h2]; linarith

/-- **TW-cusp**: the twist of a function vanishing at all cusps vanishes at all cusps.  For `σ ∈ SL₂(ℤ)`,
`T^{a/q} σ = σ' B` with `σ' ∈ SL₂(ℤ)`, `B` upper triangular with positive diagonal `(1/m, m)` (`m ∣ q`), so
`Im(σ⁻¹ T^{-a/q}…)` is `Im(σ'⁻¹ z) m²`-comparable; finitely many `a`. -/
theorem dualTwist_vanishesAtCusps (χ : DirichletCharacter ℂ q) (F : ℍ → ℂ) (hF : VanishesAtCusps F) :
    VanishesAtCusps (dualTwist χ F) := by
  intro σ ε hε
  set χ' := χ⁻¹ with hχ'
  set c0 : ℝ := ‖(GaussTwist.tau χ'⁻¹)⁻¹‖ with hc0
  have hc0n : 0 ≤ c0 := norm_nonneg _
  have hqr : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hden : (0 : ℝ) < c0 * q + 1 := by positivity
  set ε' : ℝ := ε / (c0 * q + 1) with hε'
  have hε'pos : 0 < ε' := div_pos hε hden
  choose τ hτ using fun a : ZMod q => exists_cusp_shift (q := q) (a.val : ℤ) σ
  choose Y hY using fun a : ZMod q => hF (τ a) ε' hε'pos
  have hqpos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
  refine ⟨(q : ℝ) ^ 2 * ∑ a, |Y a|, fun z hz => ?_⟩
  have hdiv : (∑ a, |Y a|) ≤ (σ⁻¹ • z).im / (q : ℝ) ^ 2 := by
    rw [le_div_iff₀ hqpos]; linarith
  have each : ∀ a : ZMod q, ‖F (((a.val : ℝ) / (q : ℝ)) +ᵥ z)‖ ≤ ε' := by
    intro a
    apply hY a
    have h1 := hτ a z
    have h2 : Y a ≤ ∑ a, |Y a| :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun a => |Y a|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ a))
    simp only [Int.cast_natCast] at h1
    linarith
  unfold dualTwist GaussTwist.apply GaussTwist.sum
  rw [norm_mul]
  have hsum : ‖∑ a : ZMod q, χ'⁻¹ a * F (((a.val : ℝ) / (q : ℝ)) +ᵥ z)‖ ≤ q * ε' := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ a : ZMod q, ‖χ'⁻¹ a * F (((a.val : ℝ) / (q : ℝ)) +ᵥ z)‖
        ≤ ∑ _a : ZMod q, ε' := Finset.sum_le_sum fun a _ => by
          rw [norm_mul]
          calc _ ≤ 1 * ε' := mul_le_mul (DirichletCharacter.norm_le_one _ _) (each a)
                (norm_nonneg _) zero_le_one
            _ = ε' := one_mul _
      _ = q * ε' := by simp [Finset.sum_const, ZMod.card]
  calc ‖(GaussTwist.tau χ'⁻¹)⁻¹‖ * ‖∑ a : ZMod q, χ'⁻¹ a * F (((a.val : ℝ) / (q : ℝ)) +ᵥ z)‖
      ≤ c0 * (q * ε') := mul_le_mul_of_nonneg_left hsum hc0n
    _ = (c0 * q) / (c0 * q + 1) * ε := by rw [hε']; ring
    _ ≤ 1 * ε := by
        apply mul_le_mul_of_nonneg_right _ hε.le
        rw [div_le_one hden]; linarith
    _ = ε := one_mul _

theorem dualTwist_continuous (χ : DirichletCharacter ℂ q) {F : ℍ → ℂ} (hF : Continuous F) :
    Continuous (dualTwist χ F) := by
  unfold dualTwist GaussTwist.apply GaussTwist.sum
  refine continuous_const.mul (continuous_finset_sum _ fun a _ => continuous_const.mul ?_)
  refine hF.comp ?_
  refine UpperHalfPlane.isEmbedding_coe.continuous_iff.2 ?_
  simp only [Function.comp_def, UpperHalfPlane.coe_vadd]
  exact continuous_const.add UpperHalfPlane.continuous_coe

/-- Fourier coefficients of the dual twist. -/
theorem dualTwist_coefficient (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {F : ℍ → ℂ}
    (hF : RegularV (q := q) F) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    SmoothInfinityCoefficient.coefficient (dualTwist χ F) n y =
      χ⁻¹ (n : ZMod q) * SmoothInfinityCoefficient.coefficient F n y :=
  GaussTwistFourier.coefficient χ⁻¹ (CompleteCharacterSumIntermediate.inverse_primitive χ hχ) F
    hF.smooth hy (hF.periodic y hy) n

theorem dualTwist_coefficient_eq_zero (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {F : ℍ → ℂ}
    (hF : RegularV (q := q) F)
    (hcoef : ∀ n : ℤ, n.natAbs.Coprime (2 * q) → ∀ y : ℝ, 0 < y →
      SmoothInfinityCoefficient.coefficient F n y = 0)
    {n : ℤ} (hn : n.natAbs.Coprime 2) {y : ℝ} (hy : 0 < y) :
    SmoothInfinityCoefficient.coefficient (dualTwist χ F) n y = 0 := by
  rw [dualTwist_coefficient χ hχ hF n hy]
  by_cases hu : IsUnit (n : ZMod q)
  · have hq : n.natAbs.Coprime q := by
      have h1 : IsUnit (((n.natAbs : ℤ)) : ZMod q) := by
        rw [Int.natCast_natAbs]
        rcases abs_choice n with h | h <;> rw [h]
        · exact hu
        · simpa using hu.neg
      exact (ZMod.isUnit_iff_coprime n.natAbs q).1 (by simpa using h1)
    rw [hcoef n (Nat.Coprime.mul_right hn hq) y hy, mul_zero]
  · rw [MulChar.map_nonunit _ hu, zero_mul]

/-- **TW-half** (Fourier uniqueness).  If the coefficients of the smooth `1`-periodic `F` vanish at all `n` coprime to
`2q`, then `dualTwist χ F` is `1/2`-periodic: its coefficient at `n` is `χ̄(n) ρ_F(n)` (`GaussTwistFourier.coefficient`),
which vanishes for odd `n`; a continuous period-`1` function is determined by its Fourier coefficients, and
`z ↦ z + 1/2` multiplies the `n`-th coefficient by `(-1)^n`. -/
theorem dualTwist_halfPeriod (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {F : ℍ → ℂ}
    (hF : RegularV (q := q) F)
    (hcoef : ∀ n : ℤ, n.natAbs.Coprime (2 * q) → ∀ y : ℝ, 0 < y →
      SmoothInfinityCoefficient.coefficient F n y = 0) :
    ∀ z, dualTwist χ F (affineMap 1 (1 / 2) one_pos z) = dualTwist χ F z := by
  intro z
  set G := dualTwist χ F with hG
  have hy := z.im_pos
  set g : ℝ → ℂ := fun x => G (UpperHalfPlane.ofComplex (⟨x, z.im⟩ : ℂ)) with hg
  have hgc : Continuous g := by
    refine (dualTwist_continuous χ hF.continuous).comp ?_
    exact (Continuous.upperHalfPlaneMk (f := fun x : ℝ => (⟨x, z.im⟩ : ℂ))
      (Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const))
      (fun _ => hy)).congr (fun x => by
        apply UpperHalfPlane.ext
        simp [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, z.im⟩ : ℂ)) hy])
  have hgp : Function.Periodic g 1 :=
    GaussTwistFourier.periodic χ⁻¹ F hy (hF.periodic z.im hy)
  have hshift : ∀ x, G (affineMap 1 (1 / 2) one_pos (UpperHalfPlane.ofComplex (⟨x, z.im⟩ : ℂ))) =
      g (x + 1 / 2) := by
    intro x
    simp only [hg]
    congr 1
    apply UpperHalfPlane.ext
    simp only [affineMap, UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, z.im⟩ : ℂ)) hy,
      UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x + 1 / 2, z.im⟩ : ℂ)) hy]
    apply Complex.ext <;> simp
  have hd : (fun x => g (x + 1 / 2) - g x) = 0 := by
    apply eq_zero_of_coeff_eq_zero
    · exact (hgc.comp (continuous_id.add continuous_const)).sub hgc
    · intro x
      show g (x + 1 + 1 / 2) - g (x + 1) = g (x + 1 / 2) - g x
      rw [add_right_comm x 1, hgp (x + 1 / 2), hgp x]
    · intro n
      have hodd : ∀ n : ℤ, ¬ Even n → UnitIntervalFourier.coeff g n = 0 := by
        intro n hn
        have h2 : n.natAbs.Coprime 2 := by
          rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
          intro hd
          exact hn (by simpa [Int.natAbs_dvd_natAbs, even_iff_two_dvd] using
            (Int.natAbs_dvd_natAbs.1 (by simpa using hd) : (2:ℤ) ∣ n))
        exact dualTwist_coefficient_eq_zero χ hχ hF hcoef h2 hy
      have hint : ∀ f : ℝ → ℂ, Continuous f →
          IntegrableOn (fun x => CuspFourierPhase.phase (-n) x * f x) (Set.Ico (0:ℝ) 1) := fun f hf =>
        (((CuspFourierPhase.smooth (-n)).continuous.mul hf).integrableOn_Icc).mono_set
          Set.Ico_subset_Icc_self
      have hlin : UnitIntervalFourier.coeff (fun x => g (x + 1 / 2) - g x) n =
          UnitIntervalFourier.coeff (fun x => g (x + 1 / 2)) n - UnitIntervalFourier.coeff g n := by
        simp only [UnitIntervalFourier.coeff, mul_sub]
        exact integral_sub (hint _ (hgc.comp (continuous_id.add continuous_const))) (hint _ hgc)
      rw [hlin, GaussTwistFourier.coeff_translate hgp]
      by_cases hn : Even n
      · obtain ⟨k, hk⟩ := hn
        have : CuspFourierPhase.phase n (1 / 2) = 1 := by
          simp only [CuspFourierPhase.phase, CuspFourierPhase.frequency, hk]
          rw [Complex.exp_eq_one_iff]
          exact ⟨k, by push_cast; ring⟩
        rw [this]; ring
      · rw [hodd n hn]; ring
  have := congrFun hd z.re
  have hz : UpperHalfPlane.ofComplex (⟨z.re, z.im⟩ : ℂ) = z := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨z.re, z.im⟩ : ℂ)) hy]
    apply Complex.ext <;> simp
  have h1 := hshift z.re
  rw [hz] at h1
  have h2 : g z.re = G z := by simp only [hg, hz]
  rw [h1]
  simpa [sub_eq_zero, h2] using this

/-- **TW-zero** (`2 ∣ q`): all coefficients of `dualTwist χ F` vanish (`n` coprime to `q` is coprime to `2q`), so it is
zero (Fourier uniqueness again). -/
theorem dualTwist_eq_zero_of_two_dvd (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (h2 : 2 ∣ q) {F : ℍ → ℂ}
    (hF : RegularV (q := q) F)
    (hcoef : ∀ n : ℤ, n.natAbs.Coprime (2 * q) → ∀ y : ℝ, 0 < y →
      SmoothInfinityCoefficient.coefficient F n y = 0) :
    dualTwist χ F = 0 := by
  funext z
  have hy := z.im_pos
  set g : ℝ → ℂ := fun x => dualTwist χ F (UpperHalfPlane.ofComplex (⟨x, z.im⟩ : ℂ)) with hg
  have hgc : Continuous g := by
    refine (dualTwist_continuous χ hF.continuous).comp ?_
    exact (Continuous.upperHalfPlaneMk (f := fun x : ℝ => (⟨x, z.im⟩ : ℂ))
      (Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const))
      (fun _ => hy)).congr (fun x => by
        apply UpperHalfPlane.ext
        simp [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, z.im⟩ : ℂ)) hy])
  have hgp : Function.Periodic g 1 :=
    GaussTwistFourier.periodic χ⁻¹ F hy (hF.periodic z.im hy)
  have h0 : g = 0 := by
    apply eq_zero_of_coeff_eq_zero hgc hgp
    intro n
    change SmoothInfinityCoefficient.coefficient (dualTwist χ F) n z.im = 0
    by_cases h2n : n.natAbs.Coprime 2
    · exact dualTwist_coefficient_eq_zero χ hχ hF hcoef h2n hy
    · rw [dualTwist_coefficient χ hχ hF n hy]
      have hnu : ¬ IsUnit (n : ZMod q) := by
        intro hu
        apply h2n
        have h1 : IsUnit (((n.natAbs : ℤ)) : ZMod q) := by
          rw [Int.natCast_natAbs]
          rcases abs_choice n with h | h <;> rw [h]
          · exact hu
          · simpa using hu.neg
        have hq := (ZMod.isUnit_iff_coprime n.natAbs q).1 (by simpa using h1)
        exact Nat.Coprime.coprime_dvd_right h2 hq
      rw [MulChar.map_nonunit _ hnu, zero_mul]
  have hz : UpperHalfPlane.ofComplex (⟨z.re, z.im⟩ : ℂ) = z := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨z.re, z.im⟩ : ℂ)) hy]
    apply Complex.ext <;> simp
  have := congrFun h0 z.re
  simpa [hg, hz] using this

/-- **The key vanishing** (all `q`).  `dualTwist χ F = 0` as soon as the coefficients of `F` at `(n, 2q) = 1` vanish. -/
theorem dualTwist_eq_zero (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {F : ℍ → ℂ}
    (hF : RegularV (q := q) F)
    (hcoef : ∀ n : ℤ, n.natAbs.Coprime (2 * q) → ∀ y : ℝ, 0 < y →
      SmoothInfinityCoefficient.coefficient F n y = 0) :
    dualTwist χ F = 0 := by
  by_cases h2 : 2 ∣ q
  · exact dualTwist_eq_zero_of_two_dvd χ hχ h2 hF hcoef
  · have hodd : Odd (q * q) := by
      have : Odd q := Nat.odd_iff.mpr (by omega)
      exact this.mul this
    exact eq_zero_of_halfPeriod hodd _ (dualTwist_norm_gamma0 χ hχ F hF.invariant)
      (fun z => by rw [dualTwist_halfPeriod χ hχ hF hcoef z])
      (dualTwist_vanishesAtCusps χ F hF.cusps)

/-- **TW-adj** (twist adjointness; routes R1/R2 of).  `⟪twistL2 χ u, v⟫ = c ⟪u, dualTwist χ F⟫_{Γ₀(q²)}`
(`F = Σ_a c_a u(· + a/q)`, shift `z ↦ z - a/q` in the Petersson integral over a `Γ₀(q²)`-fundamental domain,
`c_a = τ(χ̄)⁻¹ χ̄(a)` ... ), hence `v ⟂ twistL2 χ u` when `dualTwist χ F = 0`. -/
theorem inner_twistL2_eq_zero_of_dualTwist_eq_zero (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (u : Domain (character χ) (norm_character χ))
    (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u = (lam : ℂ) • u.val)
    (hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule χ) (v : DomainL2 (q * q))
    {F : ℍ → ℂ} (hF : RegularV (q := q) F)
    (hFv : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q * q)) v =ᵐ[volume] F)
    (h : dualTwist χ F = 0) :
    ⟪twistL2 χ u lam he, v⟫_ℂ = 0 := by
  classical
  set f := FrickeSmoothRepresentative.function χ u lam he with hfdef
  have hTw : OriginalGaussTwist.function χ u lam he = GaussTwist.apply χ f := rfl
  have h_eq : twistL2 χ u lam he =
      (ClassicalTwistL2.actual χ u lam he hc).toLp (OriginalGaussTwist.function χ u lam he) := by
    unfold twistL2; rw [dif_pos hc]
  have hA1 : ∀ᵐ z ∂(volume.restrict (gamma0Domain (q * q))),
      (twistL2 χ u lam he : ℍ → ℂ) z = GaussTwist.apply χ f z := by
    rw [h_eq]; exact (ClassicalTwistL2.actual χ u lam he hc).coeFn_toLp
  have hA2 : ∀ᵐ z ∂(volume.restrict (gamma0Domain (q * q))), (v : ℍ → ℂ) z = F z := by
    filter_upwards [CuspidalZeroMode.representative_ae_domain (1 : DirichletCharacter ℂ (q * q)) v,
      ae_restrict_of_ae hFv] with z h1 h2
    rw [← h1, h2]
  have hinner : ⟪twistL2 χ u lam he, v⟫_ℂ =
      ∫ z in gamma0Domain (q * q), star (GaussTwist.apply χ f z) * F z := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hA1, hA2] with z h1 h2
    rw [h1, h2]
    simp [mul_comm]
  rw [hinner]
  have hfc : Continuous f := FrickeSmoothRepresentative.continuous χ u lam he
  have hf2 : IntegrableOn (fun z => ‖f z‖ ^ 2) (gamma0Domain q) := by
    have h1 : MemLp f 2 (volume.restrict (gamma0Domain q)) := by
      refine (Lp.memLp u.val).ae_eq ?_
      filter_upwards [CuspidalZeroMode.representative_ae_domain χ u.val,
        ae_restrict_of_ae (FrickeSmoothRepresentative.ae_eq χ u lam he hc)] with z h1 h2
      rw [← h1, h2]
    exact (memLp_two_iff_integrable_sq_norm hfc.aestronglyMeasurable).mp h1
  have hF2 : IntegrableOn (fun z => ‖F z‖ ^ 2) (gamma0Domain (q * q)) := by
    have h1 : MemLp F 2 (volume.restrict (gamma0Domain (q * q))) :=
      (Lp.memLp v).ae_eq hA2
    exact (memLp_two_iff_integrable_sq_norm hF.continuous.aestronglyMeasurable).mp h1
  have hT2 : IntegrableOn (fun z => ‖GaussTwist.apply χ f z‖ ^ 2) (gamma0Domain (q * q)) :=
    (memLp_two_iff_integrable_sq_norm
      (TwistShift.continuous_apply_gauss χ hfc).aestronglyMeasurable).mp
      (ClassicalTwistL2.actual χ u lam he hc)
  exact TwistShift.key_integral_zero χ hχ f F hfc hF.continuous
    (FrickeSmoothRepresentative.automorphic χ u lam he hc) hF.invariant
    (fun γ hγ z => ClassicalTwistCuspidal.level χ u lam he hc ⟨γ, hγ⟩ z) hf2 hF2 hT2 h

end DirichletWeylBound.POS.Two
