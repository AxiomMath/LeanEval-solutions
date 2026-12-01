module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.MixedModelOdd

set_option maxSynthPendingDepth 3

/-!
# POS-Ξ S: SHIM1 for the vector kernel (second half)

The first half (up to the Poisson kernel and zero-mode computation) is `Shim1Base.lean`, the orbit decomposition
`pairingCoeff_orbit` is in `MixedModel.lean`; this file has the unfolding, the Whittaker step and `shim1_vec`.
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.POS.Unit.Xi

open UpperHalfPlane MeasureTheory Set TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates
open TernaryThetaCosetTranslation (e)
open scoped Classical

variable {q : ℕ} [NeZero q]

/-- **S3a-ii (pairingCoeff_eq_orbitSum).**  The heart: Poisson-transformed kernel (`kernel_poisson`) as a lattice sum over
`(C,k) ∈ (½ℤ)²`; the `(0,0)` term has no `x`-frequency `1`; `(C,k) = n·(0,1)γ`, `γ ∈ Γ_∞\SL₂(ℤ)` and Weil covariance of the
pairing `Σ_r conj(g_r) Θ_r` under `SL₂(ℤ)` (`TernaryThetaLift.pairing_S/T`; `projectU` is self-adjoint and fixes `g`, so the
pairing of `g` with the projected kernel equals the pairing with the unprojected one) reduce `pairingCoeff` to the orbit sum of
the `C = 0` frequency-1 term `P = zeroModeP` (`zero_mode_freq_one`; the `−I`/`−s` partner doubles it).  Also `P` is
`1`-periodic.  Absolute convergence of the lattice sums is part of the statement (via `tsum` equality with summable terms). -/
theorem pairingCoeff_eq_orbitSum {F : ℍ → ℂ} (hF : POS.IsRegTest q F) (y : ℝ) (hy : 0 < y) :
    (∀ u v : ℝ, zeroModeP (q * q) (shintaniVecU false F) y (u + 1) v =
      zeroModeP (q * q) (shintaniVecU false F) y u v) ∧
    ∀ τ : ℍ, pairingCoeff (q * q) (shintaniVecU false F) y τ =
      orbitSumInf (fun τ' : ℍ => zeroModeP (q * q) (shintaniVecU false F) y τ'.re τ'.im) τ := by
  refine ⟨fun u v => ?_, pairingCoeff_orbit hF y hy⟩
  unfold zeroModeP
  refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun j _ => ?_
  exact zeroModeTerm_periodic false (Nat.dvd_of_mem_divisors hn) j y u v

/-- The translation `z ↦ z + n` as an element of `Γ_∞`. -/
def infTranslation (n : ℤ) : infStab :=
  ⟨HyperbolicQuotient.effectiveProjection (ModularGroup.T ^ n), by
    rw [map_zpow]; exact Subgroup.zpow_mem_zpowers _ _⟩

theorem infTranslation_re (n : ℤ) (z : ℍ) : (infTranslation n • z).re = z.re + n := by
  change (HyperbolicQuotient.effectiveProjection (ModularGroup.T ^ n) • z).re = _
  rw [HyperbolicQuotient.effectiveProjection_smul]
  exact ModularGroup.re_T_zpow_smul z n

theorem infTranslation_im (n : ℤ) (z : ℍ) : (infTranslation n • z).im = z.im := by
  change (HyperbolicQuotient.effectiveProjection (ModularGroup.T ^ n) • z).im = _
  rw [HyperbolicQuotient.effectiveProjection_smul]
  exact ModularGroup.im_T_zpow_smul z n

theorem infTranslation_surjective : Function.Surjective infTranslation := by
  rintro ⟨g, hg⟩
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  exact ⟨n, Subtype.ext (by simp [infTranslation, map_zpow])⟩

theorem cuspStrip_fundamental_infStab :
    IsFundamentalDomain infStab PoincareUnfolding.cuspStrip volume := by
  apply IsFundamentalDomain.mk' PoincareUnfolding.measurableSet_cuspStrip.nullMeasurableSet
  intro z
  refine ⟨infTranslation (-Int.floor z.re), ?_, ?_⟩
  · change 0 ≤ (infTranslation (-Int.floor z.re) • z).re ∧
      (infTranslation (-Int.floor z.re) • z).re < 1
    rw [infTranslation_re]
    push_cast
    constructor <;> linarith [Int.floor_le z.re, Int.lt_floor_add_one z.re]
  · intro h hh
    obtain ⟨n, rfl⟩ := infTranslation_surjective h
    apply congrArg infTranslation
    have h0 : 0 ≤ z.re + n ∧ z.re + n < 1 := by
      simpa only [PoincareUnfolding.cuspStrip, Set.mem_setOf_eq, infTranslation_re] using hh
    have hn : Int.floor z.re = -n := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith
    omega

/-- **S3a-iii (unfold_strip).**  Unfolding `Γ_∞\PSL₂(ℤ)` against `fdo`: for `1`-periodic `f` integrable on the strip
`(0,1] × (0,∞)` w.r.t. `du dv/v²`, `∫_{fdo} Σ_{γ∈Γ_∞\Γ} f(γτ) dμ = ∫₀^∞∫₀^1 f(u,v) du dv/v²` (and the orbit sum is
integrable on `fdo`).  Proof: `HyperbolicQuotient.fdo_fundamental` and the decomposition of the strip (fundamental domain of
`Γ_∞`) into `Γ_∞`-translates of the images `γ·fdo`, `γ ∈ Γ_∞\Γ` (`PoincareUnfolding.integral_coset_unfold`). -/
theorem unfold_strip (f : ℝ → ℝ → ℂ) (hper : ∀ u v, f (u + 1) v = f u v)
    (hint : IntegrableOn (fun p : ℝ × ℝ => f p.1 p.2 / (p.2 : ℂ) ^ 2) (Ioc (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ))) :
    IntegrableOn (orbitSumInf (fun τ : ℍ => f τ.re τ.im)) ModularGroup.fdo ∧
      ∫ τ in ModularGroup.fdo, orbitSumInf (fun τ : ℍ => f τ.re τ.im) τ =
        ∫ v in Ioi (0 : ℝ), ∫ u in Ioc (0 : ℝ) 1, f u v / (v : ℂ) ^ 2 := by
  set F : ℍ → ℂ := fun τ => f τ.re τ.im with hFdef
  have hperZ : ∀ (n : ℤ) u v, f (u + n) v = f u v := by
    intro n u v
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, hper, ih]
    | pred k ih =>
      have := hper (u + ((-(k : ℤ) - 1 : ℤ) : ℝ)) v
      push_cast at this ih ⊢
      rw [← ih, ← this]; congr 1; ring
  have hinv : ∀ (h : infStab) (z : ℍ), F (h • z) = F z := by
    rintro ⟨h, hh⟩ z
    obtain ⟨n, hn⟩ := infTranslation_surjective ⟨h, hh⟩
    have e1 := infTranslation_re n z
    have e2 := infTranslation_im n z
    rw [hn] at e1 e2
    simp only [hFdef]
    change f (_ : ℍ).re (_ : ℍ).im = _
    rw [e1, e2, hperZ]
  -- integrability on the strip
  have hA : IntegrableOn (fun p : ℝ × ℝ => f p.1 p.2 / (p.2 : ℂ) ^ 2) (Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) := by
    unfold IntegrableOn at hint ⊢
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hint ⊢
    rwa [Measure.restrict_congr_set Ico_ae_eq_Ioc]
  have hcl : ∀ z : ℂ, 0 < z.im →
      PoincareUnfolding.complexLift F z = f z.re z.im / (z.im : ℂ) ^ 2 := by
    intro z hz
    simp only [PoincareUnfolding.complexLift, hFdef, UpperHalfPlane.ofComplex_apply_of_im_pos hz,
      UpperHalfPlane.re, UpperHalfPlane.im, Complex.real_smul]
    push_cast
    ring
  have hstrip : IntegrableOn F PoincareUnfolding.cuspStrip := by
    rw [PoincareUnfolding.hyperbolic_integrableOn_iff F _ PoincareUnfolding.measurableSet_cuspStrip,
      PoincareUnfolding.coe_cuspStrip]
    have h1 := (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
      Complex.measurableEquivRealProd.measurableEmbedding).mpr hA
    refine h1.congr_fun (fun z hz => ?_) (Complex.measurableEquivRealProd.measurable
      (measurableSet_Ico.prod measurableSet_Ioi))
    exact (hcl z hz.2).symm
  have hU := PoincareUnfolding.integral_coset_unfold (μ := volume) infStab
    ModularGroup.isOpen_fdo.measurableSet HyperbolicQuotient.fdo_fundamental
    HyperbolicQuotient.disjoint_fdo cuspStrip_fundamental_infStab hinv hstrip
  refine ⟨PoincareUnfolding.coset_periodization_integrable (μ := volume) infStab
    ModularGroup.isOpen_fdo.measurableSet HyperbolicQuotient.fdo_fundamental
    HyperbolicQuotient.disjoint_fdo cuspStrip_fundamental_infStab hinv hstrip, ?_⟩
  change ∫ z in ModularGroup.fdo, ∑' i : HyperbolicQuotient.EffectiveModular ⧸ infStab,
    F ((Quotient.out i)⁻¹ • z) = _
  rw [hU, PoincareUnfolding.cuspStrip_integral_coordinates F hstrip]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  rw [← integral_Ico_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Ico fun u _ => ?_
  exact hcl (⟨u, v⟩ : ℂ) hv

/-- **S3a-iv (zeroModeTerm_integrableOn).**  Each zero-mode summand is integrable on the strip with density `1/v²`:
`G = shintaniVecU` is polynomially bounded as `v → ∞` (`xi_polyBound`-type) and by `v^{-k}` as `v → 0` (modularity), the factor
`exp(−πn²y²/(4v))` kills any power at `v → 0` and `e(τ/n²)` has modulus `exp(−2πv/n²)` at `v → ∞`. -/
theorem zeroModeTerm_integrableOn {F : ℍ → ℂ} (hF : POS.IsRegTest q F) (y : ℝ) (hy : 0 < y) :
    ∀ n ∈ (4 * (q * q)).divisors, ∀ j : ZMod (period (q * q)),
      IntegrableOn (fun p : ℝ × ℝ => zeroModeTerm (q * q) (shintaniVecU false F) y n j p.1 p.2 / (p.2 : ℂ) ^ 2)
        (Ioc (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) :=
  DirichletWeylBound.POS.Unit.zeroModeTerm_integrableOn_of_regular hF.2.toRegularRep y hy

/-- **S3a (covariance_unfold).**  Weil covariance of the `(C,k)`-lattice and unfolding of `fdo` to the strip.
Assembled from S3a-i … S3a-iv (BLUEPRINT-POS-R7.md §1; POS-SHIM1 §1–§2). -/
theorem covariance_unfold {F : ℍ → ℂ} (hF : POS.IsRegTest q F) (y : ℝ) (hy : 0 < y) :
    (∀ n ∈ (4 * (q * q)).divisors, ∀ j : ZMod (period (q * q)),
      IntegrableOn (fun p : ℝ × ℝ => zeroModeTerm (q * q) (shintaniVecU false F) y n j p.1 p.2 / (p.2 : ℂ) ^ 2)
        (Ioc (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ))) ∧
    SmoothInfinityCoefficient.coefficient (MvecU (q := q) false F) 1 y =
      ∫ v in Ioi (0 : ℝ), ∫ u in Ioc (0 : ℝ) 1,
        zeroModeP (q * q) (shintaniVecU false F) y u v / (v : ℂ) ^ 2 := by
  have hterm := zeroModeTerm_integrableOn hF y hy
  refine ⟨hterm, ?_⟩
  obtain ⟨_, hfub⟩ := fubini_fdo hF y hy
  obtain ⟨hper, horb⟩ := pairingCoeff_eq_orbitSum hF y hy
  have hint : IntegrableOn (fun p : ℝ × ℝ =>
      zeroModeP (q * q) (shintaniVecU false F) y p.1 p.2 / (p.2 : ℂ) ^ 2) (Ioc (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) := by
    unfold zeroModeP
    simp only [Finset.sum_div]
    exact integrable_finset_sum _ fun n hn => integrable_finset_sum _ fun j _ => hterm n hn j
  obtain ⟨_, hunf⟩ := unfold_strip _ hper hint
  rw [hfub, setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet fun τ _ => horb τ, hunf]

/-- **S3 (shim1_unfolded).**  Even parity.  For a regular test function `F`, with `g = projectU θ*F`:
`ĉ₁(y) = (first Fourier coefficient of M_U F at height y) = 2y ∫₀^∞ shimWeight(y,v) · conj(Ξ(g, v)) dv`.
Proof: the `x`-frequency-1 part of `∫_{fdo} √v Σ_s Θ_s conj(g_s) dμ`; S1 + S2 for `Σ_{C=0}`; Weil covariance of the
`(C,k)`-lattice (`Σ_{(C,k)≠0} = Σ_n Σ_{γ ∈ Γ_∞\SL₂(ℤ)} Φ^{(0,n/2)}|γ`, Borcherds-type; uses
`TernaryThetaLift.pairing_S/T`) unfolds `fdo` to the strip `[0,1] × (0,∞)` (`−I` doubles); `u`-integration extracts
`conj(uCoeff (1/n²) g_{s(n,j)} v)`, and the substitution `v ↦ n²v` produces the weights `n⁻¹` and removes `n` from the
Gaussian (R7 §1: "the n-dependence cancels").  The heavy leaf (≈ 8–10 h); split further: covariance (S3a), strip
unfolding (S3b). -/
theorem shim1_unfolded {F : ℍ → ℂ} (hF : POS.IsRegTest q F) (y : ℝ) (hy : 0 < y) :
    SmoothInfinityCoefficient.coefficient (MvecU (q := q) false F) 1 y =
      (y : ℂ) * ∫ v in Ioi (0 : ℝ), (shimWeight y v : ℂ) *
        star (Xi (q * q) false (shintaniVecU false F) v) := by
  obtain ⟨hint, hcov⟩ := covariance_unfold hF y hy
  rw [hcov, strip_integral _ _ y hy hint]

/-- **S4a-leaf 1 (xi_ode).**  For a regular test function `F` with `Δ F = λ F`, the function `v ↦ Ξ(projectU θ*F, v)` is
`C²` on `(0,∞)` and solves the Whittaker ODE `whOp (λ/4) · = 0`.
Proof: (i) each component of `θ*F` is a weight-`1/2` `τ`-Laplacian eigenfunction, eigenvalue `λ/4`
(`weightedDelta (1/2) (θ*F_r) = (λ/4) θ*F_r`: `even_weightedDelta_lift` + the intertwining `Δ_z K = 4 Δ_τ K` + Green,
as `ActualThetaLiftEigen.eigen` for the projected lift); (ii) `projectU` is a constant-coefficient combination
(`shintaniVecU_eq_sum`); (iii) the `μ`-th `u`-Fourier coefficient `a_μ(v)` of an eigenfunction `G(τ+1) = e(μ) G(τ)` of
`weightLap (1/2)` solves `−v²a'' + (4π²μ²v² − 2π(1/2)μ v) a − (v/2) a' = (λ/4) a` (differentiate under `∫₀¹`, integrate by
parts in `u`; the `T`-covariance of the components `g_{s(n,j)}`, `Q = 1/n²`, kills the boundary terms);
(iv) the rescaling `v ↦ n²v` with `μ = 1/n²` turns every term of `Ξ` into a solution of the `μ = 1` equation. -/
theorem xi_ode (lam : ℝ) {F : ℍ → ℂ} (hF : POS.IsRegTest q F)
    (hΔ : CompactQuotientGreen.Delta F = (fun z => (lam : ℂ) * F z)) :
    ContDiffOn ℝ 2 (fun v => Xi (q * q) false (shintaniVecU false F) v) (Ioi 0) ∧
      ∀ v : ℝ, 0 < v →
        whOp ((lam : ℂ) / 4) (fun v => Xi (q * q) false (shintaniVecU false F) v) v = 0 := by
  have hsol : WhSol ((lam : ℂ) / 4) (fun v => Xi (q * q) false (shintaniVecU false F) v) := by
    unfold Xi
    refine WhSol.sum _ fun n hn => WhSol.const_mul _ (WhSol.sum _ fun j _ => WhSol.const_mul _ ?_)
    have hn' := Nat.mem_divisors.1 hn
    have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => by
      subst h; simp at hn'
    obtain ⟨hc, ho⟩ := uCoeff_ode lam hF hΔ (firstFamily (q * q) n j) (1 / (n : ℝ) ^ 2)
      (fun U => T_firstFamily (q * q) hn'.1 j U)
    exact WhSol.scale (by positivity) rfl hc ho
  exact hsol

/-- **S4a-leaf 2 (xi_polyBound).**  `Ξ(projectU θ*F, ·)` and its derivative are polynomially bounded at `∞`
(rapid decay of `θ*F`, `shintaniVecU_rapid`, and of its `v`-derivatives, e.g. via the ODE `xi_ode` and
the explicit `u`-integral formula). -/
theorem xi_polyBound {F : ℍ → ℂ} (hF : POS.IsRegTest q F) :
    ∃ (C : ℝ) (M : ℕ), ∀ v : ℝ, 1 ≤ v →
      ‖Xi (q * q) false (shintaniVecU false F) v‖ ≤ C * v ^ M ∧
      ‖deriv (fun v => Xi (q * q) false (shintaniVecU false F) v) v‖ ≤ C * v ^ M := by
  obtain ⟨C, hC⟩ := xi_bounded hF
  exact ⟨C, 0, fun v hv => by simpa using hC v hv⟩

/-- **S4a (xi_whittaker).**  For every regular test function with `Δ F = λ F`, `Ξ(projectU θ*F, ·) = c · Wh_λ` on `(0,∞)`:
both solve the Whittaker ODE (`xi_ode`, `Wh_ode`), `Ξ` is polynomially bounded (`xi_polyBound`) and `Wh` decays
exponentially (`Wh_decay`), so their Wronskian `√v (a W' − a' W)` is constant (`wronskian_const`) and tends to `0`;
hence the solutions are proportional (`ode_unique`, using `Wh > 0` at `∞`). -/
theorem xi_whittaker (lam : ℝ) (hlam : 0 < lam) {F : ℍ → ℂ} (hF : POS.IsRegTest q F)
    (hΔ : CompactQuotientGreen.Delta F = (fun z => (lam : ℂ) * F z)) :
    ∃ c : ℂ, ∀ v : ℝ, 0 < v → Xi (q * q) false (shintaniVecU false F) v = c * (Wh lam v : ℂ) := by
  obtain ⟨hc, ho⟩ := xi_ode lam hF hΔ
  obtain ⟨hWc, hWo⟩ := Wh_ode lam
  obtain ⟨C₁, M, hCM⟩ := xi_polyBound hF
  obtain ⟨C₂, hC₂⟩ := Wh_decay lam
  obtain ⟨V, hV⟩ := Wh_pos lam hlam
  exact ode_unique hc hWc ho hWo ⟨V, fun v hv => by exact_mod_cast (hV v hv).ne'⟩
    (tendsto_wronskian_zero hCM hC₂)

/-- **S4 (Whittaker data).**  `W = Wh_λ` (see `Whittaker.lean`) is positive for large `v` (S4c, `Wh_pos`), satisfies the
Mellin identity (S4b, `Wh_mellin`) and is proportional to `Ξ(projectU θ*F, ·)` (S4a, `xi_whittaker`). -/
theorem exists_whittaker (lam : ℝ) (hlam : 0 < lam) :
    ∃ W : ℝ → ℝ, (∃ V : ℝ, ∀ v : ℝ, V < v → 0 < W v) ∧
      (∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ y : ℝ, 0 < y →
        2 * (y : ℂ) * ∫ v in Ioi (0 : ℝ), ((shimWeight y v * W v : ℝ) : ℂ) =
          (κ₁ : ℂ) * OriginalPoincareBessel.profile (Complex.sqrt (1 / 4 - (lam : ℂ))) 1 y) ∧
      ∀ F : ℍ → ℂ, POS.IsRegTest q F → CompactQuotientGreen.Delta F = (fun z => (lam : ℂ) * F z) →
        ∃ c : ℂ, ∀ v : ℝ, 0 < v → Xi (q * q) false (shintaniVecU false F) v = c * (W v : ℂ) :=
  ⟨Wh lam, Wh_pos lam hlam, Wh_mellin lam hlam, fun _ hF hΔ => xi_whittaker lam hlam hF hΔ⟩

/-- Odd analogue of `zeroModeTerm_periodic`: each summand `zeroModeTermOdd` is `1`-periodic in `u` (for `n ∣ 4N`): the `T`-phase `e(1/n²)` of
`G (s(n,j))` is cancelled by the phase of `e(τ/n²)`; for `v ≤ 0` the factor `√v` vanishes. -/
theorem zeroModeTermOdd_periodic {F : ℍ → ℂ} {n : ℕ} (hn : n ∣ 4 * (q * q)) (j : ZMod (period (q * q)))
    (y u v : ℝ) :
    zeroModeTermOdd (q * q) (shintaniVecU true F) y n j (u + 1) v = zeroModeTermOdd (q * q) (shintaniVecU true F) y n j u v := by
  by_cases hv : 0 < v
  swap
  · have : Real.sqrt v = 0 := Real.sqrt_eq_zero_of_nonpos (not_lt.mp hv)
    simp [zeroModeTermOdd, this]
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => by
    subst h; have := NeZero.ne (q * q); simp_all
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  set τ : ℍ := ⟨⟨u, v⟩, hv⟩ with hτ
  have h1 : UpperHalfPlane.ofComplex (⟨u, v⟩ : ℂ) = τ := UpperHalfPlane.ofComplex_apply_of_im_pos hv
  have h2 : UpperHalfPlane.ofComplex (⟨u + 1, v⟩ : ℂ) = TernaryThetaCosetTranslation.translate τ := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hv]
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp [TernaryThetaCosetTranslation.translate, hτ]
  have hT := shintaniVecU_T (q := q) true F (firstFamily (q * q) n j) τ
  rw [T_firstFamily (q * q) hn] at hT
  have hex : Complex.exp (2 * Real.pi * Complex.I * (⟨u + 1, v⟩ : ℂ) / (n : ℂ) ^ 2) =
      Complex.exp (2 * Real.pi * Complex.I * (⟨u, v⟩ : ℂ) / (n : ℂ) ^ 2) *
        e (1 / (n : ℝ) ^ 2) := by
    rw [e, ← Complex.exp_add]
    congr 1
    have : (⟨u + 1, v⟩ : ℂ) = (⟨u, v⟩ : ℂ) + 1 := by apply Complex.ext <;> simp
    rw [this]; push_cast; field_simp
  have hnorm : star (e (1 / (n : ℝ) ^ 2)) * e (1 / (n : ℝ) ^ 2) = 1 := by
    rw [Complex.star_def, Complex.conj_mul', e, Complex.norm_exp_ofReal_mul_I]; simp
  simp only [zeroModeTermOdd, h1, h2, hT, hex, star_mul']
  linear_combination ((-Complex.I) * ((n * y ^ 2 / Real.sqrt v : ℝ) : ℂ) * star (shintaniVecU (q := q) true F (firstFamily (q * q) n j) τ) *
    e ((n : ℝ) * (j.val : ℝ) / (4 * (q * q : ℕ))) *
    Complex.exp (2 * Real.pi * Complex.I * (⟨u, v⟩ : ℂ) / (n : ℂ) ^ 2) *
    ((Real.exp (-Real.pi * (n : ℝ) ^ 2 * y ^ 2 / (4 * v)) : ℝ) : ℂ)) * hnorm

/-- **O1a-i (fubini_fdo_odd).**  Odd analogue of `fubini_fdo` (see there). -/
theorem fubini_fdo_odd {F : ℍ → ℂ} (hF : POS.IsRegTest q F) (y : ℝ) (hy : 0 < y) :
    IntegrableOn (pairingCoeffOdd (q * q) (shintaniVecU true F) y) ModularGroup.fdo ∧
      SmoothInfinityCoefficient.coefficient (MvecU (q := q) true F) 1 y =
        ∫ τ in ModularGroup.fdo, pairingCoeffOdd (q * q) (shintaniVecU true F) y τ := by
  set G := shintaniVecU (q := q) true F with hG
  set N := q * q with hN
  have hGc : ∀ r, Continuous (G r) := shintaniVecU_continuous true hF.2.toRegularRep
  have hGr : ∀ r, HalfPlaneRapidDecay.Rapid (G r) := shintaniVecU_rapid true hF.2.toRegularRep
  have hcurve : Continuous (fun x : ℝ => (⟨x, y⟩ : ℂ)) := by
    have : (fun x : ℝ => (⟨x, y⟩ : ℂ)) = fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I := by
      funext x; apply Complex.ext <;> simp
    rw [this]; fun_prop
  let φ : ℝ → ℍ := fun x => UpperHalfPlane.mk (⟨x, y⟩ : ℂ) hy
  have hφc : Continuous φ := UpperHalfPlane.isEmbedding_coe.continuous_iff.2 hcurve
  have hφ : ∀ x : ℝ, UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ) = φ x := fun x =>
    UpperHalfPlane.ofComplex_apply_of_im_pos hy
  have hKc : IsCompact (φ '' Set.Icc (0 : ℝ) 1) := isCompact_Icc.image hφc
  have hA := fun r => kernelJet_bound_compact true N r hKc (δ := 1 / 2) (by norm_num)
  choose A hA0 hAb using hA
  have hB := fun r => hGr r 1
  choose B hB0 hBb using hB
  -- the integrand
  let ev : Residues (width N) (period N) → ℝ → ℍ → ℂ := fun r x τ =>
    TernaryThetaAffineProjectedKernels.odd N r (φ x) τ
  have hevc : ∀ r, Continuous (fun p : ℝ × ℍ => ev r p.1 p.2) := fun r =>
    (TernaryThetaAffineProjectedDoubleIntegral.continuous_kernel true N r).comp
      (f := fun p : ℝ × ℍ => (φ p.1, p.2)) ((hφc.comp continuous_fst).prodMk continuous_snd)
  let H : ℝ × ℍ → ℂ := fun p => CuspFourierPhase.phase (-1) p.1 *
    ((AffineCompactAdjoint.oddWeight p.2 : ℂ) * ∑ r, star (G r p.2) * ev r p.1 p.2)
  have hHc : Continuous H := by
    refine (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp continuous_fst))).mul ?_
    refine (Complex.continuous_ofReal.comp (AffineCompactAdjoint.continuous_oddWeight.comp
      continuous_snd)).mul (continuous_finset_sum _ fun r _ => ?_)
    exact ((hGc r).comp continuous_snd).star.mul (hevc r)
  have hbound : ∀ p : ℝ × ℍ, p.1 ∈ Set.Ico (0 : ℝ) 1 → p.2 ∈ ModularGroup.fdo →
      ‖H p‖ ≤ ∑ r, A r * B r := by
    intro p hp1 hp2
    have hv := RapidPeterssonPairing.fdo_height hp2
    have hmem : φ p.1 ∈ φ '' Set.Icc (0 : ℝ) 1 := ⟨p.1, ⟨hp1.1, hp1.2.le⟩, rfl⟩
    have hrw : H p = CuspFourierPhase.phase (-1) p.1 * ∑ r,
        ((AffineCompactAdjoint.oddWeight p.2 : ℂ) * ev r p.1 p.2) * star (G r p.2) := by
      simp only [H]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [hrw, norm_mul, CuspFourierPhase.norm_phase, one_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    have hw := TernaryThetaAffineProjectedPairBounds.weighted_kernel true N r (φ p.1) p.2
    have hw' : ((AffineCompactAdjoint.oddWeight p.2 : ℝ) : ℂ) * ev r p.1 p.2 =
        (p.2.im : ℂ) * TernaryThetaAffineProjectedRegularity.kernelJet true N r (φ p.1) 0 0
          (p.2.re, p.2.im) := hw
    rw [norm_mul, hw', norm_mul, Complex.norm_real, Real.norm_of_nonneg p.2.im_pos.le, norm_star]
    have h1 := hAb r (φ p.1) hmem p.2 hv
    have h2 := hBb r p.2 hv
    simp only [pow_one] at h2
    calc p.2.im * _ * ‖G r p.2‖ = (‖TernaryThetaAffineProjectedRegularity.kernelJet true N r
          (φ p.1) 0 0 (p.2.re, p.2.im)‖) * (p.2.im * ‖G r p.2‖) := by ring
      _ ≤ A r * B r := mul_le_mul h1 h2 (by positivity) (hA0 r)
  haveI : IsFiniteMeasure (volume.restrict ModularGroup.fdo) :=
    ⟨by simpa using HyperbolicQuotient.volume_fdo_lt_top⟩
  have hint : Integrable H ((volume.restrict (Set.Ico (0 : ℝ) 1)).prod
      (volume.restrict ModularGroup.fdo)) := by
    rw [Measure.prod_restrict]
    refine Integrable.mono' (g := fun _ => ∑ r, A r * B r) ?_
      hHc.aestronglyMeasurable ?_
    · refine integrableOn_const ?_ (C := ∑ r, A r * B r)
      rw [Measure.prod_prod]
      exact (ENNReal.mul_lt_top (by simp) HyperbolicQuotient.volume_fdo_lt_top).ne
    · filter_upwards [ae_restrict_mem (measurableSet_Ico.prod
        ModularGroup.isOpen_fdo.measurableSet)] with p hp
      exact hbound p hp.1 hp.2
  have hpair : ∀ τ : ℍ, ∫ x in Set.Ico (0 : ℝ) 1, H (x, τ) =
      pairingCoeffOdd N G y τ := by
    intro τ
    have hr : ∀ r, IntegrableOn (fun x : ℝ => CuspFourierPhase.phase (-1) x * ev r x τ)
        (Set.Ico (0 : ℝ) 1) := fun r =>
      (Continuous.integrableOn_Icc (a := 0) (b := 1)
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        ((hevc r).comp (continuous_id.prodMk continuous_const)))).mono_set Set.Ico_subset_Icc_self
    have hH : ∀ x, H (x, τ) = ∑ r, ((AffineCompactAdjoint.oddWeight τ : ℂ) * star (G r τ)) *
        (CuspFourierPhase.phase (-1) x * ev r x τ) := by
      intro x
      simp only [H, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    simp_rw [hH]
    rw [integral_finset_sum _ fun r _ => (hr r).const_mul _]
    unfold pairingCoeffOdd UnitIntervalFourier.coeff
    simp only [hφ]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_const_mul, mul_assoc]
  have hpairF : (fun τ => ∫ x in Set.Ico (0 : ℝ) 1, H (x, τ)) = pairingCoeffOdd N G y :=
    funext hpair
  refine ⟨?_, ?_⟩
  · rw [← hpairF]
    exact hint.integral_prod_right
  · have hswap := integral_integral_swap (f := fun x τ => H (x, τ)) hint
    rw [← hpairF, ← hswap]
    unfold SmoothInfinityCoefficient.coefficient UnitIntervalFourier.coeff
    simp only [hφ]
    refine setIntegral_congr_fun measurableSet_Ico fun x _ => ?_
    simp only [MvecU, AffineVectorInverse.odd, H, ev]
    rw [integral_const_mul]

/-- **O1a-ii (pairingCoeffOdd_eq_orbitSum).**  Odd analogue of `pairingCoeff_eq_orbitSum`: the odd Poisson term carries
the extra factor `−i k y²/v`; the constant `c₀ > 0` is independent of `F` and `y`. -/
theorem pairingCoeffOdd_eq_orbitSum :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {F : ℍ → ℂ}, POS.IsRegTest q F → ∀ y : ℝ, 0 < y →
    (∀ u v : ℝ, zeroModePOdd (q * q) (shintaniVecU true F) y (u + 1) v =
      zeroModePOdd (q * q) (shintaniVecU true F) y u v) ∧
    ∀ τ : ℍ, pairingCoeffOdd (q * q) (shintaniVecU true F) y τ =
      (c₀ : ℂ) * orbitSumInf (fun τ' : ℍ => zeroModePOdd (q * q) (shintaniVecU true F) y τ'.re τ'.im) τ := by
  obtain ⟨c₀, hc₀, h⟩ := pairingCoeffOdd_orbit (q := q)
  refine ⟨c₀, hc₀, fun {F} hF y hy => ⟨fun u v => ?_, h hF y hy⟩⟩
  unfold zeroModePOdd
  refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun j _ => ?_
  exact zeroModeTermOdd_periodic (Nat.dvd_of_mem_divisors hn) j y u v

/-- **O1a-iv (zeroModeTermOdd_integrableOn).**  Odd analogue of `zeroModeTerm_integrableOn`. -/
theorem zeroModeTermOdd_integrableOn {F : ℍ → ℂ} (hF : POS.IsRegTest q F) (y : ℝ) (hy : 0 < y) :
    ∀ n ∈ (4 * (q * q)).divisors, ∀ j : ZMod (period (q * q)),
      IntegrableOn (fun p : ℝ × ℝ => zeroModeTermOdd (q * q) (shintaniVecU true F) y n j p.1 p.2 / (p.2 : ℂ) ^ 2)
        (Ioc (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) :=
  DirichletWeylBound.POS.Unit.zeroModeTermOdd_integrableOn_of_regular hF.2.toRegularRep y hy

/-- **O1a-leaf (covariance_unfold_odd).**  Odd analogue of `covariance_unfold` (S1, S2 and Weil covariance for the odd
kernel, R7 §4; POS-SHIM1 §11): there is a constant `c₀ > 0` (the unfolding factor `2` times the odd normalisation of
the Poisson term) such that for every regular test function `F`, with `g = projectU θ*F`, the odd `C = 0` summands
`zeroModeTermOdd` are integrable on the strip and the `x`-frequency-1 coefficient of `M_U F` at height `y` equals
`c₀ ∫₀^∞ ∫₀^1 P_odd(u+iv) du dv/v²`.  Proof: as for `covariance_unfold` with the odd theta kernel
(extra Poisson factor `−i k y²/v`, `k = ±n/2`, weight `v^{-1/2}`). -/
theorem covariance_unfold_odd :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {F : ℍ → ℂ}, POS.IsRegTest q F → ∀ y : ℝ, 0 < y →
    (∀ n ∈ (4 * (q * q)).divisors, ∀ j : ZMod (period (q * q)),
      IntegrableOn (fun p : ℝ × ℝ => zeroModeTermOdd (q * q) (shintaniVecU true F) y n j p.1 p.2 / (p.2 : ℂ) ^ 2)
        (Ioc (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ))) ∧
    SmoothInfinityCoefficient.coefficient (MvecU (q := q) true F) 1 y =
      (c₀ : ℂ) * ∫ v in Ioi (0 : ℝ), ∫ u in Ioc (0 : ℝ) 1,
        zeroModePOdd (q * q) (shintaniVecU true F) y u v / (v : ℂ) ^ 2 := by
  obtain ⟨c₀, hc₀, horbAll⟩ := pairingCoeffOdd_eq_orbitSum (q := q)
  refine ⟨c₀, hc₀, fun {F} hF y hy => ?_⟩
  have hterm := zeroModeTermOdd_integrableOn hF y hy
  refine ⟨hterm, ?_⟩
  obtain ⟨_, hfub⟩ := fubini_fdo_odd hF y hy
  obtain ⟨hper, horb⟩ := horbAll hF y hy
  have hint : IntegrableOn (fun p : ℝ × ℝ =>
      zeroModePOdd (q * q) (shintaniVecU true F) y p.1 p.2 / (p.2 : ℂ) ^ 2) (Ioc (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) := by
    unfold zeroModePOdd
    simp only [Finset.sum_div]
    exact integrable_finset_sum _ fun n hn => integrable_finset_sum _ fun j _ => hterm n hn j
  obtain ⟨_, hunf⟩ := unfold_strip _ hper hint
  rw [hfub, setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet fun τ _ => horb τ,
    integral_const_mul, hunf]

/-- **O1a (shim1_unfolded_odd).**  Odd parity of S3 (R7 §4; POS-SHIM1 §11).  The odd `C = 0` Poisson term carries the extra
factor `−i k y²/v` (`k = ±n/2`), so for a regular test function `F` there is a constant `c₀ > 0` (independent of `F`, `y`;
only its positivity is used) with
`ĉ₁(y) = −i · c₀ · y² ∫₀^∞ shimWeightOdd(y,v) · conj(Ξ_odd(g, v)) dv`, `g = projectU θ*F`.
Same proof as `shim1_unfolded` (S1, S2, covariance, unfolding) with the odd kernel; the `n`-weight is `n^{oddExp}`. -/
theorem shim1_unfolded_odd :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {F : ℍ → ℂ}, POS.IsRegTest q F → ∀ y : ℝ, 0 < y →
      SmoothInfinityCoefficient.coefficient (MvecU (q := q) true F) 1 y =
        -Complex.I * (c₀ : ℂ) * (y : ℂ) ^ 2 * ∫ v in Ioi (0 : ℝ), (shimWeightOdd y v : ℂ) *
          star (Xi (q * q) true (shintaniVecU true F) v) := by
  obtain ⟨c₀, hc₀, h⟩ := covariance_unfold_odd (q := q)
  refine ⟨c₀, hc₀, fun {F} hF y hy => ?_⟩
  obtain ⟨hint, hcov⟩ := h hF y hy
  rw [hcov, strip_integral_odd _ _ y hy hint]
  ring

/-- **O1b-leaf 1 (xi_ode_odd).**  For a regular test function `F` with `Δ F = λ F`, `v ↦ Ξ_odd(projectU θ*F, v)` is `C²`
on `(0,∞)` and solves the weight `-1/2` Whittaker ODE `whOpO (λ/4 + 1/2) · = 0`.
(The odd theta kernel has weight `(b⁺/2 + 0) − (b⁻/2 + 1) = 1 − 3/2 = −1/2` in `τ`, so `θ*F` is an eigenfunction of
the weight `−1/2` Laplacian with eigenvalue `λ/4 + 1/2`; the proof is that of `xi_ode`.) -/
theorem xi_ode_odd (lam : ℝ) {F : ℍ → ℂ} (hF : POS.IsRegTest q F)
    (hΔ : CompactQuotientGreen.Delta F = (fun z => (lam : ℂ) * F z)) :
    ContDiffOn ℝ 2 (fun v => Xi (q * q) true (shintaniVecU true F) v) (Ioi 0) ∧
      ∀ v : ℝ, 0 < v →
        whOpO ((lam : ℂ) / 4 + 1 / 2) (fun v => Xi (q * q) true (shintaniVecU true F) v) v = 0 := by
  have hsol : WhSolO ((lam : ℂ) / 4 + 1 / 2) (fun v => Xi (q * q) true (shintaniVecU true F) v) := by
    unfold Xi
    refine WhSolO.sum _ fun n hn => WhSolO.const_mul _ (WhSolO.sum _ fun j _ => WhSolO.const_mul _ ?_)
    have hn' := Nat.mem_divisors.1 hn
    have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => by
      subst h; simp at hn'
    obtain ⟨hc, ho⟩ := uCoeff_ode_odd lam hF hΔ (firstFamily (q * q) n j) (1 / (n : ℝ) ^ 2)
      (fun U => T_firstFamily (q * q) hn'.1 j U)
    exact WhSolO.scale (by positivity) rfl hc ho
  exact hsol

/-- **O1b-leaf 2 (xi_polyBound_odd).**  `Ξ_odd(projectU θ*F, ·)` and its derivative are polynomially bounded at `∞`. -/
theorem xi_polyBound_odd {F : ℍ → ℂ} (hF : POS.IsRegTest q F) :
    ∃ (C : ℝ) (M : ℕ), ∀ v : ℝ, 1 ≤ v →
      ‖Xi (q * q) true (shintaniVecU true F) v‖ ≤ C * v ^ M ∧
      ‖deriv (fun v => Xi (q * q) true (shintaniVecU true F) v) v‖ ≤ C * v ^ M := by
  obtain ⟨C, hC⟩ := xi_bounded_odd hF
  exact ⟨C, 0, fun v hv => by simpa using hC v hv⟩

/-- **O1b-leaf 3 (xi_whittaker_odd).**  `Ξ_odd(projectU θ*F, ·) = c · WhO_λ` on `(0,∞)`: Wronskian argument as in
`xi_whittaker`. -/
theorem xi_whittaker_odd (lam : ℝ) (hlam : 0 < lam) {F : ℍ → ℂ} (hF : POS.IsRegTest q F)
    (hΔ : CompactQuotientGreen.Delta F = (fun z => (lam : ℂ) * F z)) :
    ∃ c : ℂ, ∀ v : ℝ, 0 < v → Xi (q * q) true (shintaniVecU true F) v = c * (WhO lam v : ℂ) := by
  obtain ⟨hc, ho⟩ := xi_ode_odd lam hF hΔ
  obtain ⟨hWc, hWo⟩ := WhO_ode lam
  obtain ⟨C₁, M, hCM⟩ := xi_polyBound_odd hF
  obtain ⟨C₂, hC₂⟩ := WhO_decay lam
  obtain ⟨V, hV⟩ := WhO_pos lam hlam
  exact ode_uniqueO hc hWc ho hWo ⟨V, fun v hv => by exact_mod_cast (hV v hv).ne'⟩
    (tendsto_wronskian_zeroO hCM hC₂)

/-- **O1b (exists_whittaker_odd).**  Odd parity of S4 (weight `-1/2`, Whittaker `v^{1/4} W_{-1/4, ir/2}(4πv)`):
a real `W` positive for large `v`, with `y² ∫ shimWeightOdd(y,v) W(v) dv = κ₁ · profile(y)` (Mellin identity; `Γ(s/2+1/4±ν/2)`
form, `GammaPos.gammaPair_pos true`) and `Ξ_odd(projectU θ*F, ·) = c · W` for every regular eigenfunction `F`.
Here `W = WhO_λ` (`WhittakerOdd.lean`). -/
theorem exists_whittaker_odd (lam : ℝ) (hlam : 0 < lam) :
    ∃ W : ℝ → ℝ, (∃ V : ℝ, ∀ v : ℝ, V < v → 0 < W v) ∧
      (∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ y : ℝ, 0 < y →
        (y : ℂ) ^ 2 * ∫ v in Ioi (0 : ℝ), ((shimWeightOdd y v * W v : ℝ) : ℂ) =
          (κ₁ : ℂ) * OriginalPoincareBessel.profile (Complex.sqrt (1 / 4 - (lam : ℂ))) 1 y) ∧
      ∀ F : ℍ → ℂ, POS.IsRegTest q F → CompactQuotientGreen.Delta F = (fun z => (lam : ℂ) * F z) →
        ∃ c : ℂ, ∀ v : ℝ, 0 < v → Xi (q * q) true (shintaniVecU true F) v = c * (W v : ℂ) :=
  ⟨WhO lam, WhO_pos lam hlam, WhO_mellin lam hlam, fun _ hF hΔ => xi_whittaker_odd lam hlam hF hΔ⟩

/-- **O1 (shim1_vec_odd).**  The odd parity of `shim1_vec` (R7 §4; POS-SHIM1 §3 odd paragraph, §11): proved from
`shim1_unfolded_odd` and `exists_whittaker_odd` exactly as the even case; `oddExp = −2` is fixed in `Defs`, and the unit
`−i = parityUnit true`. -/
theorem shim1_vec_odd (lam : ℝ) (hlam : 0 < lam) :
    ∃ V : ℝ, ∀ v : ℝ, 0 < v → V < v → ∃ κ : ℝ, 0 < κ ∧
      ∀ F : ℍ → ℂ, POS.IsRegTest q F → CompactQuotientGreen.Delta F = (fun z => (lam : ℂ) * F z) →
        ∀ y : ℝ, 0 < y →
          SmoothInfinityCoefficient.coefficient (MvecU (q := q) true F) 1 y =
            POS.parityUnit true * (κ : ℂ) *
              OriginalPoincareBessel.profile (Complex.sqrt (1 / 4 - (lam : ℂ))) 1 y *
              star (Xi (q * q) true (shintaniVecU true F) v) := by
  obtain ⟨c₀, hc₀, hunf⟩ := shim1_unfolded_odd (q := q)
  obtain ⟨W, ⟨V, hV⟩, ⟨κ₁, hκ₁, hmel⟩, hxi⟩ := exists_whittaker_odd (q := q) lam hlam
  refine ⟨V, fun v hv hVv => ⟨c₀ * κ₁ / W v, div_pos (mul_pos hc₀ hκ₁) (hV v hVv), ?_⟩⟩
  intro F hF hΔ y hy
  obtain ⟨c, hc⟩ := hxi F hF hΔ
  rw [hunf hF y hy]
  have hint : ∫ w in Ioi (0 : ℝ), (shimWeightOdd y w : ℂ) * star (Xi (q * q) true (shintaniVecU true F) w) =
      star c * ∫ w in Ioi (0 : ℝ), ((shimWeightOdd y w * W w : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
    simp only [hc w hw, star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  have hWv : (W v : ℂ) ≠ 0 := by exact_mod_cast (hV v hVv).ne'
  rw [hc v hv, hint]
  have hm : -Complex.I * (c₀ : ℂ) * (y : ℂ) ^ 2 * (star c * ∫ w in Ioi (0 : ℝ), ((shimWeightOdd y w * W w : ℝ) : ℂ)) =
      -Complex.I * (c₀ : ℂ) * star c * ((y : ℂ) ^ 2 * ∫ w in Ioi (0 : ℝ), ((shimWeightOdd y w * W w : ℝ) : ℂ)) := by
    ring
  rw [hm, hmel y hy]
  simp only [POS.parityUnit, star_mul', Complex.star_def, Complex.conj_ofReal]
  push_cast
  field_simp

/-- **SHIM1-vec (S).**  For `F` a regular test function with `Δ F = λ F` and `v` large there is `κ > 0` (independent of `F`
and `y`) with  `ĉ₁(M_U F)(y) = parityUnit b · κ · profile(y) · conj(Ξ(projectU θ*F, v))`  for all `y > 0`
(R7 §1).  Even parity: from S3, S4a–c.  Odd parity: `shim1_vec_odd`. -/
theorem shim1_vec (b : Bool) (lam : ℝ) (hlam : 0 < lam) :
    ∃ V : ℝ, ∀ v : ℝ, 0 < v → V < v → ∃ κ : ℝ, 0 < κ ∧
      ∀ F : ℍ → ℂ, POS.IsRegTest q F → CompactQuotientGreen.Delta F = (fun z => (lam : ℂ) * F z) →
        ∀ y : ℝ, 0 < y →
          SmoothInfinityCoefficient.coefficient (MvecU (q := q) b F) 1 y =
            POS.parityUnit b * (κ : ℂ) *
              OriginalPoincareBessel.profile (Complex.sqrt (1 / 4 - (lam : ℂ))) 1 y *
              star (Xi (q * q) b (shintaniVecU b F) v) := by
  cases b
  · obtain ⟨W, ⟨V, hV⟩, ⟨κ₁, hκ₁, hmel⟩, hxi⟩ := exists_whittaker (q := q) lam hlam
    refine ⟨V, fun v hv hVv => ⟨κ₁ / (2 * W v), div_pos hκ₁ (mul_pos two_pos (hV v hVv)), ?_⟩⟩
    intro F hF hΔ y hy
    obtain ⟨c, hc⟩ := hxi F hF hΔ
    rw [shim1_unfolded hF y hy]
    have hint : ∫ w in Ioi (0 : ℝ), (shimWeight y w : ℂ) * star (Xi (q * q) false (shintaniVecU false F) w) =
        star c * ∫ w in Ioi (0 : ℝ), ((shimWeight y w * W w : ℝ) : ℂ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
      simp only [hc w hw, star_mul', Complex.star_def, Complex.conj_ofReal]
      push_cast
      ring
    have hWv : (W v : ℂ) ≠ 0 := by exact_mod_cast (hV v hVv).ne'
    rw [hc v hv, hint]
    have hm : (y : ℂ) * (star c * ∫ w in Ioi (0 : ℝ), ((shimWeight y w * W w : ℝ) : ℂ)) =
        star c * ((1 / 2 : ℂ) * (2 * (y : ℂ) * ∫ w in Ioi (0 : ℝ), ((shimWeight y w * W w : ℝ) : ℂ))) := by ring
    rw [hm, hmel y hy]
    simp only [POS.parityUnit, star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast
    field_simp
  · exact shim1_vec_odd lam hlam

end DirichletWeylBound.POS.Unit.Xi
