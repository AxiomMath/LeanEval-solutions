module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Operator
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedInverseConvergence
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.DomainOfSmooth
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.AeDomain
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.KernelZJet
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HorocycleCusp
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedContinuity
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteIndexDomainIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualThetaFiniteTransferL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.CutoffGreenLimit
public import LeanEval.DirichletWeyl.WeylBoundDraft.SubgroupCutoffGreen
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteTileDecayPairing
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.CutoffJet
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.ParamIntegralSmooth
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.ParamIntegralDeriv
public import LeanEval.DirichletWeyl.WeylBoundDraft.LaplacianProduct
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedInverseConvergence
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedLiftDifferential
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedKernelDifferential
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.GreenFdo
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.CuspSplit
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.CuspGradSplit
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.GradShape
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.MobiusKernelDeriv
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.TwistGradDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.DeltaCuspMean
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.ProjectedLiftExpDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.ProjectedZeroMode
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.ConstantTermODE

set_option maxSynthPendingDepth 3

/-!
# POS-EQUIV-Δ: the regular class, `Mop` on it, and Δ-commutation (refactor)

`Mop` is only defined on the regular class (`IsRegTest`: smooth test function + `RegularRep`); no
`L²`-boundedness or
density/transfer is used.  Δ-commutation is pointwise: `Δ Mvec F = Mvec ΔF` (`Delta_Mvec`) and, for
Δ-eigenvectors
of the regular class, `Mop_laplacian_eigen`.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup HyperbolicQuotient Set Filter
open EffectiveNebentypus AutomorphicLaplacian CompactQuotientL2 TernaryThetaPrincipalDomain
    CuspSplit
open scoped InnerProductSpace ContDiff MatrixGroups

variable {q : ℕ} [NeZero q]

/-- Hermitian symmetry of the finite vector Petersson pairing. -/
theorem pair_star {R : Type*} [Fintype R] (odd : Bool) (A B : R → ℍ → ℂ) :
    FiniteVectorPetersson.pair odd B A = star (FiniteVectorPetersson.pair odd A B) := by
  unfold FiniteVectorPetersson.pair
  rw [show star (∫ τ in ModularGroup.fdo, (RapidPeterssonPairing.weight odd τ : ℂ) * ∑ r, A r τ *
      star (B r τ)) =
    ∫ τ in ModularGroup.fdo, star ((RapidPeterssonPairing.weight odd τ : ℂ) * ∑ r, A r τ * star (B r
        τ)) from
    (integral_conj (𝕜 := ℂ)).symm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  simp only [star_mul', star_sum, star_star]
  rw [show star (RapidPeterssonPairing.weight odd τ : ℂ) = (RapidPeterssonPairing.weight odd τ : ℂ)
      from Complex.conj_ofReal _]
  congr 1
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

/-- The ported adjoint formula, for regular `F, G`: `⟨θ*F, θ*G⟩_pet = covdeg⁻¹ ∫_{domain} conj F ·
Mvec G`. -/
theorem pair_shintaniVec_eq (b : Bool) (F G : ℍ → ℂ) (hF : RegularRep q F) (hG : RegularRep q G) :
    FiniteVectorPetersson.pair b (shintaniVec (q := q) b F) (shintaniVec b G) =
      (coveringDegree (q*q) : ℂ)⁻¹ * ∫ z in domain (q*q), star (F z) * Mvec (q := q) b G z := by
  cases b
  · have hc := fun r => TernaryThetaAffineProjectedContinuity.even (q*q) G hG.continuous hG.decay r
    have hr := fun r => TernaryThetaAffineProjectedDecay.even_rapid (q*q) G hG.continuous hG.decay
      hG.integrable hG.mean r
    exact TernaryThetaAffineProjectedAdjoint.even_adjoint (q*q) F hF.continuous hF.decay
      (TernaryThetaAffineProjectedLifts.even (q*q) G) hc hr
  · have hc := fun r => TernaryThetaAffineProjectedContinuity.odd (q*q) G hG.continuous hG.decay r
    have hr := fun r => TernaryThetaAffineProjectedDecay.odd_rapid (q*q) G hG.continuous hG.decay
      hG.integrable hG.mean r
    exact TernaryThetaAffineProjectedAdjoint.odd_adjoint (q*q) F hF.continuous hF.decay
      (TernaryThetaAffineProjectedLifts.odd (q*q) G) hc hr

/-- **EQ-C (domain criterion).**  An `L²` class with a smooth test representative `F` lies in `dom
Δ`, and `Δ g` is
represented a.e. by the differential expression `Delta F` (same sign convention as
`AutomorphicLaplacianTests.test_apply_ae`).  Generalises `mem_domain_of_smooth_eigen`.
Proof: cutoff `c_Y F` are Poincaré tests; `Δ(c_Y F) → Delta F` in `L²` by the cusp decay; closedness
of `Δ`. -/
theorem mem_domain_of_testFun (g : DomainL2 (q*q)) (F : ℍ → ℂ)
    (hrep : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) g
        =ᵐ[volume.restrict (domain (q*q))] F) (hF : IsTestFun (q := q) F) :
    ∃ hd : g ∈ Domain (character (1 : DirichletCharacter ℂ (q*q)))
        (norm_character (1 : DirichletCharacter ℂ (q*q))),
      CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q))
          (laplacian (character (1 : DirichletCharacter ℂ (q*q)))
            (norm_character (1 : DirichletCharacter ℂ (q*q))) ⟨g, hd⟩ : DomainL2 (q*q))
        =ᵐ[volume.restrict (domain (q*q))] CompactQuotientGreen.Delta F := by
  have hsm : ContDiffOn ℝ ∞ (CompactQuotientGreen.coord F) CompactPoincareSeries.upper :=
    hF.1.of_le le_rfl
  have hsm2 : ContDiffOn ℝ 2 (CompactQuotientGreen.coord F) CompactPoincareSeries.upper :=
    hsm.of_le (by simp)
  have hinv : ∀ γ : CongruenceSubgroup.Gamma0 (q*q), ∀ z, F (γ.val • z) = F z :=
    fun γ z => hF.gamma0_inv γ.val γ.property z
  have hrepglob : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) g =ᵐ[volume] F :=
    ae_eq_of_ae_principal (representative_gamma0_invariant g) hinv hrep
  have hgF : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) g
      =ᵐ[volume.restrict (gamma0Domain (q*q))] F := ae_restrict_of_ae hrepglob
  have hgF' : g =ᵐ[volume.restrict (gamma0Domain (q*q))] F :=
    (CuspidalZeroMode.representative_ae_domain (1 : DirichletCharacter ℂ (q*q)) g).symm.trans hgF
  obtain ⟨hd, h⟩ := mem_domain_of_smooth_decay g F hgF' hsm hF.2.1 hF.2.2.1 hF.2.2.2.2 hF.2.2.2.1
  refine ⟨hd, ?_⟩
  set L := CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q))
    (laplacian (character (1 : DirichletCharacter ℂ (q*q)))
      (norm_character (1 : DirichletCharacter ℂ (q*q))) ⟨g, hd⟩ : DomainL2 (q*q)) with hL
  have hΔinv : ∀ γ : effectiveGamma0 (q*q), ∀ z, CompactQuotientGreen.Delta F (γ • z) =
      (character (1 : DirichletCharacter ℂ (q*q)) γ) * CompactQuotientGreen.Delta F z := by
    intro γ z
    rw [CompactQuotientGreen.Delta_automorphic (q*q) hsm2 hF.2.1 γ z]
    obtain ⟨a, rfl⟩ := gamma0Projection_surjective (q*q) γ
    rw [character_projection, ClassicalTwistCuspMeans.trivial_nebentypus, one_mul]
  have hLaut := CuspidalZeroMode.representative_automorphic (1 : DirichletCharacter ℂ (q*q))
    (laplacian (character (1 : DirichletCharacter ℂ (q*q)))
      (norm_character (1 : DirichletCharacter ℂ (q*q))) ⟨g, hd⟩ : DomainL2 (q*q))
  have hglob : L =ᵐ[volume] CompactQuotientGreen.Delta F :=
    (EquivariantDomainL2.ae_domain_iff _ hLaut hΔinv).mp
      ((CuspidalZeroMode.representative_ae_domain _ _).trans h)
  exact ae_restrict_of_ae hglob

/-- **EQ-C′ (cuspidality from decay, for eigenfunctions).**  A class with a smooth `Γ₀`-invariant
representative
`F` which is a Laplace eigenfunction (`Delta F = lam F` pointwise) and decays at every cusp is
cuspidal: at each cusp
the horocycle mean `a(y)` solves the Euler ODE `y² a'' = (Delta sign convention) lam · a`, so
`a(y) = c₁ y^s + c₂ y^{1-s}` (or `c₁ y^{1/2} + c₂ y^{1/2} log y`), and exponential decay forces `c₁
= c₂ = 0`.
(Without the eigen hypothesis the statement is false: incomplete Poincaré series.) -/
theorem mem_cusp_of_decay (g : DomainL2 (q*q)) (F : ℍ → ℂ)
    (hrep : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) g
        =ᵐ[volume.restrict (domain (q*q))] F)
    (hc : Continuous F) (hinv : ∀ (γ : effectiveGamma0 (q*q)) (z : ℍ), F (γ • z) = F z)
    (hdec : TernaryThetaDomainPairing.AllCuspDecay F)
    (hsm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (CompactQuotientGreen.coord F)
        CompactPoincareSeries.upper)
    (lam : ℂ) (heig : ∀ z, CompactQuotientGreen.Delta F z = lam * F z) :
    g ∈ CuspidalZeroModeClosed.closedSubmodule (1 : DirichletCharacter ℂ (q*q)) := by
  have hinv' : ∀ γ : CongruenceSubgroup.Gamma0 (q*q), ∀ z, F (γ • z) = F z := fun γ z => by
    rw [← gamma0Projection_smul]; exact hinv _ z
  have hrepglob : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) g =ᵐ[volume] F :=
    ae_eq_of_ae_principal (representative_gamma0_invariant g) hinv' hrep
  rw [CuspidalZeroModeClosed.mem_closed_iff]
  exact (CuspidalZeroMode.aeZeroMode_congr _ (CuspidalZeroMode.measurable_representative _ g)
    hc.measurable hrepglob).mpr (aeZeroMode_of_eigen_decay (q*q) hsm hinv' hdec heig)

/-- `Mvec` only depends on the a.e.-class of `F` on the principal domain (it is an integral over
`domain (q*q)`). -/
theorem Mvec_congr_ae_restrict (b : Bool) {F G : ℍ → ℂ}
    (h : F =ᵐ[volume.restrict (domain (q*q))] G) : Mvec (q := q) b F = Mvec (q := q) b G :=
  Mvec_congr_ae_domain b h

/-- `Mvec b F` is `Γ₀(q²)`-invariant in the form required by `IsTestFun`. -/
theorem Mvec_equivariant_testFun (b : Bool) (F : ℍ → ℂ) (γ : effectiveGamma0 (q*q)) (z : ℍ) :
    Mvec (q := q) b F (γ • z) = Mvec (q := q) b F z := by
  rw [Mvec_equivariant]
  obtain ⟨a, rfl⟩ := gamma0Projection_surjective (q*q) γ
  rw [character_projection, ClassicalTwistCuspMeans.trivial_nebentypus, one_mul]

/-- Petersson weight of the target integral for parity `b` (`√v` resp. `1/√v`). -/
def wB (b : Bool) (τ : ℍ) : ℝ := if b then AffineCompactAdjoint.oddWeight τ else
    AffineCompactAdjoint.evenWeight τ

/-- `Mvec` as an `fdo`-integral against the parity-`b` projected kernel. -/
theorem Mvec_eq_integral (b : Bool) (F : ℍ → ℂ) (z : ℍ) :
    Mvec (q := q) b F z = ∫ τ in ModularGroup.fdo, (wB b τ : ℂ) *
      ∑ r, star (shintaniVec (q := q) b F r τ) *
        TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ := by
  cases b <;> rfl

/-- **Uniform `z`-jet bounds for the projected kernel** (leaf, sub-lemma).  For every `k` and
compact
`K ⊆ ℍ` (in `ℂ`-coordinates), the `k`-th real derivative in `z` of the projected theta kernel is
bounded on `K`
by a power of `Im τ`, uniformly for `Im τ ≥ 1/2`.  (Termwise: the `z`-derivatives of a Gaussian
summand are
polynomial in the summation vector times the summand, dominated as in
`TernaryThetaHalfJetEnvelope.sumJet_bound`.) -/
theorem kernel_zjet_bound (b : Bool) (r : VecIndex q) (k : ℕ) {K : Set ℂ} (hK : IsCompact K)
    (hKs : K ⊆ CompactPoincareSeries.upper) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ τ : ℍ, 1/2 ≤ τ.im → ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k (CompactQuotientGreen.coord
        (fun p => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r p τ)) z‖ ≤ C * τ.im
            ^ m := by
  obtain ⟨C, hC, h⟩ := KernelZJet.kernel_zjet_bound_gen b (q*q) r k hK hKs
  exact ⟨C, hC, k+2, h⟩

/-- Smoothness in `z` of an `fdo`-integral against the projected kernel, for a continuous rapidly
decaying
coefficient. -/
theorem contDiffOn_kernel_integral (b : Bool) (r : VecIndex q) (c : ℍ → ℂ) (hc : Continuous c)
    (hrap : ∀ m : ℕ, ∃ C : ℝ, ∀ τ : ℍ, 1/2 ≤ τ.im → τ.im ^ m * ‖c τ‖ ≤ C) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℂ => ∫ τ in ModularGroup.fdo, c τ *
      CompactQuotientGreen.coord (fun p => TernaryThetaAffineProjectedKernelDifferential.kernel b
          (q*q) r p τ) x)
      CompactPoincareSeries.upper := by
  have hup : IsOpen CompactPoincareSeries.upper := isOpen_lt continuous_const Complex.continuous_im
  have hall : ContDiffOn ℝ ∞ (fun x : ℂ => ∫ τ in ModularGroup.fdo, c τ *
      CompactQuotientGreen.coord (fun p => TernaryThetaAffineProjectedKernelDifferential.kernel b
          (q*q) r p τ) x)
      CompactPoincareSeries.upper := by
    refine contDiffOn_infty.2 fun n => ?_
    refine contDiffOn_integral_of_bound (μ := MeasureTheory.volume.restrict ModularGroup.fdo) hup n
        ℂ _ ?_ ?_ ?_
    · intro x hx
      refine Continuous.aestronglyMeasurable (hc.mul ?_)
      exact (TernaryThetaAffineProjectedDoubleIntegral.continuous_kernel b (q*q) r).comp
        (f := fun τ : ℍ => (UpperHalfPlane.ofComplex x, τ)) (continuous_const.prodMk continuous_id)
    · refine Filter.Eventually.of_forall fun τ => ?_
      have := (TernaryThetaAffineProjectedKernelDifferential.smooth b (q*q) r τ).const_smul (c τ)
      exact (this.of_le (by exact_mod_cast le_top))
    · intro x₀ hx₀
      obtain ⟨ε0, hε0, hball⟩ := Metric.isOpen_iff.1 hup x₀ hx₀
      refine ⟨ε0/2, by positivity, (Metric.ball_subset_ball (by linarith)).trans hball, fun k hk =>
                        ?_⟩
      have hKc : IsCompact (Metric.closedBall x₀ (ε0/2)) := isCompact_closedBall _ _
      have hKs : Metric.closedBall x₀ (ε0/2) ⊆ CompactPoincareSeries.upper :=
        (Metric.closedBall_subset_ball (by linarith)).trans hball
      obtain ⟨C, hC, m, hm⟩ := kernel_zjet_bound b r k hKc hKs
      obtain ⟨C', hC'⟩ := hrap m
      refine ⟨fun _ => C * C', MeasureTheory.integrableOn_const
        HyperbolicQuotient.volume_fdo_lt_top.ne, ?_⟩
      filter_upwards [MeasureTheory.ae_restrict_mem ModularGroup.isOpen_fdo.measurableSet] with τ hτ
          x hx
      have hy := RapidPeterssonPairing.fdo_height hτ
      have hxs : x ∈ CompactPoincareSeries.upper := hball (Metric.ball_subset_ball (by linarith) hx)
      have hcd : ContDiffAt ℝ k (CompactQuotientGreen.coord
          (fun p => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r p τ)) x :=
        ((TernaryThetaAffineProjectedKernelDifferential.smooth b (q*q) r τ).contDiffAt
          (hup.mem_nhds hxs)).of_le (by exact_mod_cast le_top)
      have hxK : x ∈ Metric.closedBall x₀ (ε0/2) := Metric.ball_subset_closedBall hx
      have h1 := hm τ hy x hxK
      have h2 := hC' τ hy
      change ‖iteratedFDeriv ℝ k (fun x => c τ • CompactQuotientGreen.coord
        (fun p => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r p τ) x) x‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply' hcd, norm_smul]
      calc ‖c τ‖ * ‖iteratedFDeriv ℝ k (CompactQuotientGreen.coord
            (fun p => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r p τ)) x‖
          ≤ ‖c τ‖ * (C * τ.im ^ m) := by gcongr
        _ = C * (τ.im ^ m * ‖c τ‖) := by ring
        _ ≤ C * C' := by gcongr
  exact hall

/-- **EQ-D2a (smoothness), vector form.**  For any continuous, rapidly decaying vector `G` the
parity-`b` vector
operator `z ↦ ∫_{fdo} ω_b(τ) Σ_r conj(G_r τ) Θ_r(z,τ)` is smooth (differentiation under the
`τ`-integral). -/
theorem vecOp_contDiff (b : Bool) (G : VecIndex q → ℍ → ℂ) (hGc : ∀ r, Continuous (G r))
    (hGr : ∀ r, HalfPlaneRapidDecay.Rapid (G r)) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (CompactQuotientGreen.coord (fun z => ∫ τ in
        ModularGroup.fdo,
      (wB b τ : ℂ) * ∑ r, star (G r τ) * TernaryThetaAffineProjectedKernelDifferential.kernel b
          (q*q) r z τ))
      CompactPoincareSeries.upper := by
  set c : VecIndex q → ℍ → ℂ := fun r τ => (wB b τ : ℂ) * star (G r τ) with hc
  have hw : ∀ τ : ℍ, 1/2 ≤ τ.im → 0 ≤ wB b τ ∧ wB b τ ≤ 2 + τ.im := by
    intro τ hτ
    have hs := Real.sqrt_pos.mpr τ.im_pos
    have hsq := Real.sq_sqrt τ.im_pos.le
    have h2 : (1/2:ℝ) ≤ Real.sqrt τ.im := by nlinarith
    cases b
    · simp only [wB, AffineCompactAdjoint.evenWeight, Bool.false_eq_true, if_false]
      exact ⟨hs.le, by nlinarith⟩
    · simp only [wB, AffineCompactAdjoint.oddWeight, if_true]
      refine ⟨(inv_pos.2 hs).le, ?_⟩
      have : (Real.sqrt τ.im)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ hs (by norm_num)]; linarith
      linarith [τ.im_pos]
  have hcont : ∀ r, Continuous (c r) := by
    intro r
    have hw : Continuous (fun τ : ℍ => (wB b τ : ℂ)) := by
      refine Complex.continuous_ofReal.comp ?_
      cases b
      · exact AffineCompactAdjoint.continuous_evenWeight
      · exact AffineCompactAdjoint.continuous_oddWeight
    exact hw.mul (hGc r).star
  have hrap : ∀ r, ∀ m : ℕ, ∃ C : ℝ, ∀ τ : ℍ, 1/2 ≤ τ.im → τ.im ^ m * ‖c r τ‖ ≤ C := by
    intro r m
    obtain ⟨C1, hC1, h1⟩ := hGr r m
    obtain ⟨C2, hC2, h2⟩ := hGr r (m+1)
    refine ⟨2 * C1 + C2, fun τ hτ => ?_⟩
    obtain ⟨hw0, hw1⟩ := hw τ hτ
    have e : ‖c r τ‖ = wB b τ * ‖G r τ‖ := by
      simp [hc, norm_mul, Complex.norm_real, abs_of_nonneg hw0]
    rw [e]
    have a1 := h1 τ hτ
    have a2 := h2 τ hτ
    have hy := τ.im_pos
    calc τ.im ^ m * (wB b τ * ‖G r τ‖)
        ≤ τ.im ^ m * ((2 + τ.im) * ‖G r τ‖) := by gcongr
      _ = 2 * (τ.im ^ m * ‖G r τ‖) + τ.im ^ (m+1) * ‖G r τ‖ := by ring
      _ ≤ 2 * C1 + C2 := by linarith
  have hint : ∀ z : ℍ, ∀ r, MeasureTheory.IntegrableOn (fun τ => c r τ *
      TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ) ModularGroup.fdo := by
    intro z r
    have := TernaryThetaAffineProjectedInverseConvergence.component_integrable b (q*q) r _ (hGc r)
        (hGr r) z
    exact this
  have heq : CompactQuotientGreen.coord (fun z => ∫ τ in ModularGroup.fdo,
      (wB b τ : ℂ) * ∑ r, star (G r τ) * TernaryThetaAffineProjectedKernelDifferential.kernel b
          (q*q) r z τ) = fun x : ℂ => ∑ r : VecIndex q,
      ∫ τ in ModularGroup.fdo, c r τ * CompactQuotientGreen.coord
        (fun p => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r p τ) x := by
    funext x
    unfold CompactQuotientGreen.coord
    rw [← MeasureTheory.integral_finset_sum _ (fun r _ => hint _ r)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    simp only [hc, Finset.mul_sum, mul_assoc]
  rw [heq]
  exact ContDiffOn.sum fun r _ => contDiffOn_kernel_integral b r (c r) (hcont r) (hrap r)

/-- **EQ-D2a (smoothness).**  `Mvec b F` is smooth for a regular test function `F`. -/
theorem Mvec_contDiff (b : Bool) {F : ℍ → ℂ} (hF : IsRegTest q F) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (CompactQuotientGreen.coord (Mvec (q := q) b F))
        CompactPoincareSeries.upper := by
  have hR := hF.2
  have hGc : ∀ r, Continuous (shintaniVec (q := q) b F r) := by
    intro r; cases b
    · exact TernaryThetaAffineProjectedContinuity.even (q*q) F hR.continuous hR.decay r
    · exact TernaryThetaAffineProjectedContinuity.odd (q*q) F hR.continuous hR.decay r
  have hGr : ∀ r, HalfPlaneRapidDecay.Rapid (shintaniVec (q := q) b F r) := by
    intro r; cases b
    · exact TernaryThetaAffineProjectedDecay.even_rapid (q*q) F hR.continuous hR.decay hR.integrable
        hR.mean r
    · exact TernaryThetaAffineProjectedDecay.odd_rapid (q*q) F hR.continuous hR.decay hR.integrable
        hR.mean r
  have := vecOp_contDiff b (shintaniVec (q := q) b F) hGc hGr
  rwa [show (fun z => ∫ τ in ModularGroup.fdo, (wB b τ : ℂ) * ∑ r, star (shintaniVec (q := q) b F r
      τ) *
      TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ) = Mvec (q := q) b F from
    funext fun z => (Mvec_eq_integral b F z).symm] at this

/-- The Petersson weight `ω_b(τ)` of parity `b`. -/
def wtB (b : Bool) (τ : ℍ) : ℝ :=
  match b with
  | false => AffineCompactAdjoint.evenWeight τ
  | true => AffineCompactAdjoint.oddWeight τ

theorem Mvec_eq_integral_B (b : Bool) (F : ℍ → ℂ) (z : ℍ) :
    Mvec (q := q) b F z = ∫ τ in ModularGroup.fdo, (wtB b τ : ℂ) * ∑ r : VecIndex q, star
        (shintaniVec b F r τ) * kernelB b r z τ := by
  cases b <;> rfl

theorem wtB_le (b : Bool) {τ : ℍ} (hτ : 1/2 ≤ τ.im) : wtB b τ ≤ 2 * (1 + τ.im) := by
  have hs : Real.sqrt τ.im ≤ 1 + τ.im := by
    have := Real.sqrt_le_sqrt (show τ.im ≤ (1 + τ.im)^2 by nlinarith)
    rw [Real.sqrt_sq (by linarith)] at this
    exact this
  cases b
  · simp only [wtB, AffineCompactAdjoint.evenWeight]; linarith
  · simp only [wtB, AffineCompactAdjoint.oddWeight]
    have h2 : 1 ≤ Real.sqrt τ.im * Real.sqrt 2 := by
      rw [← Real.sqrt_mul (by linarith)]
      exact Real.one_le_sqrt.mpr (by linarith)
    have hp : 0 < Real.sqrt τ.im := Real.sqrt_pos.mpr τ.im_pos
    have : (Real.sqrt τ.im)⁻¹ ≤ Real.sqrt 2 := by
      rw [inv_le_comm₀ hp (Real.sqrt_pos.mpr (by norm_num))]
      have : (Real.sqrt 2)⁻¹ * 1 ≤ (Real.sqrt 2)⁻¹ * (Real.sqrt τ.im * Real.sqrt 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h22 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      calc (Real.sqrt 2)⁻¹ = (Real.sqrt 2)⁻¹ * 1 := by simp
        _ ≤ _ := this
        _ = Real.sqrt τ.im := by field_simp
    have h2' : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith [τ.im_pos]

/-- Data of a cusp split of the theta kernel at the cusp `σ∞`: `Θ_r(σ z, τ) = K₀ᵃ_r(τ) + (Im z)
K₀ᵇ_r(τ) + R`
with `R ≪ (Im τ)^k e^{-c Im z}` for `τ ∈ fdo`, `Im τ ≤ Im z`, plus the polynomial majorant
`|Θ_r(σ z, τ)| ≤ C (Im z · Im τ)^k` in the region `Im τ > Im z`. (For `b = false` the isotropic-line
part of the
lattice sum is a genuine Poisson main term `≈ Im z · B_r(τ)`, so a `z`-independent `K₀` does not
exist.) -/
def IsCuspSplit {q : ℕ} [NeZero q] (b : Bool) (σ : SL(2,ℤ)) (K0a K0b : VecIndex q → ℍ → ℂ)
    (C c Y : ℝ) (k : ℕ) : Prop :=
  0 ≤ C ∧ 0 < c ∧ (∀ r, Continuous (K0a r)) ∧ (∀ r, Continuous (K0b r)) ∧
  (∀ r, ∀ τ ∈ ModularGroup.fdo, ‖K0a r τ‖ ≤ C * τ.im ^ k) ∧
  (∀ r, ∀ τ ∈ ModularGroup.fdo, ‖K0b r τ‖ ≤ C * τ.im ^ k) ∧
  (∀ z : ℍ, Y ≤ z.im → ∀ r : VecIndex q, ∀ τ ∈ ModularGroup.fdo, τ.im ≤ z.im →
    ‖kernelB b r (σ • z) τ - K0a r τ - (z.im : ℂ) * K0b r τ‖ ≤ C * τ.im ^ k * Real.exp (-c * z.im))
        ∧
  (∀ z : ℍ, Y ≤ z.im → ∀ r : VecIndex q, ∀ τ ∈ ModularGroup.fdo, z.im < τ.im →
    ‖kernelB b r (σ • z) τ‖ ≤ C * (z.im * τ.im) ^ k)

/-- **EQ-D2b, leaf A (REDESIGNED; the old `z`-independent `kernel_cusp_split` was false for `b =
false`).**
At every cusp `σ∞` the theta kernel admits a cusp split `IsCuspSplit` (Poisson summation in the
isotropic
direction with the case split `Im τ ≤ Im z` / `Im τ > Im z`; for `Im τ > Im z` only the crude
polynomial bound). -/
theorem kernel_cusp_split {q : ℕ} [NeZero q] (b : Bool) (σ : SL(2,ℤ)) :
    ∃ K0a K0b : VecIndex q → ℍ → ℂ, ∃ C c Y : ℝ, ∃ k : ℕ, IsCuspSplit b σ K0a K0b C c Y k := by
  choose Ka Kb C c Y h using fun r : VecIndex q => CuspSplit.kernelB_hasSplit b r σ
  have hC : ∀ r, 0 ≤ C r := fun r => (h r).1
  have hc : ∀ r, 0 < c r := fun r => (h r).2.1
  have hC' : 0 ≤ ∑ r, C r := Finset.sum_nonneg fun r _ => hC r
  have hS : 0 < (∑ r, (c r)⁻¹) + 1 := by
    have : 0 ≤ ∑ r, (c r)⁻¹ := Finset.sum_nonneg fun r _ => (inv_pos.2 (hc r)).le
    linarith
  have hle : ∀ r, C r ≤ ∑ r, C r := fun r =>
    Finset.single_le_sum (f := C) (fun r _ => hC r) (Finset.mem_univ r)
  have hcle : ∀ r, ((∑ r, (c r)⁻¹) + 1)⁻¹ ≤ c r := fun r => by
    rw [inv_le_comm₀ hS (hc r)]
    have := Finset.single_le_sum (f := fun r => (c r)⁻¹) (fun r _ => (inv_pos.2 (hc r)).le)
      (Finset.mem_univ r)
    linarith
  have hYle : ∀ r, Y r ≤ ∑ r, |Y r| := fun r =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun r => |Y r|) (fun r _ => abs_nonneg _)
      (Finset.mem_univ r))
  have hm := fun r => (h r).mono (hle r) (inv_pos.2 hS) (hcle r) (hYle r)
  exact ⟨Ka, Kb, ∑ r, C r, ((∑ r, (c r)⁻¹) + 1)⁻¹, ∑ r, |Y r|, 2, hC', inv_pos.2 hS,
    fun r => (hm r).2.2.1, fun r => (hm r).2.2.2.1,
    fun r => (hm r).2.2.2.2.1, fun r => (hm r).2.2.2.2.2.1,
    fun z hz r τ hτ hle' => (hm r).2.2.2.2.2.2.1 z hz τ hτ hle',
    fun z hz r τ hτ hlt => (hm r).2.2.2.2.2.2.2 z hz τ hτ hlt⟩

theorem shintaniVec_rapid (b : Bool) {G : ℍ → ℂ} (hG : RegularRep q G) (r : VecIndex q) :
    HalfPlaneRapidDecay.Rapid (shintaniVec b G r) := by
  cases b
  · exact TernaryThetaAffineProjectedDecay.even_rapid (q*q) G hG.continuous hG.decay hG.integrable
      hG.mean r
  · exact TernaryThetaAffineProjectedDecay.odd_rapid (q*q) G hG.continuous hG.decay hG.integrable
      hG.mean r

theorem shintaniVec_continuous (b : Bool) {G : ℍ → ℂ} (hG : RegularRep q G) (r : VecIndex q) :
    Continuous (shintaniVec b G r) := by
  cases b
  · exact TernaryThetaAffineProjectedContinuity.even (q*q) G hG.continuous hG.decay r
  · exact TernaryThetaAffineProjectedContinuity.odd (q*q) G hG.continuous hG.decay r

theorem wtB_eq_weight (b : Bool) : wtB b = RapidPeterssonPairing.weight b := by
  cases b <;> rfl

theorem continuous_wtB (b : Bool) : Continuous (wtB b) := by
  rw [wtB_eq_weight]; exact RapidPeterssonPairing.continuous_weight b

/-- Elementary uniqueness: an affine function of `y` that is `O(e^{-cy})` for large `y` vanishes. -/
theorem affine_exp_small_zero {a d : ℂ} {A A' c c' M : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A') (hc : 0 < c)
    (hc' : 0 < c')
    (h : ∀ y : ℝ, M ≤ y → ‖a + (y : ℂ) * d‖ ≤ A * Real.exp (-c * y) + A' * Real.exp (-c' * y)) :
    a = 0 ∧ d = 0 := by
  have hd : d = 0 := by
    by_contra hd
    have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
    set y : ℝ := max M ((‖a‖ + A + A') / ‖d‖ + 1) with hy
    have hyM : M ≤ y := le_max_left _ _
    have hy1 : (‖a‖ + A + A') / ‖d‖ + 1 ≤ y := le_max_right _ _
    have hy0 : 0 ≤ y := by
      have : 0 ≤ (‖a‖ + A + A') / ‖d‖ := by positivity
      linarith
    have h1 := h y hyM
    have e1 : Real.exp (-c * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have e2 : Real.exp (-c' * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : y * ‖d‖ ≤ ‖a‖ + A + A' := by
      have : ‖(y : ℂ) * d‖ ≤ ‖a + (y : ℂ) * d‖ + ‖a‖ := by
        calc ‖(y : ℂ) * d‖ = ‖(a + (y : ℂ) * d) - a‖ := by ring_nf
          _ ≤ _ := norm_sub_le _ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy0] at this
      nlinarith [mul_le_of_le_one_right hA e1, mul_le_of_le_one_right hA' e2]
    have h3 : ((‖a‖ + A + A') / ‖d‖ + 1) * ‖d‖ ≤ y * ‖d‖ := mul_le_mul_of_nonneg_right hy1 hdpos.le
    rw [add_mul, div_mul_cancel₀ _ hdpos.ne'] at h3
    linarith
  subst hd
  refine ⟨?_, rfl⟩
  have ht : Filter.Tendsto (fun y : ℝ => A * Real.exp (-c * y) + A' * Real.exp (-c' * y))
      Filter.atTop (nhds 0) := by
    have t1 : Filter.Tendsto (fun y : ℝ => Real.exp (-c * y)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (by linarith)
          Filter.tendsto_id)
    have t2 : Filter.Tendsto (fun y : ℝ => Real.exp (-c' * y)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (by linarith)
          Filter.tendsto_id)
    simpa using (t1.const_mul A).add (t2.const_mul A')
  have := ge_of_tendsto ht ((Filter.eventually_ge_atTop M).mono fun y hy => by simpa using h y hy)
  exact norm_le_zero_iff.mp this

/-- A cusp split is unique: `K₀ᵃ, K₀ᵇ` are determined on `fdo` by the kernel. -/
theorem IsCuspSplit.unique {b : Bool} {σ : SL(2,ℤ)} {K0a K0b K0a' K0b' : VecIndex q → ℍ → ℂ}
    {C c Y C' c' Y' : ℝ} {k k' : ℕ} (h : IsCuspSplit b σ K0a K0b C c Y k)
    (h' : IsCuspSplit b σ K0a' K0b' C' c' Y' k') :
    ∀ r, ∀ τ ∈ ModularGroup.fdo, K0a r τ = K0a' r τ ∧ K0b r τ = K0b' r τ := by
  obtain ⟨hC, hc, -, -, -, -, hnear, -⟩ := h
  obtain ⟨hC', hc', -, -, -, -, hnear', -⟩ := h'
  intro r τ hτ
  have := affine_exp_small_zero (a := K0a r τ - K0a' r τ) (d := K0b r τ - K0b' r τ)
    (A := C * τ.im ^ k) (A' := C' * τ.im ^ k') (c := c) (c' := c') (M := max (max Y Y') τ.im)
    (by have := τ.im_pos; positivity) (by have := τ.im_pos; positivity) hc hc' (fun y hy => ?_)
  · exact ⟨sub_eq_zero.mp this.1, sub_eq_zero.mp this.2⟩
  · have hy0 : 0 < y := lt_of_lt_of_le τ.im_pos (le_trans (le_max_right _ _) hy)
    let z : ℍ := ⟨Complex.I * y, by simpa using hy0⟩
    have hz : z.im = y := by simp [z, UpperHalfPlane.im]
    have e1 := hnear z (by rw [hz]; exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
                            hy) r τ hτ
      (by rw [hz]; exact le_trans (le_max_right _ _) hy)
    have e2 := hnear' z (by rw [hz]; exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
                             hy) r τ hτ
      (by rw [hz]; exact le_trans (le_max_right _ _) hy)
    rw [hz] at e1 e2
    calc ‖K0a r τ - K0a' r τ + (y : ℂ) * (K0b r τ - K0b' r τ)‖
        = ‖(kernelB b r (σ • z) τ - K0a' r τ - (y : ℂ) * K0b' r τ) -
            (kernelB b r (σ • z) τ - K0a r τ - (y : ℂ) * K0b r τ)‖ := by ring_nf
      _ ≤ _ := (norm_sub_le _ _).trans (by linarith)

/-- Pairing of a continuous, rapidly decaying vector with a polynomially bounded `K₀` is integrable
on `fdo`. -/
theorem cuspSplit_pair_integrable (b : Bool) (Gv K : VecIndex q → ℍ → ℂ) (hGc : ∀ r, Continuous (Gv
    r))
    (hGr : ∀ r, HalfPlaneRapidDecay.Rapid (Gv r)) (hKc : ∀ r, Continuous (K r)) (C : ℝ) (k : ℕ)
    (hK : ∀ r, ∀ τ ∈ ModularGroup.fdo, ‖K r τ‖ ≤ C * τ.im ^ k) :
    IntegrableOn (fun τ => (wtB b τ : ℂ) * ∑ r : VecIndex q, star (Gv r τ) * K r τ) ModularGroup.fdo
        := by
  choose B hB hb using fun r => hGr r (k + 1)
  set C' : ℝ := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  have hc : Continuous (fun τ => (wtB b τ : ℂ) * ∑ r : VecIndex q, star (Gv r τ) * K r τ) :=
    (Complex.continuous_ofReal.comp (continuous_wtB b)).mul
      (continuous_finset_sum _ fun r _ => (hGc r).star.mul (hKc r))
  apply (integrableOn_const HyperbolicQuotient.volume_fdo_lt_top.ne (C := 6 * C' * ∑ r, B r)).mono'
    hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem ModularGroup.isOpen_fdo.measurableSet] with τ hτ
  have hv := RapidPeterssonPairing.fdo_height hτ
  have hv0 : 0 < τ.im := τ.im_pos
  have hw : wtB b τ ≤ 6 * τ.im := by have := wtB_le b hv; linarith
  have hw0 : 0 ≤ wtB b τ := by rw [wtB_eq_weight]; exact (RapidPeterssonPairing.weight_pos b τ).le
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0]
  have hs : ‖∑ r : VecIndex q, star (Gv r τ) * K r τ‖ ≤ ∑ r : VecIndex q, ‖Gv r τ‖ * (C' * τ.im ^ k)
      := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_left ((hK r τ hτ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) (norm_nonneg _)
  have h2 : ∑ r : VecIndex q, ‖Gv r τ‖ * (C' * τ.im ^ k) * τ.im ≤ C' * ∑ r, B r := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have := hb r τ hv
    calc ‖Gv r τ‖ * (C' * τ.im ^ k) * τ.im = C' * (τ.im ^ (k + 1) * ‖Gv r τ‖) := by ring
      _ ≤ C' * B r := mul_le_mul_of_nonneg_left this hC'
  calc wtB b τ * ‖∑ r : VecIndex q, star (Gv r τ) * K r τ‖
      ≤ (6 * τ.im) * ∑ r : VecIndex q, ‖Gv r τ‖ * (C' * τ.im ^ k) :=
        mul_le_mul hw hs (norm_nonneg _) (by positivity)
    _ = 6 * ∑ r : VecIndex q, ‖Gv r τ‖ * (C' * τ.im ^ k) * τ.im := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
    _ ≤ 6 * (C' * ∑ r, B r) := by linarith
    _ = _ := by ring

/-- Transfer of a vanishing pairing between two cusp splits (they agree on `fdo` by uniqueness). -/
theorem cuspSplit_pair_integral_eq {b : Bool} {σ : SL(2,ℤ)} {K0a K0b K0a' K0b' : VecIndex q → ℍ → ℂ}
    {C c Y C' c' Y' : ℝ} {k k' : ℕ} (h : IsCuspSplit b σ K0a K0b C c Y k)
    (h' : IsCuspSplit b σ K0a' K0b' C' c' Y' k') (Gv : VecIndex q → ℍ → ℂ) :
    (∫ τ in ModularGroup.fdo, (wtB b τ : ℂ) * ∑ r : VecIndex q, star (Gv r τ) * K0a r τ) =
      ∫ τ in ModularGroup.fdo, (wtB b τ : ℂ) * ∑ r : VecIndex q, star (Gv r τ) * K0a' r τ ∧
    (∫ τ in ModularGroup.fdo, (wtB b τ : ℂ) * ∑ r : VecIndex q, star (Gv r τ) * K0b r τ) =
      ∫ τ in ModularGroup.fdo, (wtB b τ : ℂ) * ∑ r : VecIndex q, star (Gv r τ) * K0b' r τ := by
  have hu := IsCuspSplit.unique h h'
  constructor
  · refine setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet fun τ hτ => ?_
    simp only [(hu · τ hτ |>.1)]
  · refine setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet fun τ hτ => ?_
    simp only [(hu · τ hτ |>.2)]

/-- **EQ-D2b, leaf C(a) (rectangular lattice-sum expansion).**  For the projected affine
lifts
`TernaryThetaAffineProjectedLifts.even/odd` at level `N` of a continuous `F` with cusp decay, whose
`x`-mean along
every horocycle `Im τ = v` vanishes (= the zero-frequency `τ`-coefficient; the remaining terms of
the rectangular
lattice sum have non-isotropic `w` with Gaussian decay `e^{-π v Q(w)}`, absolutely summable periods
—
analogue of `TernaryThetaTargetDecay.lift_series` / `lift_bound` for `Residues (width N) (period
N)`),
`‖lift τ‖ ≤ B e^{-c' Im τ}` for `Im τ ≥ 1`. -/
theorem affineProjectedLift_expDecay (b : Bool) (N : ℕ) [NeZero N] {F : ℍ → ℂ} (hF : Continuous F)
    (hd : TernaryThetaDomainPairing.AllCuspDecay F)
    (r : TernaryThetaRectangularDiscriminant.Residues (TernaryThetaAffineCoordinates.width N)
        (TernaryThetaAffineCoordinates.period N))
    (hzero : ∀ (v : ℝ) (hv : 0 < v),
      (∫ x in Set.Ico (0 : ℝ) ((4 * N : ℕ) : ℝ), (if b then TernaryThetaAffineProjectedLifts.odd N F
          r
        else TernaryThetaAffineProjectedLifts.even N F r) (TernaryThetaKernelCoefficient.horizontal
            v hv x)) = 0) :
    ∃ B c' : ℝ, 0 ≤ B ∧ 0 < c' ∧ ∀ τ : ℍ, 1 ≤ τ.im →
      ‖(if b then TernaryThetaAffineProjectedLifts.odd N F r else
          TernaryThetaAffineProjectedLifts.even N F r) τ‖
        ≤ B * Real.exp (-c' * τ.im) := by
  exact DirichletWeylBound.ProjectedLiftExpDecay.projectedLift_expDecay N hF hd r b fun _ => hzero

/-- **EQ-D2b, leaf C(a') (frequency gap; components with nontrivial `T`-phase).**  If `tPhase r ≠ 1`
then every
lattice point has `Q(point r w) ∈ c_r + ℤ` with `c_r ∉ ℤ`, so `|Q| ≥ dist(c_r, ℤ) > 0` and the lift
decays
exponentially with no vanishing hypothesis (no zero-frequency mode). -/
theorem affineProjectedLift_expDecay_of_tPhase_ne (b : Bool) (N : ℕ) [NeZero N] {F : ℍ → ℂ} (hF :
    Continuous F)
    (hd : TernaryThetaDomainPairing.AllCuspDecay F)
    (r : TernaryThetaRectangularDiscriminant.Residues (TernaryThetaAffineCoordinates.width N)
        (TernaryThetaAffineCoordinates.period N))
    (hr : TernaryThetaRectangularVectorTranslation.tPhase (TernaryThetaAffineCoordinates.width N)
      (TernaryThetaAffineCoordinates.period N) r ≠ 1) :
    ∃ B c' : ℝ, 0 ≤ B ∧ 0 < c' ∧ ∀ τ : ℍ, 1 ≤ τ.im →
      ‖(if b then TernaryThetaAffineProjectedLifts.odd N F r else
          TernaryThetaAffineProjectedLifts.even N F r) τ‖
        ≤ B * Real.exp (-c' * τ.im) := by
  exact DirichletWeylBound.ProjectedLiftExpDecay.projectedLift_expDecay N hF hd r b fun h => absurd
      h hr

/-- **EQ-D2b, leaf C(b) (isotropic coefficient vanishing for the rectangular components).** 
Under
`CuspRegularRep` (`Γ₀(q²)`-invariance + all horocycle means zero) the `x`-mean of each component of
`θ*G` along
horocycles vanishes: the zero-frequency coefficient consists of `w = 0` (mean of `G` over the
domain) and the
isotropic orbits (periods = horocycle means at the cusp attached to the orbit, cf.
`ActualThetaIsotropicPeriods.nonzero_orbit_period` / `zero_frequency_coefficient`). -/
theorem shintaniVec_xmean_zero (b : Bool) {G : ℍ → ℂ} (hG : CuspRegularRep q G) (r : VecIndex q)
    (hr : TernaryThetaRectangularVectorTranslation.tPhase (TernaryThetaAffineCoordinates.width
        (q*q))
      (TernaryThetaAffineCoordinates.period (q*q)) r = 1)
    (v : ℝ) (hv : 0 < v) :
    (∫ x in Set.Ico (0 : ℝ) ((4 * (q * q) : ℕ) : ℝ),
      shintaniVec (q := q) b G r (TernaryThetaKernelCoefficient.horizontal v hv x)) = 0 := by
  have h := ProjectedZeroMode.xmean_of_isoSum (N := q * q) b hG.continuous hG.decay r hr v hv
    (ProjectedZeroMode.isoSum_eq_zero b hG.continuous hG.decay
      (fun g z => hG.gamma0_inv g.val g.property z) hG.mean hG.cusp_mean r v hv)
  cases b <;> exact h

/-- **EQ-D2b, leaf C (exponential decay of the vector lift on `fdo`).**  For a regular
representative `G`,
`‖θ*G_r(τ)‖ ≤ B e^{-c' Im τ}` on `fdo` (uniformly in `r`): the isotropic coefficients vanish, so
`TernaryThetaTargetDecay.lift_bound` applies (coset-`r`, parity `b` version). -/
theorem shintaniVec_expDecay (b : Bool) {G : ℍ → ℂ} (hG : CuspRegularRep q G) :
    ∃ B c' : ℝ, 0 ≤ B ∧ 0 < c' ∧ ∀ r : VecIndex q, ∀ τ ∈ ModularGroup.fdo,
      ‖shintaniVec b G r τ‖ ≤ B * Real.exp (-c' * τ.im) := by
  -- the large-height part, componentwise, from leaves C(a), C(b)
  have hA : ∀ r : VecIndex q, ∃ B c' : ℝ, 0 ≤ B ∧ 0 < c' ∧ ∀ τ : ℍ, 1 ≤ τ.im →
      ‖shintaniVec b G r τ‖ ≤ B * Real.exp (-c' * τ.im) := by
    intro r
    by_cases hr : TernaryThetaRectangularVectorTranslation.tPhase
        (TernaryThetaAffineCoordinates.width (q*q))
      (TernaryThetaAffineCoordinates.period (q*q)) r = 1
    · cases b
      · exact affineProjectedLift_expDecay false (q*q) hG.continuous hG.decay r
          (fun v hv => shintaniVec_xmean_zero false hG r hr v hv)
      · exact affineProjectedLift_expDecay true (q*q) hG.continuous hG.decay r
          (fun v hv => shintaniVec_xmean_zero true hG r hr v hv)
    · cases b
      · exact affineProjectedLift_expDecay_of_tPhase_ne false (q*q) hG.continuous hG.decay r hr
      · exact affineProjectedLift_expDecay_of_tPhase_ne true (q*q) hG.continuous hG.decay r hr
  choose B c hB0 hc hBc using hA
  -- the compact part
  let K : Set ℍ := {τ | |τ.re| ≤ 1/2 ∧ 1/2 ≤ τ.im ∧ τ.im ≤ 1}
  have hK : IsCompact K := by
    rw [UpperHalfPlane.isEmbedding_coe.isCompact_iff]
    have : ((↑) : ℍ → ℂ) '' K = Complex.reProdIm (Set.Icc (-(1/2:ℝ)) (1/2)) (Set.Icc (1/2) 1) := by
      ext z
      constructor
      · rintro ⟨τ, ⟨h1, h2, h3⟩, rfl⟩
        exact ⟨abs_le.mp h1, h2, h3⟩
      · rintro ⟨⟨h1, h1'⟩, h2, h3⟩
        have hz : 0 < z.im := by linarith
        refine ⟨⟨z, hz⟩, ⟨abs_le.mpr ⟨h1, h1'⟩, h2, h3⟩, rfl⟩
    rw [this]
    exact IsCompact.reProdIm isCompact_Icc isCompact_Icc
  have hM : ∀ r : VecIndex q, ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ K, ‖shintaniVec b G r τ‖ ≤ M := by
    intro r
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (shintaniVec_continuous b hG.toRegularRep
        r).continuousOn
    exact ⟨max M 0, le_max_right _ _, fun τ hτ => (hM τ hτ).trans (le_max_left _ _)⟩
  choose M hM0 hMb using hM
  set S : ℝ := ∑ r, (c r)⁻¹
  have hS : 0 ≤ S := Finset.sum_nonneg fun r _ => (inv_pos.2 (hc r)).le
  set c0 : ℝ := (S + 1)⁻¹ with hc0
  have hc0p : 0 < c0 := inv_pos.2 (by linarith)
  have hc0le : ∀ r, c0 ≤ c r := by
    intro r
    have h1 : (c r)⁻¹ ≤ S := Finset.single_le_sum (f := fun r => (c r)⁻¹)
      (fun r _ => (inv_pos.2 (hc r)).le) (Finset.mem_univ r)
    rw [hc0]
    calc (S + 1)⁻¹ ≤ ((c r)⁻¹)⁻¹ := inv_anti₀ (inv_pos.2 (hc r)) (by linarith)
      _ = c r := inv_inv _
  have hBs : 0 ≤ ∑ r, B r := Finset.sum_nonneg fun r _ => hB0 r
  have hMs : 0 ≤ ∑ r, M r := Finset.sum_nonneg fun r _ => hM0 r
  refine ⟨∑ r, B r + (∑ r, M r) * Real.exp c0, c0, by positivity, hc0p, fun r τ hτ => ?_⟩
  have hy := RapidPeterssonPairing.fdo_height hτ
  have hre := ModularGroup.abs_two_mul_re_lt_one_of_mem_fdo hτ
  have hBle : B r ≤ ∑ r, B r := Finset.single_le_sum (f := B) (fun r _ => hB0 r) (Finset.mem_univ r)
  have hMle : M r ≤ ∑ r, M r := Finset.single_le_sum (f := M) (fun r _ => hM0 r) (Finset.mem_univ r)
  by_cases h1 : 1 ≤ τ.im
  · calc ‖shintaniVec b G r τ‖ ≤ B r * Real.exp (-c r * τ.im) := hBc r τ h1
      _ ≤ B r * Real.exp (-c0 * τ.im) := by
          apply mul_le_mul_of_nonneg_left _ (hB0 r)
          apply Real.exp_le_exp.2
          nlinarith [hc0le r]
      _ ≤ (∑ r, B r) * Real.exp (-c0 * τ.im) :=
          mul_le_mul_of_nonneg_right hBle (Real.exp_pos _).le
      _ ≤ _ := by
          have : 0 ≤ (∑ r, M r) * Real.exp c0 * Real.exp (-c0 * τ.im) := by positivity
          nlinarith [Real.exp_pos (-c0 * τ.im)]
  · push Not at h1
    have hmem : τ ∈ K := ⟨by rw [abs_le]; constructor <;> (rw [abs_lt] at hre; linarith [hre.1,
                              hre.2]),
      hy, h1.le⟩
    have e : Real.exp c0 * Real.exp (-c0 * τ.im) ≥ 1 := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      nlinarith
    calc ‖shintaniVec b G r τ‖ ≤ M r := hMb r τ hmem
      _ ≤ ∑ r, M r := hMle
      _ ≤ (∑ r, M r) * (Real.exp c0 * Real.exp (-c0 * τ.im)) := by nlinarith
      _ ≤ _ := by
          have : 0 ≤ (∑ r, B r) * Real.exp (-c0 * τ.im) := by positivity
          nlinarith

theorem vec_kernelB_integrable (b : Bool) (G : VecIndex q → ℍ → ℂ) (hGc : ∀ r, Continuous (G r))
    (hGr : ∀ r, HalfPlaneRapidDecay.Rapid (G r)) (r : VecIndex q) (z : ℍ) :
    IntegrableOn (fun τ => (wtB b τ : ℂ) * star (G r τ) * kernelB b r z τ) ModularGroup.fdo := by
  cases b
  · exact DirichletWeylBound.TernaryThetaAffineProjectedInverseConvergence.component_integrable
      false (q*q) r (G r)
      (hGc r) (hGr r) z
  · exact DirichletWeylBound.TernaryThetaAffineProjectedInverseConvergence.component_integrable true
      (q*q) r (G r)
      (hGc r) (hGr r) z

theorem kernelB_integrable (b : Bool) {G : ℍ → ℂ} (hG : RegularRep q G) (r : VecIndex q) (z : ℍ) :
    IntegrableOn (fun τ => (wtB b τ : ℂ) * star (shintaniVec b G r τ) * kernelB b r z τ)
        ModularGroup.fdo := by
  cases b
  · exact DirichletWeylBound.TernaryThetaAffineProjectedInverseConvergence.component_integrable
      false (q*q) r (shintaniVec false G r)
      (shintaniVec_continuous false hG r) (shintaniVec_rapid false hG r) z
  · exact DirichletWeylBound.TernaryThetaAffineProjectedInverseConvergence.component_integrable true
      (q*q) r (shintaniVec true G r)
      (shintaniVec_continuous true hG r) (shintaniVec_rapid true hG r) z

theorem pow_mul_exp_neg_le_aux (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v : ℝ, 0 ≤ v → v ^ n * Real.exp (-a * v) ≤ M := by
  refine ⟨(n.factorial : ℝ) / a ^ n, by positivity, fun v hv => ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (a * v) (by positivity) n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h2 : (a * v) ^ n ≤ n.factorial * Real.exp (a * v) := by
    rw [div_le_iff₀ hf] at h1
    rw [mul_comm (n.factorial : ℝ)]
    exact h1
  have h3 : (a * v) ^ n * Real.exp (-a * v) ≤ n.factorial := by
    calc (a * v) ^ n * Real.exp (-a * v) ≤ (n.factorial * Real.exp (a * v)) * Real.exp (-a * v) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = n.factorial := by
          rw [mul_assoc, ← Real.exp_add]; simp
  have hpa : (0 : ℝ) < a ^ n := by positivity
  rw [le_div_iff₀ hpa, mul_pow] at *
  nlinarith [h3]

set_option maxHeartbeats 400000 in
/-- **EQ-D2b (cusp split remainder), vector form.**  For `G` continuous, rapidly decaying and
exponentially
decaying on `fdo`, and any cusp split `(K₀ᵃ, K₀ᵇ)` at `σ∞` whose pairings with `G` are integrable,
the vector
operator `z ↦ ∫ ω_b ⟨G, K(z)⟩` satisfies `F(σ z) = A + (Im z) B + O(e^{-κ Im z})`, where `A, B` are
the pairings
of `G` with `K₀ᵃ`, `K₀ᵇ`. -/
theorem vecOp_cuspRemainder (b : Bool) (G : VecIndex q → ℍ → ℂ) (hGc : ∀ r, Continuous (G r))
    (hGr : ∀ r, HalfPlaneRapidDecay.Rapid (G r))
    (hGe : ∃ B c' : ℝ, 0 ≤ B ∧ 0 < c' ∧ ∀ r : VecIndex q, ∀ τ ∈ ModularGroup.fdo,
      ‖G r τ‖ ≤ B * Real.exp (-c' * τ.im))
    (σ : SL(2,ℤ)) (K0a K0b : VecIndex q → ℍ → ℂ) (C c Y : ℝ) (k : ℕ)
    (hsplit : IsCuspSplit b σ K0a K0b C c Y k)
    (hint0 : IntegrableOn (fun τ => (wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) * K0a r τ)
        ModularGroup.fdo)
    (hint1 : IntegrableOn (fun τ => (wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) * K0b r τ)
        ModularGroup.fdo) :
    ∃ D κ Y' : ℝ, 0 ≤ D ∧ 0 < κ ∧ ∀ z : ℍ, Y' ≤ z.im →
      ‖(∫ τ in ModularGroup.fdo, (wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) * kernelB b r (σ •
          z) τ) -
        (∫ τ in ModularGroup.fdo, (wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) * K0a r τ) -
        (z.im : ℂ) * ∫ τ in ModularGroup.fdo, (wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) * K0b r
            τ‖
        ≤ D * Real.exp (-κ * z.im) := by
  obtain ⟨hC, hc, hKa, hKb, hpa, hpb, hnear, hfar⟩ := hsplit
  obtain ⟨Be, c', hBe, hc', hGe'⟩ := hGe
  have hR := hGr
  choose B0 hB0 hb0 using fun r => hR r k
  choose B1 hB1 hb1 using fun r => hR r (k+1)
  set S : ℝ := ∑ r, (B0 r + B1 r) with hS
  have hSnn : 0 ≤ S := Finset.sum_nonneg fun r _ => add_nonneg (hB0 r) (hB1 r)
  obtain ⟨M, hM0, hM⟩ := pow_mul_exp_neg_le_aux (2 * k + 2) (a := c' / 2) (by positivity)
  set n : ℝ := (Fintype.card (VecIndex q) : ℝ) with hn
  set c2 : ℝ := min c (c' / 2) with hc2
  have hc2pos : 0 < c2 := lt_min hc (by positivity)
  set D : ℝ := 2 * C * S + 12 * C * Be * n * M with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨D * (volume ModularGroup.fdo).toReal, c2, max Y 1, by positivity, hc2pos, fun z hz => ?_⟩
  have hzY : Y ≤ z.im := le_trans (le_max_left _ _) hz
  have hz1 : 1 ≤ z.im := le_trans (le_max_right _ _) hz
  have hKint : IntegrableOn (fun τ => (wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) * kernelB b r
      (σ • z) τ)
      ModularGroup.fdo := by
    simp only [Finset.mul_sum, ← mul_assoc]
    exact integrable_finsetSum _ fun r _ => vec_kernelB_integrable b G hGc hGr r _
  set y : ℝ := z.im with hy
  have h1 : (∫ τ in ModularGroup.fdo, (wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) * kernelB b r
      (σ • z) τ) -
        (∫ τ in ModularGroup.fdo, (wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) * K0a r τ) -
        (y : ℂ) * ∫ τ in ModularGroup.fdo, (wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) * K0b r τ
            =
      ∫ τ in ModularGroup.fdo, ((wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) * kernelB b r (σ • z)
          τ -
        (wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) * K0a r τ -
        (y : ℂ) * ((wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) * K0b r τ)) := by
    have e2 : (∫ τ in ModularGroup.fdo, ((wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) * kernelB b
        r (σ • z) τ -
        (wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) * K0a r τ -
        (y : ℂ) * ((wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) * K0b r τ))) =
        (∫ τ in ModularGroup.fdo, ((wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) * kernelB b r (σ •
            z) τ -
        (wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) * K0a r τ)) -
        ∫ τ in ModularGroup.fdo, (y : ℂ) * ((wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) * K0b r
            τ) :=
      integral_sub (hKint.sub hint0) (hint1.const_mul _)
    have e1 : (∫ τ in ModularGroup.fdo, ((wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) * kernelB b
        r (σ • z) τ -
        (wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) * K0a r τ)) =
        (∫ τ in ModularGroup.fdo, (wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) * kernelB b r (σ •
            z) τ) -
        ∫ τ in ModularGroup.fdo, (wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) * K0a r τ :=
      integral_sub hKint hint0
    have e3 : (∫ τ in ModularGroup.fdo, (y : ℂ) * ((wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) *
        K0b r τ)) =
        (y : ℂ) * ∫ τ in ModularGroup.fdo, (wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) * K0b r τ
            :=
      integral_const_mul _ _
    rw [e2, e1, e3]
  rw [h1]
  have hkey : ∀ τ : ℍ, (wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) * kernelB b r (σ • z) τ -
        (wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) * K0a r τ -
        (y : ℂ) * ((wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) * K0b r τ) =
      (wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) *
        (kernelB b r (σ • z) τ - K0a r τ - (y : ℂ) * K0b r τ) := by
    intro τ
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  simp only [hkey]
  have hbd : ∀ τ ∈ ModularGroup.fdo, ‖(wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) *
      (kernelB b r (σ • z) τ - K0a r τ - (y : ℂ) * K0b r τ)‖ ≤ D * Real.exp (-c2 * y) := by
    intro τ hτ
    have hv := RapidPeterssonPairing.fdo_height hτ
    have hvp : 0 < τ.im := τ.im_pos
    have hw0 : 0 ≤ wtB b τ := by
      cases b
      · exact (AffineCompactAdjoint.evenWeight_pos τ).le
      · exact (AffineCompactAdjoint.oddWeight_pos τ).le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0]
    rcases le_or_gt τ.im y with hle | hlt
    · have hsum : ‖∑ r : VecIndex q, star (G r τ) *
          (kernelB b r (σ • z) τ - K0a r τ - (y : ℂ) * K0b r τ)‖ ≤
          ∑ r : VecIndex q, ‖G r τ‖ * (C * τ.im ^ k * Real.exp (-c * y)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        rw [norm_mul, norm_star]
        exact mul_le_mul_of_nonneg_left (hnear z hzY r τ hτ hle) (norm_nonneg _)
      have hterm : ∀ r, wtB b τ * (‖G r τ‖ * (C * τ.im ^ k * Real.exp (-c * y))) ≤
          2 * (B0 r + B1 r) * (C * Real.exp (-c * y)) := by
        intro r
        have e0 := hb0 r τ hv
        have e1 := hb1 r τ hv
        have hw := wtB_le b hv
        have hE : 0 ≤ C * Real.exp (-c * y) := by positivity
        have : wtB b τ * (τ.im ^ k * ‖G r τ‖) ≤ 2 * (B0 r + B1 r) := by
          have hn : 0 ≤ τ.im ^ k * ‖G r τ‖ := by positivity
          calc wtB b τ * (τ.im ^ k * ‖G r τ‖)
              ≤ 2 * (1 + τ.im) * (τ.im ^ k * ‖G r τ‖) :=
                mul_le_mul_of_nonneg_right hw hn
            _ = 2 * (τ.im ^ k * ‖G r τ‖ + τ.im ^ (k+1) * ‖G r τ‖) := by ring
            _ ≤ _ := by linarith
        calc wtB b τ * (‖G r τ‖ * (C * τ.im ^ k * Real.exp (-c * y)))
            = (wtB b τ * (τ.im ^ k * ‖G r τ‖)) * (C * Real.exp (-c * y)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right this hE
      have hexp : Real.exp (-c * y) ≤ Real.exp (-c2 * y) :=
        Real.exp_le_exp.mpr (by nlinarith [min_le_left c (c' / 2), show 0 ≤ y by linarith])
      calc wtB b τ * ‖∑ r : VecIndex q, star (G r τ) *
            (kernelB b r (σ • z) τ - K0a r τ - (y : ℂ) * K0b r τ)‖
          ≤ wtB b τ * ∑ r, ‖G r τ‖ * (C * τ.im ^ k * Real.exp (-c * y)) :=
            mul_le_mul_of_nonneg_left hsum hw0
        _ = ∑ r, wtB b τ * (‖G r τ‖ * (C * τ.im ^ k * Real.exp (-c * y))) := by
            rw [Finset.mul_sum]
        _ ≤ ∑ r, 2 * (B0 r + B1 r) * (C * Real.exp (-c * y)) := Finset.sum_le_sum fun r _ => hterm r
        _ = 2 * C * S * Real.exp (-c * y) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum, ← hS]; ring
        _ ≤ D * Real.exp (-c2 * y) := by
            have : 2 * C * S * Real.exp (-c * y) ≤ 2 * C * S * Real.exp (-c2 * y) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
            have h2 : 0 ≤ 12 * C * Be * n * M * Real.exp (-c2 * y) := by positivity
            rw [hD]; nlinarith
    · -- the region `Im z < Im τ`: crude polynomial bound against exponential decay of `G`
      have hv1 : 1 ≤ τ.im := by linarith
      have hker : ∀ r, ‖kernelB b r (σ • z) τ - K0a r τ - (y : ℂ) * K0b r τ‖ ≤
          3 * C * τ.im ^ (2 * k + 1) := by
        intro r
        have e1 := hfar z hzY r τ hτ hlt
        have e2 := hpa r τ hτ
        have e3 := hpb r τ hτ
        have p1 : (y * τ.im) ^ k ≤ τ.im ^ (2 * k + 1) := by
          calc (y * τ.im) ^ k ≤ (τ.im * τ.im) ^ k := by gcongr
            _ = τ.im ^ (2 * k) := by rw [← pow_two, ← pow_mul]
            _ ≤ τ.im ^ (2 * k + 1) := pow_le_pow_right₀ hv1 (by omega)
        have p2 : τ.im ^ k ≤ τ.im ^ (2 * k + 1) := pow_le_pow_right₀ hv1 (by omega)
        have p3 : y * τ.im ^ k ≤ τ.im ^ (2 * k + 1) := by
          calc y * τ.im ^ k ≤ τ.im * τ.im ^ k := by gcongr
            _ = τ.im ^ (k + 1) := by ring
            _ ≤ τ.im ^ (2 * k + 1) := pow_le_pow_right₀ hv1 (by omega)
        calc ‖kernelB b r (σ • z) τ - K0a r τ - (y : ℂ) * K0b r τ‖
            ≤ ‖kernelB b r (σ • z) τ‖ + ‖K0a r τ‖ + ‖(y : ℂ) * K0b r τ‖ := by
              refine (norm_sub_le _ _).trans ?_
              gcongr
              exact norm_sub_le _ _
          _ ≤ C * (y * τ.im) ^ k + C * τ.im ^ k + y * (C * τ.im ^ k) := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
              gcongr
          _ ≤ C * τ.im ^ (2 * k + 1) + C * τ.im ^ (2 * k + 1) + C * τ.im ^ (2 * k + 1) := by
              have := mul_le_mul_of_nonneg_left p3 hC
              have := mul_le_mul_of_nonneg_left p2 hC
              have := mul_le_mul_of_nonneg_left p1 hC
              nlinarith
          _ = 3 * C * τ.im ^ (2 * k + 1) := by ring
      have hw := wtB_le b hv
      have hw4 : wtB b τ ≤ 4 * τ.im := by linarith
      have hexpG : ∀ r, ‖G r τ‖ ≤ Be * (Real.exp (-(c' / 2) * y) * Real.exp (-(c' / 2) * τ.im)) :=
          by
        intro r
        refine (hGe' r τ hτ).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ hBe
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hsum : ‖∑ r : VecIndex q, star (G r τ) *
          (kernelB b r (σ • z) τ - K0a r τ - (y : ℂ) * K0b r τ)‖ ≤
          ∑ r : VecIndex q, (Be * (Real.exp (-(c' / 2) * y) * Real.exp (-(c' / 2) * τ.im))) *
            (3 * C * τ.im ^ (2 * k + 1)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        rw [norm_mul, norm_star]
        exact mul_le_mul (hexpG r) (hker r) (norm_nonneg _) (by positivity)
      have hM' := hM τ.im hvp.le
      have hc2le : Real.exp (-(c' / 2) * y) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr; nlinarith
      have hexp2 : Real.exp (-(c' / 2) * y) ≤ Real.exp (-c2 * y) :=
        Real.exp_le_exp.mpr (by nlinarith [min_le_right c (c' / 2), show 0 ≤ y by linarith])
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
      calc wtB b τ * ‖∑ r : VecIndex q, star (G r τ) *
            (kernelB b r (σ • z) τ - K0a r τ - (y : ℂ) * K0b r τ)‖
          ≤ (4 * τ.im) * (n * ((Be * (Real.exp (-(c' / 2) * y) * Real.exp (-(c' / 2) * τ.im))) *
            (3 * C * τ.im ^ (2 * k + 1)))) :=
            mul_le_mul hw4 hsum (norm_nonneg _) (by positivity)
        _ = (12 * C * Be * n) * (τ.im ^ (2 * k + 2) * Real.exp (-(c' / 2) * τ.im)) *
              Real.exp (-(c' / 2) * y) := by ring
        _ ≤ (12 * C * Be * n) * M * Real.exp (-(c' / 2) * y) := by
            gcongr
        _ ≤ (12 * C * Be * n * M) * Real.exp (-c2 * y) := by
            have : 0 ≤ 12 * C * Be * n * M := by positivity
            nlinarith [mul_le_mul_of_nonneg_left hexp2 this]
        _ ≤ D * Real.exp (-c2 * y) := by
            have : 0 ≤ Real.exp (-c2 * y) := (Real.exp_pos _).le
            have : 0 ≤ 2 * C * S := by positivity
            rw [hD]; nlinarith
  have := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := volume) (s := ModularGroup.fdo)
    (C := D * Real.exp (-c2 * y)) HyperbolicQuotient.volume_fdo_lt_top
    (f := fun τ => (wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) *
      (kernelB b r (σ • z) τ - K0a r τ - (y : ℂ) * K0b r τ)) hbd
  calc _ ≤ _ := this
    _ = _ := by simp only [Measure.real]; ring

/-- **EQ-D2b (cusp decay), vector form.**  If the pairings of the vector `G` with the cusp terms
`K₀ᵃ, K₀ᵇ`
of every cusp split vanish (`hpair`), and `G` is continuous, rapidly decaying and exponentially
decaying on
`fdo`, the vector operator decays exponentially at every cusp. -/
theorem vecOp_cuspDecay (b : Bool) (G : VecIndex q → ℍ → ℂ) (hGc : ∀ r, Continuous (G r))
    (hGr : ∀ r, HalfPlaneRapidDecay.Rapid (G r))
    (hGe : ∃ B c' : ℝ, 0 ≤ B ∧ 0 < c' ∧ ∀ r : VecIndex q, ∀ τ ∈ ModularGroup.fdo,
      ‖G r τ‖ ≤ B * Real.exp (-c' * τ.im))
    (hpair : ∀ (σ : SL(2,ℤ)) (K0a K0b : VecIndex q → ℍ → ℂ) (C c Y : ℝ) (k : ℕ),
      IsCuspSplit b σ K0a K0b C c Y k →
      (IntegrableOn (fun τ => (wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) * K0a r τ)
          ModularGroup.fdo ∧
        ∫ τ in ModularGroup.fdo, (wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) * K0a r τ = 0) ∧
      (IntegrableOn (fun τ => (wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) * K0b r τ)
          ModularGroup.fdo ∧
        ∫ τ in ModularGroup.fdo, (wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) * K0b r τ = 0)) :
    TernaryThetaDomainPairing.AllCuspDecay (fun z => ∫ τ in ModularGroup.fdo,
      (wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) * kernelB b r z τ) := by
  intro σ
  obtain ⟨K0a, K0b, C, c, Y, k, hsplit⟩ := kernel_cusp_split (q := q) b σ
  obtain ⟨⟨hint0, hzero⟩, ⟨hint1, hone⟩⟩ := hpair σ K0a K0b C c Y k hsplit
  obtain ⟨D, κ, Y', hD, hκ, h⟩ := vecOp_cuspRemainder b G hGc hGr hGe σ K0a K0b C c Y k hsplit hint0
      hint1
  refine ⟨D, hD, κ, hκ, Y', fun z hz => ?_⟩
  have := h z hz
  rwa [hzero, hone, sub_zero, mul_zero, sub_zero] at this

/-- **EQ-D2b, leaf B' (cuspidality kills both cusp terms; route E).**  For a regular test
function `G` with
`Δ (Mvec b G) = λ Mvec b G` (`λ ≠ 0`), the pairings of the vector lift `θ*G` with both cusp terms
`K₀ᵃ`, `K₀ᵇ` of any
cusp split are integrable over `fdo` and vanish: `Mvec b G (σ z) = A + (Im z) B + O(e^{-κ Im z})`
with `A, B` these
pairings (`vecOp_cuspRemainder`), and the constant term of an eigenfunction has no affine part
(`cuspSplit_coeffs_zero_of_eigen`). -/
theorem kernel_cusp_pairing_zero (b : Bool) {G : ℍ → ℂ} (hG : IsRegTest q G)
    (hev : ∃ lam : ℂ, lam ≠ 0 ∧ CompactQuotientGreen.Delta (Mvec (q := q) b G) = lam • Mvec (q := q)
        b G)
    (σ : SL(2,ℤ))
    (K0a K0b : VecIndex q → ℍ → ℂ) (C c Y : ℝ) (k : ℕ) (h : IsCuspSplit b σ K0a K0b C c Y k) :
    (IntegrableOn (fun τ => (wtB b τ : ℂ) * ∑ r : VecIndex q, star (shintaniVec b G r τ) * K0a r τ)
        ModularGroup.fdo ∧
      ∫ τ in ModularGroup.fdo, (wtB b τ : ℂ) * ∑ r : VecIndex q, star (shintaniVec b G r τ) * K0a r
          τ = 0) ∧
    (IntegrableOn (fun τ => (wtB b τ : ℂ) * ∑ r : VecIndex q, star (shintaniVec b G r τ) * K0b r τ)
        ModularGroup.fdo ∧
      ∫ τ in ModularGroup.fdo, (wtB b τ : ℂ) * ∑ r : VecIndex q, star (shintaniVec b G r τ) * K0b r
          τ = 0) := by
  obtain ⟨lam, hlam, heig⟩ := hev
  have hR : RegularRep q G := hG.2.toRegularRep
  obtain ⟨-, -, hKa, hKb, hpa, hpb, -⟩ := id h
  have hint0 := cuspSplit_pair_integrable b _ _ (shintaniVec_continuous b hR) (shintaniVec_rapid b
      hR) hKa C k hpa
  have hint1 := cuspSplit_pair_integrable b _ _ (shintaniVec_continuous b hR) (shintaniVec_rapid b
      hR) hKb C k hpb
  obtain ⟨D, κ, Y', -, hκ, hrem⟩ := vecOp_cuspRemainder b (shintaniVec b G) (shintaniVec_continuous
      b hR)
    (shintaniVec_rapid b hR) (shintaniVec_expDecay b hG.2) σ K0a K0b C c Y k h hint0 hint1
  have hinv : ∀ γ : CongruenceSubgroup.Gamma0 (q*q), ∀ z, Mvec (q := q) b G (γ • z) = Mvec (q := q)
      b G z := by
    intro γ z
    have := Mvec_equivariant_testFun b G (gamma0Projection (q*q) γ) z
    rwa [gamma0Projection_smul] at this
  have := cuspSplit_coeffs_zero_of_eigen (q*q) (M := Mvec (q := q) b G) (Mvec_contDiff b hG) hinv
      hlam
    (fun z => by simpa using congrFun heig z) σ hκ (D := D) (Y := Y') (fun z hz => by
      rw [Mvec_eq_integral_B]; exact hrem z hz)
  exact ⟨⟨hint0, this.1⟩, ⟨hint1, this.2⟩⟩

/-- **EQ-D2b (cusp decay).**  For a regular representative `G` (continuous, rapidly decaying,
integrable, mean
zero), `Mvec b G` decays exponentially at every cusp: `θ*G` has no isotropic terms and decays
exponentially
(`shintaniVec_expDecay`), the cusp split of `Θ` (`kernel_cusp_split`) has terms pairing to zero with
`θ*G`. -/
theorem Mvec_cuspDecay (b : Bool) {G : ℍ → ℂ} (hG : IsRegTest q G)
    (hev : ∃ lam : ℂ, lam ≠ 0 ∧ CompactQuotientGreen.Delta (Mvec (q := q) b G) = lam • Mvec (q := q)
        b G) :
    TernaryThetaDomainPairing.AllCuspDecay (Mvec (q := q) b G) := by
  have := vecOp_cuspDecay b (shintaniVec (q := q) b G) (shintaniVec_continuous b hG.2.toRegularRep)
    (shintaniVec_rapid b hG.2.toRegularRep) (shintaniVec_expDecay b hG.2)
    (fun σ K0a K0b C c Y k h => kernel_cusp_pairing_zero b hG hev σ K0a K0b C c Y k h)
  rwa [show (fun z => ∫ τ in ModularGroup.fdo, (wtB b τ : ℂ) * ∑ r : VecIndex q, star (shintaniVec
      (q := q) b G r τ) *
      kernelB b r z τ) = Mvec (q := q) b G from
      funext fun z => (Mvec_eq_integral_B b G z).symm]
    at this

/-- The pairing integrand of the vector `G` with a vector `K` of `E`-valued kernels:
`ω_b(τ) Σ_r conj(G_r τ) • K_r τ`. -/
noncomputable def gradPair (b : Bool) (G : VecIndex q → ℍ → ℂ) (K : VecIndex q → ℍ → (ℂ →L[ℝ] ℂ)) (τ
    : ℍ) :
    ℂ →L[ℝ] ℂ :=
  (wtB b τ : ℂ) • ∑ r : VecIndex q, star (G r τ) • K r τ

/-- The `z`-derivative (in the cusp chart `x ↦ σ x`) of the theta kernel. -/
noncomputable def kerD (b : Bool) (σ : SL(2,ℤ)) (r : VecIndex q) (τ z : ℍ) : ℂ →L[ℝ] ℂ :=
  fderiv ℝ (fun x : ℂ => CompactQuotientGreen.coord (fun p => kernelB b r p τ)
    (PoincareSeries.mobius σ x)) (z : ℂ)

/-- Cusp split of the `z`-gradient of the theta kernel at the cusp `σ∞`: after subtracting
`K₀ᵃ + (Im z) K₀ᵇ` the hyperbolic gradient `Im z · ‖·‖` of the cusp-conjugated kernel is `≪ (Im τ)^k
e^{-c Im z}`
for `Im τ ≤ Im z`, with crude polynomial majorant for `Im z < Im τ`. -/
def IsCuspGradSplit {q : ℕ} [NeZero q] (b : Bool) (σ : SL(2,ℤ)) (K0a K0b : VecIndex q → ℍ → (ℂ →L[ℝ]
    ℂ))
    (C c Y : ℝ) (k : ℕ) : Prop :=
  0 ≤ C ∧ 0 < c ∧
  (∀ r, ∀ τ ∈ ModularGroup.fdo, ‖K0a r τ‖ ≤ C * τ.im ^ k) ∧
  (∀ r, ∀ τ ∈ ModularGroup.fdo, ‖K0b r τ‖ ≤ C * τ.im ^ k) ∧
  (∀ z : ℍ, Y ≤ z.im → ∀ r : VecIndex q, ∀ τ ∈ ModularGroup.fdo, τ.im ≤ z.im →
    z.im * ‖kerD b σ r τ z - K0a r τ - z.im • K0b r τ‖ ≤ C * τ.im ^ k * Real.exp (-c * z.im)) ∧
  (∀ z : ℍ, Y ≤ z.im → ∀ r : VecIndex q, ∀ τ ∈ ModularGroup.fdo, z.im < τ.im →
    z.im * ‖kerD b σ r τ z‖ ≤ C * (z.im * τ.im) ^ k) ∧
  -- shape of the main terms: `z`-derivative of `K₀ᵃ + (Im z) K₀ᵇ` is `K₀ᵇ ⊗ d(Im)`
  -- (`z`-independent)
  (∃ (Sa Sb : VecIndex q → ℍ → ℂ) (C' c' Y' : ℝ) (k' : ℕ), IsCuspSplit b σ Sa Sb C' c' Y' k' ∧
    (∀ r, ∀ τ ∈ ModularGroup.fdo, K0a r τ = Complex.imCLM.smulRight (Sb r τ)) ∧
    (∀ r, ∀ τ ∈ ModularGroup.fdo, K0b r τ = 0))

/-- **(leaf, shape of a gradient cusp split)**  If, for every `r`, `GradSplitFn` holds for `z ↦
kernelB b r (σ • z)`
with main terms `A r`, `B r`, then on `fdo` these are `A r τ = Im'(·)·Sb r τ`, `B r τ = 0`, where
`Sa, Sb` is a (scalar)
cusp split of the kernel: the main terms of a split are unique (the error is `o(1/Im z)` as `Im z →
∞` while
`A + (Im z) B` is affine in `Im z`), and differentiating the scalar split `K₀ᵃ + (Im z) K₀ᵇ` in `z`
gives
`K₀ᵇ ⊗ d(Im)`.  (Added by the lead to reconcile with the shape conjunct of `IsCuspGradSplit`
from.) -/
theorem gradSplit_shape {q : ℕ} [NeZero q] (b : Bool) (σ : SL(2,ℤ)) (A B : VecIndex q → ℍ → (ℂ →L[ℝ]
    ℂ))
    (C c Y : VecIndex q → ℝ)
    (h : ∀ r, CuspSplit.GradSplitFn (fun z τ => kernelB b r (σ • z) τ) (A r) (B r) (C r) (c r) (Y
        r)) :
    ∃ (Sa Sb : VecIndex q → ℍ → ℂ) (C' c' Y' : ℝ) (k' : ℕ), IsCuspSplit b σ Sa Sb C' c' Y' k' ∧
      (∀ r, ∀ τ ∈ ModularGroup.fdo, A r τ = Complex.imCLM.smulRight (Sb r τ)) ∧
      (∀ r, ∀ τ ∈ ModularGroup.fdo, B r τ = 0) := by
  obtain ⟨Sa, Sb, C', c', Y', k', hS⟩ := kernel_cusp_split (q := q) b σ
  refine ⟨Sa, Sb, C', c', Y', k', hS, ?_⟩
  obtain ⟨hC', hc', -, -, -, -, hnear, -⟩ := hS
  have key : ∀ r, ∀ τ ∈ ModularGroup.fdo, A r τ = Complex.imCLM.smulRight (Sb r τ) ∧ B r τ = 0 := by
    intro r τ hτ
    obtain ⟨hC0, hc0, -, -, hgn, -⟩ := h r
    have hdiff := (CuspSplit.kernelB_hasGradSplit (q := q) b r σ).1 τ
    set F : ℂ → ℂ := fun x => kernelB b r (σ • UpperHalfPlane.ofComplex x) τ with hFdef
    set M : ℝ := max (max Y' (Y r)) τ.im with hMdef
    have hM : 0 < M := lt_of_lt_of_le τ.im_pos (le_max_right _ _)
    have hMY' : Y' ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    have hMY : Y r ≤ M := (le_max_right _ _).trans (le_max_left _ _)
    have hMτ : τ.im ≤ M := le_max_right _ _
    have hpos : ∀ x : ℂ, M ≤ x.im → 0 < x.im := fun x hx => lt_of_lt_of_le hM hx
    have hcoe : ∀ (x : ℂ) (hx : M ≤ x.im), ((⟨x, hpos x hx⟩ : ℍ) : ℂ) = x := fun _ _ => rfl
    have hofC : ∀ (x : ℂ) (hx : M ≤ x.im), UpperHalfPlane.ofComplex x = ⟨x, hpos x hx⟩ := by
      intro x hx
      apply UpperHalfPlane.ext
      simp [UpperHalfPlane.ofComplex_apply_of_im_pos (hpos x hx)]
    obtain ⟨hb1, hb2⟩ := gradShape_bounds F (Sa r τ) (Sb r τ) (A r τ) (B r τ) M (C' * τ.im ^ k') c'
      (C r * τ.im ^ 4) (c r) hM (by have := τ.im_pos; positivity) (by have := τ.im_pos; positivity)
          hc'
      hc0
      (fun x hx => by
        have := hdiff ⟨x, hpos x hx⟩
        simpa [hcoe x hx] using this)
      (fun x hx => by
        have := hnear ⟨x, hpos x hx⟩ (hMY'.trans (by simpa using hx)) r τ hτ
          (hMτ.trans (by simpa using hx))
        simpa [hFdef, hofC x hx] using this)
      (fun x hx => by
        have := hgn ⟨x, hpos x hx⟩ (hMY.trans (by simpa using hx)) τ hτ
          (hMτ.trans (by simpa using hx))
        simpa [CuspSplit.gradD, hFdef, hcoe x hx] using this)
    have e1 := affine_exp_small_zero (by have := τ.im_pos; positivity) (by
        have := τ.im_pos; positivity) hc' hc0 hb1
    have e2 := affine_exp_small_zero (by have := τ.im_pos; positivity) (by
        have := τ.im_pos; positivity) hc' hc0 hb2
    obtain ⟨hA1, hB1⟩ := e1
    obtain ⟨hAI, hBI⟩ := e2
    have hBI' : B r τ Complex.I = 0 := neg_eq_zero.mp hBI
    have hAI' : A r τ Complex.I = Sb r τ := by
      rw [hBI', mul_zero, sub_zero] at hAI
      exact (sub_eq_zero.mp hAI).symm
    have ext2 : ∀ L L' : ℂ →L[ℝ] ℂ, L 1 = L' 1 → L Complex.I = L' Complex.I → L = L' := by
      intro L L' h1 h2
      refine ContinuousLinearMap.coe_injective (Complex.basisOneI.ext fun i => ?_)
      fin_cases i <;> simp [h1, h2]
    refine ⟨ext2 _ _ ?_ ?_, ext2 _ _ ?_ ?_⟩
    · simp [hA1]
    · simp [hAI']
    · simp [hB1]
    · simp [hBI']
  exact ⟨fun r τ hτ => (key r τ hτ).1, fun r τ hτ => (key r τ hτ).2⟩

/-- **EQ-D2c, leaf A (gradient cusp split).**  At every cusp `σ∞` the `z`-gradient of the theta
kernel admits a
gradient cusp split `IsCuspGradSplit` (differentiate the cusp split `kernel_cusp_split` in `z`: the
Poisson
remainder is differentiable with the same exponential decay). -/
theorem kernel_cusp_grad_split {q : ℕ} [NeZero q] (b : Bool) (σ : SL(2,ℤ)) :
    ∃ K0a K0b : VecIndex q → ℍ → (ℂ →L[ℝ] ℂ), ∃ C c Y : ℝ, ∃ k : ℕ, IsCuspGradSplit b σ K0a K0b C c
        Y k := by
  choose A B C c Y h using fun r : VecIndex q => (CuspSplit.kernelB_hasGradSplit (q := q) b r σ).2
  have hC : ∀ r, 0 ≤ C r := fun r => (h r).1
  have hc : ∀ r, 0 < c r := fun r => (h r).2.1
  have hC' : 0 ≤ ∑ r, C r := Finset.sum_nonneg fun r _ => hC r
  have hS : 0 < (∑ r, (c r)⁻¹) + 1 := by
    have : 0 ≤ ∑ r, (c r)⁻¹ := Finset.sum_nonneg fun r _ => (inv_pos.2 (hc r)).le
    linarith
  have hle : ∀ r, C r ≤ ∑ r, C r := fun r =>
    Finset.single_le_sum (f := C) (fun r _ => hC r) (Finset.mem_univ r)
  have hcle : ∀ r, ((∑ r, (c r)⁻¹) + 1)⁻¹ ≤ c r := fun r => by
    rw [inv_le_comm₀ hS (hc r)]
    have := Finset.single_le_sum (f := fun r => (c r)⁻¹) (fun r _ => (inv_pos.2 (hc r)).le)
      (Finset.mem_univ r)
    linarith
  have hYle : ∀ r, Y r ≤ ∑ r, |Y r| := fun r =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun r => |Y r|) (fun r _ => abs_nonneg _)
      (Finset.mem_univ r))
  have hm := fun r => (h r).mono (hle r) (inv_pos.2 hS) (hcle r) (hYle r)
  have hker : ∀ (r : VecIndex q) (τ z : ℍ), kerD b σ r τ z = CuspSplit.gradD (fun z τ => kernelB b r
      (σ • z) τ) z τ := by
    intro r τ z
    unfold kerD CuspSplit.gradD
    refine Filter.EventuallyEq.fderiv_eq ?_
    have hup : IsOpen CompactPoincareSeries.upper := isOpen_lt continuous_const
        Complex.continuous_im
    filter_upwards [hup.mem_nhds (show (z : ℂ) ∈ CompactPoincareSeries.upper from z.im_pos)] with x
        hx
    have hxe : (UpperHalfPlane.ofComplex x : ℂ) = x := by
      simp [UpperHalfPlane.ofComplex_apply_of_im_pos hx]
    have : σ • UpperHalfPlane.ofComplex x = UpperHalfPlane.ofComplex (PoincareSeries.mobius σ x) :=
        by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (mobius_mem_upper' σ hx),
        ← MobiusLaplacian.coe_mobius, hxe]
    simp only [CompactQuotientGreen.coord, this]
  refine ⟨A, B, ∑ r, C r, ((∑ r, (c r)⁻¹) + 1)⁻¹, ∑ r, |Y r|, 4, hC', inv_pos.2 hS,
    fun r => (hm r).2.2.1, fun r => (hm r).2.2.2.1, ?_, ?_⟩
  · intro z hz r τ hτ hle'
    rw [hker]
    exact (hm r).2.2.2.2.1 z hz τ hτ hle'
  · refine ⟨fun z hz r τ hτ hlt => ?_, gradSplit_shape b σ A B C c Y h⟩
    rw [hker]
    exact (hm r).2.2.2.2.2 z hz τ hτ hlt

/-- If the gradient main terms have the shape `K₀ᵃ = K₀ᵇ_scalar ⊗ d(Im)`, `K₀ᵇ = 0` (on `fdo`), the
gradient
pairings reduce to the scalar pairing with `K₀ᵇ_scalar`. -/
theorem gradPair_zero_of_shape (b : Bool) (Gv : VecIndex q → ℍ → ℂ) {K0a K0b : VecIndex q → ℍ → (ℂ
    →L[ℝ] ℂ)}
    {Sb : VecIndex q → ℍ → ℂ}
    (hKa : ∀ r, ∀ τ ∈ ModularGroup.fdo, K0a r τ = Complex.imCLM.smulRight (Sb r τ))
    (hKb : ∀ r, ∀ τ ∈ ModularGroup.fdo, K0b r τ = 0)
    (hS : IntegrableOn (fun τ => (wtB b τ : ℂ) * ∑ r : VecIndex q, star (Gv r τ) * Sb r τ)
        ModularGroup.fdo ∧
      ∫ τ in ModularGroup.fdo, (wtB b τ : ℂ) * ∑ r : VecIndex q, star (Gv r τ) * Sb r τ = 0) :
    (IntegrableOn (gradPair b Gv K0a) ModularGroup.fdo ∧ ∫ τ in ModularGroup.fdo, gradPair b Gv K0a
        τ = 0) ∧
    (IntegrableOn (gradPair b Gv K0b) ModularGroup.fdo ∧ ∫ τ in ModularGroup.fdo, gradPair b Gv K0b
        τ = 0) := by
  set L : ℂ →L[ℝ] ℂ := Complex.imCLM.smulRight (1 : ℂ)
  have hsm : ∀ s : ℂ, Complex.imCLM.smulRight s = s • L := fun s => by
    ext w; simp [L, mul_comm]
  have e : ∀ τ ∈ ModularGroup.fdo, gradPair b Gv K0a τ =
      ((wtB b τ : ℂ) * ∑ r : VecIndex q, star (Gv r τ) * Sb r τ) • L := by
    intro τ hτ
    unfold gradPair
    simp only [hKa _ τ hτ, hsm, smul_smul, Finset.smul_sum, Finset.sum_smul, mul_assoc]
    simp [Finset.mul_sum, Finset.sum_smul, smul_smul, mul_assoc]
  have e0 : ∀ τ ∈ ModularGroup.fdo, gradPair b Gv K0b τ = 0 := by
    intro τ hτ
    unfold gradPair
    simp [hKb _ τ hτ]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact IntegrableOn.congr_fun (hS.1.smul_const L) (fun τ hτ => (e τ hτ).symm)
      ModularGroup.isOpen_fdo.measurableSet
  · rw [setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet e, integral_smul_const, hS.2,
      zero_smul]
  · exact IntegrableOn.congr_fun integrableOn_zero (fun τ hτ => (e0 τ hτ).symm)
      ModularGroup.isOpen_fdo.measurableSet
  · rw [setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet e0]; simp

/-- **EQ-D2c, leaf B (cuspidality kills both gradient cusp terms).**  For a regular representative
`G`, the pairings
of `θ*G` with `K₀ᵃ, K₀ᵇ` of a gradient cusp split are integrable over `fdo` and vanish. -/
theorem kernel_cusp_grad_pairing_zero (b : Bool) {G : ℍ → ℂ} (hG : IsRegTest q G)
    (hev : ∃ lam : ℂ, lam ≠ 0 ∧ CompactQuotientGreen.Delta (Mvec (q := q) b G) = lam • Mvec (q := q)
        b G)
    (σ : SL(2,ℤ))
    (K0a K0b : VecIndex q → ℍ → (ℂ →L[ℝ] ℂ)) (C c Y : ℝ) (k : ℕ) (h : IsCuspGradSplit b σ K0a K0b C
        c Y k) :
    (IntegrableOn (gradPair b (shintaniVec b G) K0a) ModularGroup.fdo ∧
      ∫ τ in ModularGroup.fdo, gradPair b (shintaniVec b G) K0a τ = 0) ∧
    (IntegrableOn (gradPair b (shintaniVec b G) K0b) ModularGroup.fdo ∧
      ∫ τ in ModularGroup.fdo, gradPair b (shintaniVec b G) K0b τ = 0) := by
  obtain ⟨-, -, -, -, -, -, Sa, Sb, C', c', Y', k', hS, hKa, hKb⟩ := h
  exact gradPair_zero_of_shape b _ hKa hKb
    (kernel_cusp_pairing_zero b hG hev σ Sa Sb C' c' Y' k' hS).2

theorem wB_eq_wtB (b : Bool) (τ : ℍ) : wB b τ = wtB b τ := by cases b <;> rfl

theorem wtB_nonneg (b : Bool) (τ : ℍ) : 0 ≤ wtB b τ := by
  cases b
  · exact (AffineCompactAdjoint.evenWeight_pos τ).le
  · exact (AffineCompactAdjoint.oddWeight_pos τ).le

/-- The coefficient `ω_b conj G_r` is continuous and rapidly decaying. -/
theorem wtB_star_rapid (b : Bool) {G : ℍ → ℂ} (hGc : Continuous G) (hGr : HalfPlaneRapidDecay.Rapid
    G) :
    Continuous (fun τ => (wtB b τ : ℂ) * star (G τ)) ∧
    ∀ m : ℕ, ∃ C : ℝ, ∀ τ : ℍ, 1/2 ≤ τ.im → τ.im ^ m * ‖(wtB b τ : ℂ) * star (G τ)‖ ≤ C := by
  refine ⟨(Complex.continuous_ofReal.comp (continuous_wtB b)).mul hGc.star, fun m => ?_⟩
  obtain ⟨C1, hC1, h1⟩ := hGr m
  obtain ⟨C2, hC2, h2⟩ := hGr (m+1)
  refine ⟨2 * C1 + 2 * C2, fun τ hτ => ?_⟩
  have hw0 := wtB_nonneg b τ
  have hw := wtB_le b hτ
  have e : ‖(wtB b τ : ℂ) * star (G τ)‖ = wtB b τ * ‖G τ‖ := by
    simp [norm_mul, Complex.norm_real, abs_of_nonneg hw0]
  rw [e]
  have a1 := h1 τ hτ
  have a2 := h2 τ hτ
  calc τ.im ^ m * (wtB b τ * ‖G τ‖) ≤ τ.im ^ m * ((2 * (1 + τ.im)) * ‖G τ‖) := by gcongr
    _ = 2 * (τ.im ^ m * ‖G τ‖) + 2 * (τ.im ^ (m+1) * ‖G τ‖) := by ring
    _ ≤ _ := by linarith

theorem kernelB_eq_kernel (b : Bool) (r : VecIndex q) (z τ : ℍ) :
    kernelB b r z τ = TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ := by
  cases b <;> rfl

theorem gradPair_eq_sum (b : Bool) (G : VecIndex q → ℍ → ℂ) (K : VecIndex q → ℍ → (ℂ →L[ℝ] ℂ)) (τ :
    ℍ) :
    gradPair b G K τ = ∑ r : VecIndex q, ((wtB b τ : ℂ) * star (G r τ)) • K r τ := by
  unfold gradPair
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun r _ => smul_smul _ _ _

theorem norm_gradPair_le (b : Bool) (G : VecIndex q → ℍ → ℂ) (K : VecIndex q → ℍ → (ℂ →L[ℝ] ℂ)) (τ :
    ℍ) :
    ‖gradPair b G K τ‖ ≤ wtB b τ * ∑ r : VecIndex q, ‖G r τ‖ * ‖K r τ‖ := by
  unfold gradPair
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (wtB_nonneg b τ)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_))
      (wtB_nonneg b τ)
  rw [norm_smul, norm_star]

theorem gradPair_split (b : Bool) (G : VecIndex q → ℍ → ℂ) (K A B : VecIndex q → ℍ → (ℂ →L[ℝ] ℂ)) (y
    : ℝ) (τ : ℍ) :
    gradPair b G (fun r τ => K r τ - A r τ - y • B r τ) τ =
      gradPair b G K τ - gradPair b G A τ - y • gradPair b G B τ := by
  unfold gradPair
  have h : ∀ r, star (G r τ) • (y • B r τ) = y • (star (G r τ) • B r τ) := fun r => smul_comm _ _ _
  simp only [smul_sub, Finset.sum_sub_distrib, h, ← Finset.smul_sum]
  rw [smul_comm (wtB b τ : ℂ) y]

set_option maxHeartbeats 800000 in
/-- **EQ-D2c (gradient cusp decay), vector form.**  If the pairings of the vector `G` with the cusp
terms of
every gradient cusp split vanish (`hpair`) and `G` is continuous, rapidly decaying and exponentially
decaying on
`fdo`, then the hyperbolic gradient of the vector operator decays exponentially at every cusp. -/
theorem vecOp_hypGradDecay (b : Bool) (G : VecIndex q → ℍ → ℂ) (hGc : ∀ r, Continuous (G r))
    (hGr : ∀ r, HalfPlaneRapidDecay.Rapid (G r))
    (hGe : ∃ B c' : ℝ, 0 ≤ B ∧ 0 < c' ∧ ∀ r : VecIndex q, ∀ τ ∈ ModularGroup.fdo,
      ‖G r τ‖ ≤ B * Real.exp (-c' * τ.im))
    (hpair : ∀ (σ : SL(2,ℤ)) (K0a K0b : VecIndex q → ℍ → (ℂ →L[ℝ] ℂ)) (C c Y : ℝ) (k : ℕ),
      IsCuspGradSplit b σ K0a K0b C c Y k →
      (IntegrableOn (gradPair b G K0a) ModularGroup.fdo ∧ ∫ τ in ModularGroup.fdo, gradPair b G K0a
          τ = 0) ∧
      (IntegrableOn (gradPair b G K0b) ModularGroup.fdo ∧ ∫ τ in ModularGroup.fdo, gradPair b G K0b
          τ = 0)) :
    TernaryThetaDomainPairing.AllCuspDecay (hypGradNorm (fun z => ∫ τ in ModularGroup.fdo,
      (wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) * kernelB b r z τ)) := by
  intro σ
  obtain ⟨K0a, K0b, C, c, Y, k, hsplit⟩ := kernel_cusp_grad_split (q := q) b σ
  obtain ⟨⟨hint0, hzero⟩, ⟨hint1, hone⟩⟩ := hpair σ K0a K0b C c Y k hsplit
  obtain ⟨hC, hc, hpa, hpb, hnear, hfar, -⟩ := hsplit
  obtain ⟨Be, c', hBe, hc', hGe'⟩ := hGe
  have hR := hGr
  choose B0 hB0 hb0 using fun r => hR r k
  choose B1 hB1 hb1 using fun r => hR r (k+1)
  set S : ℝ := ∑ r, (B0 r + B1 r) with hS
  have hSnn : 0 ≤ S := Finset.sum_nonneg fun r _ => add_nonneg (hB0 r) (hB1 r)
  obtain ⟨M, hM0, hM⟩ := pow_mul_exp_neg_le_aux (2 * k + 3) (a := c' / 2) (by positivity)
  set n : ℝ := (Fintype.card (VecIndex q) : ℝ) with hn
  set c2 : ℝ := min c (c' / 2) with hc2
  have hc2pos : 0 < c2 := lt_min hc (by positivity)
  set D : ℝ := 2 * C * S + 12 * C * Be * n * M with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨D * (volume ModularGroup.fdo).toReal, by positivity, c2, hc2pos, max Y 1, fun z hz => ?_⟩
  have hzY : Y ≤ z.im := le_trans (le_max_left _ _) hz
  have hz1 : 1 ≤ z.im := le_trans (le_max_right _ _) hz
  set y : ℝ := z.im with hy
  set Mf : ℍ → ℂ := fun z => ∫ τ in ModularGroup.fdo,
      (wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) * kernelB b r z τ with hMf
  -- smoothness and the invariance inequality
  have hcd : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (CompactQuotientGreen.coord Mf)
      CompactPoincareSeries.upper := by
    have := vecOp_contDiff b G hGc hGr
    have e : (fun z => ∫ τ in ModularGroup.fdo, (wB b τ : ℂ) * ∑ r, star (G r τ) *
        TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ) = Mf := by
      funext z; simp only [hMf, wB_eq_wtB, kernelB_eq_kernel]
    rwa [e] at this
  have hzup : (z : ℂ) ∈ CompactPoincareSeries.upper := z.im_pos
  have hcoe : PoincareSeries.mobius σ (z : ℂ) = ((σ • z : ℍ) : ℂ) := MobiusLaplacian.coe_mobius σ z
  have hmem : PoincareSeries.mobius σ (z : ℂ) ∈ CompactPoincareSeries.upper := mobius_mem_upper' σ
      hzup
  have hdiff : DifferentiableAt ℝ (CompactQuotientGreen.coord Mf) (PoincareSeries.mobius σ (z : ℂ))
      :=
    (hcd.contDiffAt (CompactEuclideanGreen.upper_open.mem_nhds hmem)).differentiableAt (by simp)
  have hinv := hyp_mobius_le σ (CompactQuotientGreen.coord Mf) hzup hdiff
  have hgoal : ‖hypGradNorm Mf (σ • z)‖ = (σ • z).im * ‖fderiv ℝ (CompactQuotientGreen.coord Mf) ((σ
      • z : ℍ) : ℂ)‖ := by
    rw [hypGradNorm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact mul_nonneg (σ • z).im_pos.le (norm_nonneg _)
  have himeq : (PoincareSeries.mobius σ (z : ℂ)).im = (σ • z).im := by rw [hcoe]; rfl
  rw [himeq] at hinv
  rw [← hcoe] at hgoal
  beta_reduce
  rw [hgoal]
  refine hinv.trans ?_
  -- the derivative of the cusp-conjugated operator
  set cc : VecIndex q → ℍ → ℂ := fun r τ => (wtB b τ : ℂ) * star (G r τ) with hcc
  have hcr : ∀ r, Continuous (cc r) ∧ ∀ m : ℕ, ∃ C : ℝ, ∀ τ : ℍ, 1/2 ≤ τ.im → τ.im ^ m * ‖cc r τ‖ ≤
      C :=
    fun r => wtB_star_rapid b (hGc r) (hGr r)
  have hΦ : CompactQuotientGreen.coord Mf ∘ PoincareSeries.mobius σ = fun x : ℂ => ∑ r : VecIndex q,
      ∫ τ in ModularGroup.fdo, cc r τ • CompactQuotientGreen.coord
        (fun p => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r p τ)
            (PoincareSeries.mobius σ x) := by
    funext x
    have hint : ∀ r : VecIndex q, IntegrableOn (fun τ => cc r τ • CompactQuotientGreen.coord
        (fun p => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r p τ)
            (PoincareSeries.mobius σ x))
        ModularGroup.fdo := by
      intro r
      have := vec_kernelB_integrable b G hGc hGr r (UpperHalfPlane.ofComplex (PoincareSeries.mobius
          σ x))
      refine this.congr_fun (fun τ _ => ?_) ModularGroup.isOpen_fdo.measurableSet
      simp only [hcc, CompactQuotientGreen.coord, smul_eq_mul, kernelB_eq_kernel]
    rw [Function.comp_apply, ← integral_finset_sum _ (fun r _ => hint r)]
    change (∫ τ in ModularGroup.fdo, (wtB b τ : ℂ) * ∑ r : VecIndex q, star (G r τ) *
      kernelB b r (UpperHalfPlane.ofComplex (PoincareSeries.mobius σ x)) τ) = _
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    simp only [hcc, Finset.mul_sum, smul_eq_mul, mul_assoc, CompactQuotientGreen.coord,
        kernelB_eq_kernel]
  have hDer : ∀ r : VecIndex q, HasFDerivAt (fun x : ℂ => ∫ τ in ModularGroup.fdo, cc r τ •
      CompactQuotientGreen.coord
        (fun p => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r p τ)
            (PoincareSeries.mobius σ x))
      (∫ τ in ModularGroup.fdo, cc r τ • kerD b σ r τ z) z ∧
      IntegrableOn (fun τ => cc r τ • kerD b σ r τ z) ModularGroup.fdo := by
    intro r
    have := hasFDerivAt_kernel_integral_mobius b (q*q) r σ (cc r) (hcr r).1 (hcr r).2 hzup
    simpa only [kerD, kernelB_eq_kernel] using this
  have hfd : fderiv ℝ (CompactQuotientGreen.coord Mf ∘ PoincareSeries.mobius σ) (z : ℂ) =
      ∫ τ in ModularGroup.fdo, gradPair b G (fun r τ => kerD b σ r τ z) τ := by
    rw [hΦ]
    refine (HasFDerivAt.fun_sum (fun r _ => (hDer r).1)).fderiv.trans ?_
    rw [← integral_finset_sum _ (fun r _ => (hDer r).2)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun τ =>
      (gradPair_eq_sum b G (fun r τ => kerD b σ r τ z) τ).symm)
  have hKint : IntegrableOn (gradPair b G (fun r τ => kerD b σ r τ z)) ModularGroup.fdo := by
    rw [show gradPair b G (fun r τ => kerD b σ r τ z) = fun τ => ∑ r : VecIndex q, cc r τ • kerD b σ
        r τ z from
      funext fun τ => gradPair_eq_sum b G _ τ]
    exact integrable_finsetSum _ fun r _ => (hDer r).2
  have hrem : fderiv ℝ (CompactQuotientGreen.coord Mf ∘ PoincareSeries.mobius σ) (z : ℂ) =
      ∫ τ in ModularGroup.fdo, gradPair b G (fun r τ => kerD b σ r τ z - K0a r τ - y • K0b r τ) τ :=
          by
    rw [hfd]
    rw [show (fun τ => gradPair b G (fun r τ => kerD b σ r τ z - K0a r τ - y • K0b r τ) τ) = fun τ
        =>
      gradPair b G (fun r τ => kerD b σ r τ z) τ - gradPair b G K0a τ - y • gradPair b G K0b τ from
      funext fun τ => gradPair_split b G _ K0a K0b y τ]
    rw [integral_sub (f := fun τ => gradPair b G (fun r τ => kerD b σ r τ z) τ - gradPair b G K0a τ)
      (g := fun τ => y • gradPair b G K0b τ) (hKint.sub hint0) (hint1.smul y),
      integral_sub hKint hint0, integral_smul, hzero, hone]
    simp
  rw [hrem]
  have hbd : ∀ τ ∈ ModularGroup.fdo, ‖y • gradPair b G
      (fun r τ => kerD b σ r τ z - K0a r τ - y • K0b r τ) τ‖ ≤ D * Real.exp (-c2 * y) := by
    intro τ hτ
    have hv := RapidPeterssonPairing.fdo_height hτ
    have hvp : 0 < τ.im := τ.im_pos
    have hw0 := wtB_nonneg b τ
    have hy0 : 0 ≤ y := by linarith
    rw [norm_smul, Real.norm_of_nonneg hy0]
    have hgp := norm_gradPair_le b G (fun r τ => kerD b σ r τ z - K0a r τ - y • K0b r τ) τ
    have hgp' : y * ‖gradPair b G (fun r τ => kerD b σ r τ z - K0a r τ - y • K0b r τ) τ‖ ≤
        wtB b τ * ∑ r : VecIndex q, ‖G r τ‖ * (y * ‖kerD b σ r τ z - K0a r τ - y • K0b r τ‖) := by
      calc _ ≤ y * (wtB b τ * ∑ r : VecIndex q, ‖G r τ‖ * ‖kerD b σ r τ z - K0a r τ - y • K0b r τ‖)
          :=
            mul_le_mul_of_nonneg_left hgp hy0
        _ = _ := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
    refine hgp'.trans ?_
    rcases le_or_gt τ.im y with hle | hlt
    · have hsum : ∑ r : VecIndex q, ‖G r τ‖ * (y * ‖kerD b σ r τ z - K0a r τ - y • K0b r τ‖) ≤
          ∑ r : VecIndex q, ‖G r τ‖ * (C * τ.im ^ k * Real.exp (-c * y)) :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hnear z hzY r τ hτ hle) (norm_nonneg
            _)
      have hterm : ∀ r, wtB b τ * (‖G r τ‖ * (C * τ.im ^ k * Real.exp (-c * y))) ≤
          2 * (B0 r + B1 r) * (C * Real.exp (-c * y)) := by
        intro r
        have e0 := hb0 r τ hv
        have e1 := hb1 r τ hv
        have hw := wtB_le b hv
        have hE : 0 ≤ C * Real.exp (-c * y) := by positivity
        have : wtB b τ * (τ.im ^ k * ‖G r τ‖) ≤ 2 * (B0 r + B1 r) := by
          have hn : 0 ≤ τ.im ^ k * ‖G r τ‖ := by positivity
          calc wtB b τ * (τ.im ^ k * ‖G r τ‖)
              ≤ 2 * (1 + τ.im) * (τ.im ^ k * ‖G r τ‖) :=
                mul_le_mul_of_nonneg_right hw hn
            _ = 2 * (τ.im ^ k * ‖G r τ‖ + τ.im ^ (k+1) * ‖G r τ‖) := by ring
            _ ≤ _ := by linarith
        calc wtB b τ * (‖G r τ‖ * (C * τ.im ^ k * Real.exp (-c * y)))
            = (wtB b τ * (τ.im ^ k * ‖G r τ‖)) * (C * Real.exp (-c * y)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right this hE
      have hexp : Real.exp (-c * y) ≤ Real.exp (-c2 * y) :=
        Real.exp_le_exp.mpr (by nlinarith [min_le_left c (c' / 2), show 0 ≤ y by linarith])
      calc wtB b τ * ∑ r : VecIndex q, ‖G r τ‖ * (y * ‖kerD b σ r τ z - K0a r τ - y • K0b r τ‖)
          ≤ wtB b τ * ∑ r, ‖G r τ‖ * (C * τ.im ^ k * Real.exp (-c * y)) :=
            mul_le_mul_of_nonneg_left hsum hw0
        _ = ∑ r, wtB b τ * (‖G r τ‖ * (C * τ.im ^ k * Real.exp (-c * y))) := by
            rw [Finset.mul_sum]
        _ ≤ ∑ r, 2 * (B0 r + B1 r) * (C * Real.exp (-c * y)) := Finset.sum_le_sum fun r _ => hterm r
        _ = 2 * C * S * Real.exp (-c * y) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum, ← hS]; ring
        _ ≤ D * Real.exp (-c2 * y) := by
            have : 2 * C * S * Real.exp (-c * y) ≤ 2 * C * S * Real.exp (-c2 * y) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
            have h2 : 0 ≤ 12 * C * Be * n * M * Real.exp (-c2 * y) := by positivity
            rw [hD]; nlinarith
    · have hv1 : 1 ≤ τ.im := by linarith
      have hker : ∀ r, y * ‖kerD b σ r τ z - K0a r τ - y • K0b r τ‖ ≤ 3 * C * τ.im ^ (2 * k + 2) :=
          by
        intro r
        have e1 := hfar z hzY r τ hτ hlt
        have e2 := hpa r τ hτ
        have e3 := hpb r τ hτ
        have p1 : (y * τ.im) ^ k ≤ τ.im ^ (2 * k + 2) := by
          calc (y * τ.im) ^ k ≤ (τ.im * τ.im) ^ k := by gcongr
            _ = τ.im ^ (2 * k) := by rw [← pow_two, ← pow_mul]
            _ ≤ τ.im ^ (2 * k + 2) := pow_le_pow_right₀ hv1 (by omega)
        have p3 : y * τ.im ^ k ≤ τ.im ^ (2 * k + 2) := by
          calc y * τ.im ^ k ≤ τ.im * τ.im ^ k := by gcongr
            _ = τ.im ^ (k + 1) := by ring
            _ ≤ τ.im ^ (2 * k + 2) := pow_le_pow_right₀ hv1 (by omega)
        have p4 : y * y * τ.im ^ k ≤ τ.im ^ (2 * k + 2) := by
          calc y * y * τ.im ^ k ≤ τ.im * τ.im * τ.im ^ k := by gcongr
            _ = τ.im ^ (k + 2) := by ring
            _ ≤ τ.im ^ (2 * k + 2) := pow_le_pow_right₀ hv1 (by omega)
        have hn2 : ‖kerD b σ r τ z - K0a r τ - y • K0b r τ‖ ≤
            ‖kerD b σ r τ z‖ + ‖K0a r τ‖ + y * ‖K0b r τ‖ := by
          refine (norm_sub_le _ _).trans ?_
          gcongr
          · exact norm_sub_le _ _
          · rw [norm_smul, Real.norm_of_nonneg hy0]
        calc y * ‖kerD b σ r τ z - K0a r τ - y • K0b r τ‖
            ≤ y * (‖kerD b σ r τ z‖ + ‖K0a r τ‖ + y * ‖K0b r τ‖) := mul_le_mul_of_nonneg_left hn2
                hy0
          _ = y * ‖kerD b σ r τ z‖ + y * ‖K0a r τ‖ + y * y * ‖K0b r τ‖ := by ring
          _ ≤ C * (y * τ.im) ^ k + y * (C * τ.im ^ k) + y * y * (C * τ.im ^ k) := by gcongr
          _ ≤ C * τ.im ^ (2 * k + 2) + C * τ.im ^ (2 * k + 2) + C * τ.im ^ (2 * k + 2) := by
              have := mul_le_mul_of_nonneg_left p3 hC
              have := mul_le_mul_of_nonneg_left p4 hC
              have := mul_le_mul_of_nonneg_left p1 hC
              nlinarith
          _ = 3 * C * τ.im ^ (2 * k + 2) := by ring
      have hw := wtB_le b hv
      have hw4 : wtB b τ ≤ 4 * τ.im := by linarith
      have hexpG : ∀ r, ‖G r τ‖ ≤ Be * (Real.exp (-(c' / 2) * y) * Real.exp (-(c' / 2) * τ.im)) :=
          by
        intro r
        refine (hGe' r τ hτ).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ hBe
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hsum : ∑ r : VecIndex q, ‖G r τ‖ * (y * ‖kerD b σ r τ z - K0a r τ - y • K0b r τ‖) ≤
          ∑ r : VecIndex q, (Be * (Real.exp (-(c' / 2) * y) * Real.exp (-(c' / 2) * τ.im))) *
            (3 * C * τ.im ^ (2 * k + 2)) :=
        Finset.sum_le_sum fun r _ => mul_le_mul (hexpG r) (hker r) (by positivity) (by positivity)
      have hM' := hM τ.im hvp.le
      have hc2le : Real.exp (-(c' / 2) * y) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr; nlinarith
      have hexp2 : Real.exp (-(c' / 2) * y) ≤ Real.exp (-c2 * y) :=
        Real.exp_le_exp.mpr (by nlinarith [min_le_right c (c' / 2), show 0 ≤ y by linarith])
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
      calc wtB b τ * ∑ r : VecIndex q, ‖G r τ‖ * (y * ‖kerD b σ r τ z - K0a r τ - y • K0b r τ‖)
          ≤ (4 * τ.im) * (n * ((Be * (Real.exp (-(c' / 2) * y) * Real.exp (-(c' / 2) * τ.im))) *
            (3 * C * τ.im ^ (2 * k + 2)))) :=
            mul_le_mul hw4 hsum (Finset.sum_nonneg fun r _ => by positivity) (by positivity)
        _ = (12 * C * Be * n) * (τ.im ^ (2 * k + 3) * Real.exp (-(c' / 2) * τ.im)) *
              Real.exp (-(c' / 2) * y) := by ring
        _ ≤ (12 * C * Be * n) * M * Real.exp (-(c' / 2) * y) := by
            gcongr
        _ ≤ (12 * C * Be * n * M) * Real.exp (-c2 * y) := by
            have : 0 ≤ 12 * C * Be * n * M := by positivity
            nlinarith [mul_le_mul_of_nonneg_left hexp2 this]
        _ ≤ D * Real.exp (-c2 * y) := by
            have : 0 ≤ Real.exp (-c2 * y) := (Real.exp_pos _).le
            have : 0 ≤ 2 * C * S := by positivity
            rw [hD]; nlinarith
  have := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := volume) (s := ModularGroup.fdo)
    (C := D * Real.exp (-c2 * y)) HyperbolicQuotient.volume_fdo_lt_top
    (f := fun τ => y • gradPair b G (fun r τ => kerD b σ r τ z - K0a r τ - y • K0b r τ) τ) hbd
  rw [integral_smul, norm_smul, Real.norm_of_nonneg (by linarith)] at this
  calc _ ≤ _ := this
    _ = _ := by simp only [Measure.real]; ring

/-- **EQ-D2c (gradient decay).**  The hyperbolic gradient of `Mvec b F` decays at every cusp. -/
theorem Mvec_hypGradNorm_decay (b : Bool) {F : ℍ → ℂ} (hF : IsRegTest q F)
    (hev : ∃ lam : ℂ, lam ≠ 0 ∧ CompactQuotientGreen.Delta (Mvec (q := q) b F) = lam • Mvec (q := q)
        b F) :
    TernaryThetaDomainPairing.AllCuspDecay (hypGradNorm (Mvec (q := q) b F)) := by
  have := vecOp_hypGradDecay b (shintaniVec (q := q) b F) (shintaniVec_continuous b hF.2)
    (shintaniVec_rapid b hF.2) (shintaniVec_expDecay b hF.2)
    (fun σ K0a K0b C c Y k h => kernel_cusp_grad_pairing_zero b hF hev σ K0a K0b C c Y k h)
  rwa [show (fun z => ∫ τ in ModularGroup.fdo, (wtB b τ : ℂ) * ∑ r : VecIndex q,
      star (shintaniVec (q := q) b F r τ) * kernelB b r z τ) = Mvec (q := q) b F from
    funext fun z => (Mvec_eq_integral_B b F z).symm] at this

/-- A continuous function with cusp decay is integrable over the principal domain. -/
theorem integrable_domain_of_decay {h : ℍ → ℂ} (hc : Continuous h)
    (hd : TernaryThetaDomainPairing.AllCuspDecay h) :
    Integrable h (volume.restrict (domain (q*q))) := by
  have := FiniteTileDecayPairing.integrable (q*q) h (fun _ => (1 : ℂ)) hc continuous_const hd 0
    (by
      intro σ
      exact ⟨1, zero_le_one, fun z _ => by simp⟩)
  refine this.norm.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  simp

/-- **Green: the Laplacian of a test function integrates to `0` over the principal domain.** -/
theorem integral_Delta_testFun {F : ℍ → ℂ} (hF : IsTestFun (q := q) F) :
    (∫ z in domain (q*q), CompactQuotientGreen.Delta F z) = 0 := by
  obtain ⟨hsm, hinv, hd0, hdΔ, hdg⟩ := hF
  set μ := volume.restrict (domain (q*q)) with hμ
  have hFc : Continuous F := CompactQuotientGreen.continuous_of_coord hsm.continuousOn
  have hsm2 : ContDiffOn ℝ 2 (CompactQuotientGreen.coord F) CompactPoincareSeries.upper :=
    hsm.of_le (by simp)
  have hΔc := CompactQuotientGreen.continuous_Delta hsm2
  have hgc := continuous_hypGradNorm hsm
  -- bound on scaled derivatives
  have hsd : ∀ v : ℂ, ‖v‖ = 1 → Integrable (HyperbolicProductBounds.scaledDerivative F v) μ := by
    intro v hv
    have hint := integrable_domain_of_decay (q := q) hgc hdg
    have hcont : Continuous (HyperbolicProductBounds.scaledDerivative F v) := by
      have h1 : ContinuousOn (fderiv ℝ (CompactQuotientGreen.coord F)) CompactPoincareSeries.upper
          :=
        hsm.continuousOn_fderiv_of_isOpen CompactEuclideanGreen.upper_open (by simp)
      have h2 : Continuous (fun z : ℍ => fderiv ℝ (CompactQuotientGreen.coord F) (z : ℂ)) :=
        h1.comp_continuous UpperHalfPlane.continuous_coe (fun z => z.im_pos)
      unfold HyperbolicProductBounds.scaledDerivative CompactEuclideanGreen.D
      fun_prop
    refine hint.norm.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    have := CutoffJet.norm_D_le (CompactQuotientGreen.coord F) v z
    simp only [HyperbolicProductBounds.scaledDerivative, hypGradNorm, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos z.im_pos, hv, mul_one] at this ⊢
    simp only [CompactEuclideanGreen.D] at this ⊢
    exact mul_le_mul_of_nonneg_left (this.trans (le_abs_self _)) z.im_pos.le
  have h0 : Integrable (fun z => star ((fun _ : ℍ => (1 : ℂ)) z) * F z) μ := by
    simpa using integrable_domain_of_decay (q := q) hFc hd0
  have hL : Integrable (fun z => star ((fun _ : ℍ => (1 : ℂ)) z) * CompactQuotientGreen.Delta F z) μ
      := by
    simpa using integrable_domain_of_decay (q := q) hΔc hdΔ
  have h1 : Integrable (fun z => star ((fun _ : ℍ => (1 : ℂ)) z) *
      HyperbolicProductBounds.scaledDerivative F 1 z) μ := by simpa using hsd 1 (by simp)
  have hI : Integrable (fun z => star ((fun _ : ℍ => (1 : ℂ)) z) *
      HyperbolicProductBounds.scaledDerivative F Complex.I z) μ := by simpa using hsd Complex.I (by
                                                                       simp)
  have hLt := CutoffGreenLimit.integral_Delta_cutoff_tendsto F (fun _ => (1 : ℂ)) μ hsm
    continuous_const h0 hL h1 hI
  have hinv' : ∀ g : group (q*q), ∀ z, F (g • z) = F z := by
    rintro ⟨g, a, ha, rfl⟩ z
    have := hinv (⟨effectiveProjection a, ?_⟩ : effectiveGamma0 (q*q)) z
    · exact this
    · exact ⟨a, (Gamma_mem.mp ha).2.2.1, rfl⟩
  have hz : Tendsto (fun Y : ℝ => ∫ z, star ((fun _ : ℍ => (1 : ℂ)) z) *
      CompactQuotientGreen.Delta (fun w => ModularHeightCutoff.cutoff Y w * F w) z ∂μ) atTop (nhds
          0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (3:ℝ)] with Y hY
    have h := SubgroupCutoffGreen.green (group (q*q)) hY F (fun _ => (1 : ℂ))
      hsm (contDiffOn_const) hinv' (fun _ _ => rfl)
    have hD1 : ∀ z, CompactQuotientGreen.Delta (fun _ : ℍ => (1 : ℂ)) z = 0 := by
      intro z
      change CompactEuclideanGreen.hypLap (fun _ : ℂ => (1 : ℂ)) z = 0
      simp [CompactEuclideanGreen.hypLap, LaplacianProduct.lap_const]
    have h3 := h.2.2
    simp only [hD1, map_zero, mul_zero, integral_zero] at h3
    simp only [hμ, star_one, one_mul]
    exact (by simpa using h3.symm : (0:ℂ) = ∫ z in subgroupDomain (group (q*q)), _)
  have := tendsto_nhds_unique hLt hz
  simpa [hμ] using this

/-- `ΔF` is again a regular representative for a regular test function `F` (Green: `∫_{domain} ΔF =
0`). -/
theorem regularRep_Delta {F : ℍ → ℂ} (hF : IsRegTest q F) :
    RegularRep q (CompactQuotientGreen.Delta F) := by
  obtain ⟨hT, -⟩ := hF
  have hΔc := CompactQuotientGreen.continuous_Delta (hT.1.of_le (by simp))
  refine ⟨hΔc, hT.2.2.2.1, ?_, ?_⟩
  · exact (integrable_domain_of_decay hΔc hT.2.2.2.1).norm.mono' (hΔc.star.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z => by simp)
  · simp only [Complex.star_def]
    rw [integral_conj, integral_Delta_testFun hT]; simp

/-- **(leaf)** `ΔF` is again a *cuspidal* regular representative for `F` a regular test
function:
`Γ₀(q²)`-invariance of `ΔF` (`Δ` commutes with `SL₂(ℝ)`), and the horocycle mean `m_σ(y) = ∫₀^{q²}
F(σ•(x+iy)) dx`
vanishes identically, so `∫ ΔF(σ•(x+iy)) dx = -y²(m_σ'' + ∂ₓ-periodic term) = 0` (differentiation
under the integral,
using the exponential decay of `F`, `ΔF`, `hypGradNorm F` at all cusps). -/
theorem cuspRegularRep_Delta {F : ℍ → ℂ} (hF : IsRegTest q F) :
    CuspRegularRep q (CompactQuotientGreen.Delta F) := by
  have hsm : ContDiffOn ℝ ∞ (CompactQuotientGreen.coord F) CompactPoincareSeries.upper := hF.1.1
  refine ⟨regularRep_Delta hF, ?_, ?_⟩
  · intro γ hγ z
    have := Period.Delta_comp_smul γ (hsm.of_le (by simp)) z
    have hfun : (fun w => F (γ • w)) = F := funext (hF.2.gamma0_inv γ hγ)
    rw [hfun] at this
    exact this.symm
  · intro σ y hy
    exact Delta_horocycle_mean_zero (q*q) hsm hF.2.gamma0_inv σ (hF.2.cusp_mean σ) y hy

/-- Coefficient data for the `τ`-integral defining `Mvec`: `τ ↦ wB b τ · conj (θ*F)_r(τ)` is
continuous and
rapidly decaying on `Im τ ≥ 1/2` (for a regular representative `F`). -/
theorem wB_coeff_data (b : Bool) {F : ℍ → ℂ} (hF : RegularRep q F) (r : VecIndex q) :
    Continuous (fun τ : ℍ => (wB b τ : ℂ) * star (shintaniVec (q := q) b F r τ)) ∧
    ∀ m : ℕ, ∃ C : ℝ, ∀ τ : ℍ, 1/2 ≤ τ.im →
      τ.im ^ m * ‖(wB b τ : ℂ) * star (shintaniVec (q := q) b F r τ)‖ ≤ C := by
  have hw : ∀ τ : ℍ, 1/2 ≤ τ.im → 0 ≤ wB b τ ∧ wB b τ ≤ 2 + τ.im := by
    intro τ hτ
    have hs := Real.sqrt_pos.mpr τ.im_pos
    have hsq := Real.sq_sqrt τ.im_pos.le
    have h2 : (1/2:ℝ) ≤ Real.sqrt τ.im := by nlinarith
    cases b
    · simp only [wB, AffineCompactAdjoint.evenWeight, Bool.false_eq_true, if_false]
      exact ⟨hs.le, by nlinarith⟩
    · simp only [wB, AffineCompactAdjoint.oddWeight, if_true]
      refine ⟨(inv_pos.2 hs).le, ?_⟩
      have : (Real.sqrt τ.im)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ hs (by norm_num)]; linarith
      linarith [τ.im_pos]
  refine ⟨?_, fun m => ?_⟩
  · have hw : Continuous (fun τ : ℍ => (wB b τ : ℂ)) := by
      refine Complex.continuous_ofReal.comp ?_
      cases b
      · exact AffineCompactAdjoint.continuous_evenWeight
      · exact AffineCompactAdjoint.continuous_oddWeight
    exact hw.mul (shintaniVec_continuous b hF r).star
  · obtain ⟨C1, hC1, h1⟩ := shintaniVec_rapid b hF r m
    obtain ⟨C2, hC2, h2⟩ := shintaniVec_rapid b hF r (m+1)
    refine ⟨2 * C1 + C2, fun τ hτ => ?_⟩
    obtain ⟨hw0, hw1⟩ := hw τ hτ
    have e : ‖(wB b τ : ℂ) * star (shintaniVec (q := q) b F r τ)‖ = wB b τ * ‖shintaniVec (q := q) b
        F r τ‖ := by
      simp [norm_mul, Complex.norm_real, abs_of_nonneg hw0]
    rw [e]
    have a1 := h1 τ hτ
    have a2 := h2 τ hτ
    have hy := τ.im_pos
    calc τ.im ^ m * (wB b τ * ‖shintaniVec (q := q) b F r τ‖)
        ≤ τ.im ^ m * ((2 + τ.im) * ‖shintaniVec (q := q) b F r τ‖) := by gcongr
      _ = 2 * (τ.im ^ m * ‖shintaniVec (q := q) b F r τ‖) + τ.im ^ (m+1) * ‖shintaniVec (q := q) b F
          r τ‖ := by ring
      _ ≤ 2 * C1 + C2 := by linarith

/-- **`Δ` under the `fdo`-integral against the projected kernel.**  For a continuous, rapidly
decaying coefficient
`c`, `Δ_x ∫_{fdo} c(τ) Θ(x,τ) = ∫_{fdo} c(τ) Δ_x Θ(x,τ)` at every point of the upper half plane, and
the right
integrand is integrable.  (Two applications of `fderiv_fderiv_integral`, dominated by
`kernel_zjet_bound`.) -/
theorem hypLap_kernel_integral (b : Bool) (r : VecIndex q) (c : ℍ → ℂ) (hc : Continuous c)
    (hrap : ∀ m : ℕ, ∃ C : ℝ, ∀ τ : ℍ, 1/2 ≤ τ.im → τ.im ^ m * ‖c τ‖ ≤ C) {x : ℂ}
    (hx : x ∈ CompactPoincareSeries.upper) :
    CompactEuclideanGreen.hypLap (fun x : ℂ => ∫ τ in ModularGroup.fdo, c τ *
      CompactQuotientGreen.coord (fun p => TernaryThetaAffineProjectedKernelDifferential.kernel b
          (q*q) r p τ) x) x =
      ∫ τ in ModularGroup.fdo, c τ * CompactEuclideanGreen.hypLap (CompactQuotientGreen.coord
        (fun p => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r p τ)) x ∧
    MeasureTheory.IntegrableOn (fun τ => c τ * CompactEuclideanGreen.hypLap
        (CompactQuotientGreen.coord
        (fun p => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r p τ)) x)
            ModularGroup.fdo := by
  have hup : IsOpen CompactPoincareSeries.upper := isOpen_lt continuous_const Complex.continuous_im
  set g : ℍ → ℂ → ℂ := fun τ => CompactQuotientGreen.coord
    (fun p => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r p τ) with hg
  have hsm : ∀ τ : ℍ, ContDiffOn ℝ 2 (g τ) CompactPoincareSeries.upper := fun τ =>
    ((TernaryThetaAffineProjectedKernelDifferential.smooth b (q*q) r τ).of_le
      (by simp))
  have hmain := hypLap_integral (μ := MeasureTheory.volume.restrict ModularGroup.fdo) hup
    (f := fun x τ => c τ • g τ x) ?_ ?_ ?_ hx
  · have hcongr : ∀ τ : ℍ, CompactEuclideanGreen.hypLap (fun x => c τ * g τ x) x =
        c τ * CompactEuclideanGreen.hypLap (g τ) x := fun τ =>
      LaplacianProduct.hypLap_const_mul ((hsm τ).contDiffAt (hup.mem_nhds hx)) (c τ)
    refine ⟨?_, ?_⟩
    · simp only [smul_eq_mul, hcongr] at hmain
      exact hmain.1
    · simp only [smul_eq_mul, hcongr] at hmain
      exact hmain.2
  · intro y hy
    refine Continuous.aestronglyMeasurable (hc.mul ?_)
    exact (TernaryThetaAffineProjectedDoubleIntegral.continuous_kernel b (q*q) r).comp
      (f := fun τ : ℍ => (UpperHalfPlane.ofComplex y, τ)) (continuous_const.prodMk continuous_id)
  · exact Filter.Eventually.of_forall fun τ => (hsm τ).const_smul (c τ)
  · intro x₀ hx₀
    obtain ⟨ε0, hε0, hball⟩ := Metric.isOpen_iff.1 hup x₀ hx₀
    refine ⟨ε0/2, by positivity, (Metric.ball_subset_ball (by linarith)).trans hball, fun k hk =>
                      ?_⟩
    have hKc : IsCompact (Metric.closedBall x₀ (ε0/2)) := isCompact_closedBall _ _
    have hKs : Metric.closedBall x₀ (ε0/2) ⊆ CompactPoincareSeries.upper :=
      (Metric.closedBall_subset_ball (by linarith)).trans hball
    obtain ⟨C, hC, m, hm⟩ := kernel_zjet_bound b r k hKc hKs
    obtain ⟨C', hC'⟩ := hrap m
    refine ⟨fun _ => C * C', MeasureTheory.integrableOn_const
      HyperbolicQuotient.volume_fdo_lt_top.ne, ?_⟩
    filter_upwards [MeasureTheory.ae_restrict_mem ModularGroup.isOpen_fdo.measurableSet] with τ hτ x
        hx
    have hy := RapidPeterssonPairing.fdo_height hτ
    have hxs : x ∈ CompactPoincareSeries.upper := hball (Metric.ball_subset_ball (by linarith) hx)
    have hcd : ContDiffAt ℝ k (g τ) x :=
      ((hsm τ).contDiffAt (hup.mem_nhds hxs)).of_le (by exact_mod_cast hk)
    have hxK : x ∈ Metric.closedBall x₀ (ε0/2) := Metric.ball_subset_closedBall hx
    have h1 := hm τ hy x hxK
    have h2 := hC' τ hy
    change ‖iteratedFDeriv ℝ k (fun x => c τ • g τ x) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' hcd, norm_smul]
    calc ‖c τ‖ * ‖iteratedFDeriv ℝ k (g τ) x‖
        ≤ ‖c τ‖ * (C * τ.im ^ m) := by gcongr
      _ = C * (τ.im ^ m * ‖c τ‖) := by ring
      _ ≤ C * C' := by gcongr

/-- **EQ-Δ1a (differentiation under the integral).**  For a regular test function `F`,
`Δ_z ∫_{fdo} w Σ_r conj(θ*F_r) Θ_r(z,τ) = ∫_{fdo} w Σ_r conj(θ*F_r) Δ_zΘ_r(z,τ)`.  Domination: `θ*F`
rapidly decaying
(EQ-D1) and polynomial growth of the `z`-jets of `Θ` (`kernel_zjet_bound`).  (Hypothesis `IsRegTest`
rather than
`IsTestFun`: without vanishing mean `θ*F` is not rapidly decaying and the integral need not
converge.) -/
theorem Delta_Mvec_integral (b : Bool) {F : ℍ → ℂ} (hF : IsRegTest q F) (z : ℍ) :
    CompactQuotientGreen.Delta (Mvec (q := q) b F) z = ∫ τ in ModularGroup.fdo, (wB b τ : ℂ) *
      ∑ r, star (shintaniVec (q := q) b F r τ) *
        CompactQuotientGreen.Delta
          (fun p => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r p τ) z := by
  have hup : IsOpen CompactPoincareSeries.upper := isOpen_lt continuous_const Complex.continuous_im
  have hz : (z : ℂ) ∈ CompactPoincareSeries.upper := z.im_pos
  set c : VecIndex q → ℍ → ℂ := fun r τ => (wB b τ : ℂ) * star (shintaniVec (q := q) b F r τ) with
      hc
  have hint : ∀ z' : ℍ, ∀ r, MeasureTheory.IntegrableOn (fun τ => c r τ *
      TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z' τ) ModularGroup.fdo := by
    intro z' r
    exact TernaryThetaAffineProjectedInverseConvergence.component_integrable b (q*q) r _
      (shintaniVec_continuous b hF.2 r) (shintaniVec_rapid b hF.2 r) z'
  have heq : CompactQuotientGreen.coord (Mvec (q := q) b F) = fun x : ℂ => ∑ r : VecIndex q,
      ∫ τ in ModularGroup.fdo, c r τ * CompactQuotientGreen.coord
        (fun p => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r p τ) x := by
    funext x
    unfold CompactQuotientGreen.coord
    rw [Mvec_eq_integral, ← MeasureTheory.integral_finset_sum _ (fun r _ => hint _ r)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    simp only [hc, Finset.mul_sum, mul_assoc]
  have hcont : ∀ r, Continuous (c r) := fun r => (wB_coeff_data b hF.2 r).1
  have hrap : ∀ r, ∀ m : ℕ, ∃ C : ℝ, ∀ τ : ℍ, 1/2 ≤ τ.im → τ.im ^ m * ‖c r τ‖ ≤ C :=
    fun r => (wB_coeff_data b hF.2 r).2
  have hK := fun r => hypLap_kernel_integral b r (c r) (hcont r) (hrap r) hz
  unfold CompactQuotientGreen.Delta
  rw [heq, CompactPoincareLaplacian.hypLap_sum]
  · simp_rw [fun r => (hK r).1]
    rw [← MeasureTheory.integral_finset_sum _ (fun r _ => (hK r).2)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    simp only [hc, Finset.mul_sum, mul_assoc, CompactQuotientGreen.Delta]
  · intro r _
    exact ((contDiffOn_kernel_integral b r (c r) (hcont r) (hrap r)).contDiffAt (hup.mem_nhds
        hz)).of_le
      (by simp)

/-- τ-jets of the projected kernel are bounded on `Im τ ≥ 1/2` for fixed `z` (generalises
`TernaryThetaAffineProjectedInverseConvergence.raw_bound` to all jet orders). -/
theorem kernelJet_tau_bound (odd : Bool) (r : VecIndex q) (z : ℍ) (j k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ τ : ℍ, 1/2 ≤ τ.im →
      ‖TernaryThetaAffineProjectedRegularity.kernelJet odd (q*q) r z j k (τ.re, τ.im)‖ ≤ B := by
  have h (s : VecIndex q) : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℍ, 1/2 ≤ τ.im → (1:ℝ) * ‖PlaneJetSeries.sumJet
      (TernaryThetaRectangularTauJets.jet odd (TernaryThetaAffineCoordinates.width (q*q))
          (TernaryThetaAffineCoordinates.period (q*q)) s
        (TernaryThetaSelectedDilation.halfSource z)) j k (τ.re, τ.im)‖ ≤ C := by
    obtain ⟨C, hC, t, hb⟩ := TernaryThetaHalfJetEnvelope.sumJet_bound odd
        (TernaryThetaAffineCoordinates.width (q*q)) (TernaryThetaAffineCoordinates.period (q*q)) s
      (by norm_num : (0:ℝ) < 1/2) j k
    refine ⟨C * ‖TernaryThetaHalfComponentIntegrability.evenKernel
        (TernaryThetaAffineCoordinates.width (q*q)) (TernaryThetaAffineCoordinates.period (q*q)) s z
        t‖,
      mul_nonneg hC (norm_nonneg _), ?_⟩
    intro τ hτ
    simpa only [one_mul] using hb z (τ.re, τ.im) hτ
  choose B hB hb using h
  refine ⟨‖(Fintype.card (TernaryThetaAffineSourceSpace.image (q*q)) : ℂ)⁻¹‖ *
      ∑ g : TernaryThetaAffineSourceSpace.image (q*q), B (g.val r),
    mul_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun g _ => hB (g.val r))), ?_⟩
  intro τ hτ
  change ‖(Fintype.card (TernaryThetaAffineSourceSpace.image (q*q)) : ℂ)⁻¹ * ∑ g :
      TernaryThetaAffineSourceSpace.image (q*q), _‖ ≤ _
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum (fun g _ => by simpa only [one_mul] using hb (g.val r) τ hτ)

/-- τ-jets of the projected kernel are continuous in `τ`. -/
theorem continuous_kernelJet_tau (odd : Bool) (r : VecIndex q) (z : ℍ) (j k : ℕ) :
    Continuous (fun τ : ℍ =>
      TernaryThetaAffineProjectedRegularity.kernelJet odd (q*q) r z j k (τ.re, τ.im)) := by
  rw [continuous_iff_continuousAt]
  intro τ
  have h := (TernaryThetaAffineProjectedRegularity.kernelJet_derivatives odd (q*q) r z j k
    (τ.re, τ.im) τ.im_pos).continuousAt
  exact h.comp (f := fun τ : ℍ => (τ.re, τ.im))
    (UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im).continuousAt

/-- Exact polynomial form of the `τ`-Laplacian of the projected kernel in terms of its τ-jets. -/
theorem weightedDelta_kernel_form (b : Bool) (r : VecIndex q) (z τ : ℍ) :
    TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight b)
        (fun t => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z t) τ =
      (if b then OddSqrtProductDifferential.value τ.im else (Real.sqrt τ.im : ℂ)) *
        (-(τ.im : ℂ)^2 * (TernaryThetaAffineProjectedRegularity.kernelJet b (q*q) r z 2 0 (τ.re,
            τ.im) +
            TernaryThetaAffineProjectedRegularity.kernelJet b (q*q) r z 0 2 (τ.re, τ.im)) +
          (if b then -Complex.I/2 else Complex.I/2) * (τ.im : ℂ) *
            TernaryThetaAffineProjectedRegularity.kernelJet b (q*q) r z 1 0 (τ.re, τ.im) +
          (if b then -5/2 else -3/2 : ℂ) * (τ.im : ℂ) *
            TernaryThetaAffineProjectedRegularity.kernelJet b (q*q) r z 0 1 (τ.re, τ.im)) := by
  cases b
  · simp only [TernaryThetaHalfSummandDifferential.weight,
      TernaryThetaAffineProjectedKernelDifferential.kernel, Bool.false_eq_true, if_false]
    rw [TernaryThetaAffineProjectedLiftDifferential.even_kernel_formula]
    ring
  · simp only [TernaryThetaHalfSummandDifferential.weight,
      TernaryThetaAffineProjectedKernelDifferential.kernel, if_true]
    rw [TernaryThetaAffineProjectedLiftDifferential.odd_kernel_formula]
    ring

private lemma poly_aux (a u v s t c1 c2 E : ℂ) (y B : ℝ) (hy : 1/2 ≤ y) (ha : ‖a‖ ≤ 8*y^2) (hB : 0 ≤
    B)
    (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) (hs : ‖s‖ ≤ B) (ht : ‖t‖ ≤ B) (h1 : ‖c1‖ ≤ 1) (h2 : ‖c2‖ ≤ 3)
    (hE : E = a * (-(y:ℂ)^2 * (u+v) + c1 * (y:ℂ) * s + c2 * (y:ℂ) * t)) : ‖E‖ ≤ 112 * B * y^4 := by
  have hy0 : 0 < y := by linarith
  have hyn : ‖(y:ℂ)‖ = y := by simp [abs_of_pos hy0]
  have e1 : ‖-(y:ℂ)^2 * (u+v)‖ ≤ y^2 * (2*B) := by
    rw [norm_mul, norm_neg, norm_pow, hyn]
    gcongr
    exact (norm_add_le u v).trans (by linarith)
  have e2 : ‖c1 * (y:ℂ) * s‖ ≤ 1 * y * B := by
    rw [norm_mul, norm_mul, hyn]
    gcongr
  have e3 : ‖c2 * (y:ℂ) * t‖ ≤ 3 * y * B := by
    rw [norm_mul, norm_mul, hyn]
    gcongr
  have hin : ‖-(y:ℂ)^2 * (u+v) + c1 * (y:ℂ) * s + c2 * (y:ℂ) * t‖ ≤ 2*B*y^2 + 4*B*y := by
    refine (norm_add₃_le).trans ?_
    nlinarith
  have h34 : y^3 ≤ 2*y^4 := by nlinarith [mul_nonneg (pow_pos hy0 3).le (by linarith : 0 ≤ 2*y-1)]
  have h23 : y^2 ≤ 2*y^3 := by nlinarith [mul_nonneg (pow_pos hy0 2).le (by linarith : 0 ≤ 2*y-1)]
  rw [hE, norm_mul]
  calc ‖a‖ * ‖-(y:ℂ)^2 * (u+v) + c1 * (y:ℂ) * s + c2 * (y:ℂ) * t‖
      ≤ (8*y^2) * (2*B*y^2 + 4*B*y) := mul_le_mul ha hin (norm_nonneg _) (by positivity)
    _ = 16*B*y^4 + 32*B*y^3 := by ring
    _ ≤ 112 * B * y^4 := by
      nlinarith [mul_le_mul_of_nonneg_left h34 hB, mul_le_mul_of_nonneg_left h23 hB,
        mul_nonneg hB (pow_pos hy0 4).le]

/-- Polynomial growth in `Im τ` of the `τ`-Laplacian of the projected kernel. -/
theorem weightedDelta_kernel_bound (b : Bool) (r : VecIndex q) (z : ℍ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℍ, 1/2 ≤ τ.im →
      ‖TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight b)
        (fun t => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z t) τ‖ ≤ C * τ.im
            ^ 4 := by
  obtain ⟨B1, hB1, h1⟩ := kernelJet_tau_bound b r z 2 0
  obtain ⟨B2, hB2, h2⟩ := kernelJet_tau_bound b r z 0 2
  obtain ⟨B3, hB3, h3⟩ := kernelJet_tau_bound b r z 1 0
  obtain ⟨B4, hB4, h4⟩ := kernelJet_tau_bound b r z 0 1
  set B := max (max B1 B2) (max B3 B4) with hB
  have hB0 : 0 ≤ B := le_trans hB1 (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨112 * B, by positivity, fun τ hτ => ?_⟩
  have hy0 := τ.im_pos
  have hs : (1/2:ℝ) ≤ Real.sqrt τ.im := by
    rw [show (1/2:ℝ) = Real.sqrt (1/4) by
      rw [show (1/4:ℝ) = (1/2)^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsq := Real.sq_sqrt hy0.le
  have h23 : τ.im ≤ 2 * τ.im ^ 2 := by nlinarith
  have ha : ‖(if b then OddSqrtProductDifferential.value τ.im else (Real.sqrt τ.im : ℂ))‖ ≤ 8 *
      τ.im^2 := by
    cases b
    · simp only [Bool.false_eq_true, if_false, Complex.norm_real, Real.norm_of_nonneg
        (Real.sqrt_nonneg _)]
      nlinarith [Real.sqrt_nonneg τ.im]
    · simp only [if_true, OddSqrtProductDifferential.value, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hy0.le]
      nlinarith [Real.sqrt_nonneg τ.im]
  have hc1 : ‖(if b then -Complex.I/2 else Complex.I/2 : ℂ)‖ ≤ 1 := by
    cases b <;> simp <;> norm_num
  have hc2 : ‖(if b then -5/2 else -3/2 : ℂ)‖ ≤ 3 := by
    cases b <;> simp <;> norm_num
  exact poly_aux _ _ _ _ _ _ _ _ τ.im B hτ ha hB0
    ((h1 τ hτ).trans (le_trans (le_max_left _ _) (le_max_left _ _)))
    ((h2 τ hτ).trans (le_trans (le_max_right _ _) (le_max_left _ _)))
    ((h3 τ hτ).trans (le_trans (le_max_left _ _) (le_max_right _ _)))
    ((h4 τ hτ).trans (le_trans (le_max_right _ _) (le_max_right _ _))) hc1 hc2
    (weightedDelta_kernel_form b r z τ)

/-- Continuity in `τ` of the `τ`-Laplacian of the projected kernel. -/
theorem continuous_weightedDelta_kernel (b : Bool) (r : VecIndex q) (z : ℍ) :
    Continuous (fun τ : ℍ => TernaryThetaKernelDifferential.weightedDelta
      (TernaryThetaHalfSummandDifferential.weight b)
      (fun t => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z t) τ) := by
  simp_rw [weightedDelta_kernel_form b r z]
  have hy : Continuous (fun τ : ℍ => (τ.im : ℂ)) := Complex.continuous_ofReal.comp
      UpperHalfPlane.continuous_im
  have hs : Continuous (fun τ : ℍ => (Real.sqrt τ.im : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp UpperHalfPlane.continuous_im)
  have ha : Continuous (fun τ : ℍ => (if b then OddSqrtProductDifferential.value τ.im else
      (Real.sqrt τ.im : ℂ))) := by
    cases b
    · simp only [Bool.false_eq_true, if_false]; exact hs
    · simp only [if_true, OddSqrtProductDifferential.value]; exact hy.mul hs
  have J := fun j k => continuous_kernelJet_tau b r z j k
  exact ha.mul ((((hy.pow 2).neg.mul ((J 2 0).add (J 0 2))).add (continuous_const.mul hy |>.mul (J 1
      0))).add
    (continuous_const.mul hy |>.mul (J 0 1)))

/-- Integrability of the pairing of a regular representative's Shintani lift against the projected
kernel. -/
theorem integrableOn_wB_shintani_kernel (b : Bool) {G : ℍ → ℂ} (hG : RegularRep q G) (r : VecIndex
    q) (z : ℍ) :
    IntegrableOn (fun τ => (wB b τ : ℂ) * star (shintaniVec (q := q) b G r τ) *
      TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ) ModularGroup.fdo := by
  have hw : ∀ τ, wB b τ = RapidPeterssonPairing.weight b τ := by intro τ; cases b <;> rfl
  simp only [hw]
  exact TernaryThetaAffineProjectedInverseConvergence.component_integrable b (q*q) r _
    (shintaniVec_continuous b hG r) (shintaniVec_rapid b hG r) z

/-- A continuous test function is continuous as a function on `ℍ`. -/
theorem IsTestFun.continuous {F : ℍ → ℂ} (hF : IsTestFun (q := q) F) : Continuous F := by
  have : F = CompactQuotientGreen.coord F ∘ (fun z : ℍ => (z : ℂ)) := by
    funext z; simp [CompactQuotientGreen.coord, UpperHalfPlane.ofComplex_apply]
  rw [this]
  exact hF.1.continuousOn.comp_continuous UpperHalfPlane.continuous_coe (fun z => z.im_pos)

/-- Conjugation commutes with the hyperbolic Laplacian. -/
theorem Delta_star (f : ℍ → ℂ) (z : ℍ) :
    CompactQuotientGreen.Delta (fun w => star (f w)) z = star (CompactQuotientGreen.Delta f z) := by
  unfold CompactQuotientGreen.Delta CompactEuclideanGreen.hypLap
  have : CompactQuotientGreen.coord (fun w => star (f w)) =
      fun w => (starRingEnd ℂ) (CompactQuotientGreen.coord f w) := rfl
  rw [this, LaplacianProduct.lap_star]
  simp [Complex.star_def]

/-- Continuity of the scaled derivatives of a smooth function. -/
theorem continuous_scaledDerivative {H : ℍ → ℂ}
    (hsm : ContDiffOn ℝ ∞ (CompactQuotientGreen.coord H) CompactPoincareSeries.upper) (v : ℂ) :
    Continuous (HyperbolicProductBounds.scaledDerivative H v) := by
  have h1 : ContinuousOn (fderiv ℝ (CompactQuotientGreen.coord H)) CompactPoincareSeries.upper :=
    hsm.continuousOn_fderiv_of_isOpen CompactEuclideanGreen.upper_open (by simp)
  have h2 : Continuous (fun z : ℍ => fderiv ℝ (CompactQuotientGreen.coord H) (z : ℂ)) :=
    h1.comp_continuous UpperHalfPlane.continuous_coe (fun z => z.im_pos)
  unfold HyperbolicProductBounds.scaledDerivative CompactEuclideanGreen.D
  fun_prop

/-- Pairing of a continuous cusp-decaying function against the projected kernel is integrable on the
principal domain. -/
theorem integrable_pair_kernel (b : Bool) {H : ℍ → ℂ} (hc : Continuous H)
    (hd : TernaryThetaDomainPairing.AllCuspDecay H) (r : VecIndex q) (τ : ℍ) :
    Integrable (fun z => star (H z) * TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r
        z τ)
      (volume.restrict (domain (q*q))) := by
  cases b
  · exact TernaryThetaAffineProjectedLifts.even_integrable (q*q) H hc hd r τ
  · exact TernaryThetaAffineProjectedLifts.odd_integrable (q*q) H hc hd r τ

/-- The `τ`-Laplacian of the projected kernel pairs integrably with a cusp-decaying function. -/
theorem integrable_pair_weightedDelta_kernel (b : Bool) {H : ℍ → ℂ} (hc : Continuous H)
    (hd : TernaryThetaDomainPairing.AllCuspDecay H) (r : VecIndex q) (τ : ℍ) :
    Integrable (fun z => star (H z) * TernaryThetaKernelDifferential.weightedDelta
        (TernaryThetaHalfSummandDifferential.weight b)
        (fun t => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z t) τ)
      (volume.restrict (domain (q*q))) := by
  open TernaryThetaAffineProjectedLiftDifferential TernaryThetaAffineProjectedRegularity in
  cases b
  · have he : (fun z => star (H z) * TernaryThetaKernelDifferential.weightedDelta
        (TernaryThetaHalfSummandDifferential.weight false)
        (fun t => TernaryThetaAffineProjectedKernelDifferential.kernel false (q*q) r z t) τ) =
      fun z => (Real.sqrt τ.im : ℂ) * (-(τ.im : ℂ)^2 *
        (integrand false (q*q) H r 2 0 (τ.re, τ.im) z + integrand false (q*q) H r 0 2 (τ.re, τ.im)
            z) +
        Complex.I * (τ.im : ℂ) / 2 * integrand false (q*q) H r 1 0 (τ.re, τ.im) z -
        3 * (τ.im : ℂ) / 2 * integrand false (q*q) H r 0 1 (τ.re, τ.im) z) := by
      funext z
      simp only [TernaryThetaHalfSummandDifferential.weight,
        TernaryThetaAffineProjectedKernelDifferential.kernel, Bool.false_eq_true, if_false]
      rw [even_kernel_formula]
      unfold integrand
      ring
    rw [he]
    have h20 := integrable_kernelJet false (q*q) H hc hd r 2 0 (p := (τ.re, τ.im)) τ.im_pos
    have h02 := integrable_kernelJet false (q*q) H hc hd r 0 2 (p := (τ.re, τ.im)) τ.im_pos
    have h10 := integrable_kernelJet false (q*q) H hc hd r 1 0 (p := (τ.re, τ.im)) τ.im_pos
    have h01 := integrable_kernelJet false (q*q) H hc hd r 0 1 (p := (τ.re, τ.im)) τ.im_pos
    exact ((((h20.add h02).const_mul _).add (h10.const_mul _)).sub (h01.const_mul _)).const_mul _
  · have he : (fun z => star (H z) * TernaryThetaKernelDifferential.weightedDelta
        (TernaryThetaHalfSummandDifferential.weight true)
        (fun t => TernaryThetaAffineProjectedKernelDifferential.kernel true (q*q) r z t) τ) =
      fun z => OddSqrtProductDifferential.value τ.im * (-(τ.im : ℂ)^2 *
        (integrand true (q*q) H r 2 0 (τ.re, τ.im) z + integrand true (q*q) H r 0 2 (τ.re, τ.im) z)
            -
        Complex.I * (τ.im : ℂ) / 2 * integrand true (q*q) H r 1 0 (τ.re, τ.im) z -
        5 * (τ.im : ℂ) / 2 * integrand true (q*q) H r 0 1 (τ.re, τ.im) z) := by
      funext z
      simp only [TernaryThetaHalfSummandDifferential.weight,
        TernaryThetaAffineProjectedKernelDifferential.kernel, if_true]
      rw [odd_kernel_formula]
      unfold integrand
      ring
    rw [he]
    have h20 := integrable_kernelJet true (q*q) H hc hd r 2 0 (p := (τ.re, τ.im)) τ.im_pos
    have h02 := integrable_kernelJet true (q*q) H hc hd r 0 2 (p := (τ.re, τ.im)) τ.im_pos
    have h10 := integrable_kernelJet true (q*q) H hc hd r 1 0 (p := (τ.re, τ.im)) τ.im_pos
    have h01 := integrable_kernelJet true (q*q) H hc hd r 0 1 (p := (τ.re, τ.im)) τ.im_pos
    exact ((((h20.add h02).const_mul _).sub (h10.const_mul _)).sub (h01.const_mul _)).const_mul _

/-- Pairing of a cusp-decaying function against the `z`-Laplacian of the projected kernel is
integrable. -/
theorem integrable_pair_Delta_kernel (b : Bool) {H : ℍ → ℂ} (hc : Continuous H)
    (hd : TernaryThetaDomainPairing.AllCuspDecay H) (r : VecIndex q) (τ : ℍ) :
    Integrable (fun z => star (H z) * CompactQuotientGreen.Delta
        (fun p => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r p τ) z)
      (volume.restrict (domain (q*q))) := by
  have h1 := integrable_pair_weightedDelta_kernel (q := q) b hc hd r τ
  have h2 := integrable_pair_kernel (q := q) b hc hd r τ
  have := (h1.const_mul 4).sub (h2.const_mul (TernaryThetaHalfSummandDifferential.shift b))
  refine this.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [Pi.sub_apply, TernaryThetaAffineProjectedKernelDifferential.intertwining]
  ring

/-- **Green on the principal domain against the projected kernel.**  For a test function `F`,
`∫_{domain} conj(ΔF) Θ_r(·,τ) = ∫_{domain} conj F · Δ_z Θ_r(·,τ)`. -/
theorem green_domain_kernel (b : Bool) {F : ℍ → ℂ} (hF : IsTestFun (q := q) F) (r : VecIndex q) (τ :
    ℍ) :
    (∫ z in domain (q*q), star (CompactQuotientGreen.Delta F z) *
        TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ) =
      ∫ z in domain (q*q), star (F z) * CompactQuotientGreen.Delta
        (fun p => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r p τ) z := by
  set K : ℍ → ℂ := fun p => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r p τ with
      hK
  set μ := volume.restrict (domain (q*q)) with hμ
  have hsmK : ContDiffOn ℝ ∞ (CompactQuotientGreen.coord K) CompactPoincareSeries.upper :=
    TernaryThetaAffineProjectedKernelDifferential.smooth b (q*q) r τ
  have hKc : Continuous K := CompactQuotientGreen.continuous_of_coord hsmK.continuousOn
  have hsmF := hF.1
  have hFc : Continuous F := hF.continuous
  have hsmFb : ContDiffOn ℝ ∞ (CompactQuotientGreen.coord (fun w => star (F w)))
      CompactPoincareSeries.upper :=
    (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp_contDiffOn hsmF
  have hsmGb : ContDiffOn ℝ ∞ (CompactQuotientGreen.coord (fun w => star (K w)))
      CompactPoincareSeries.upper :=
    (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp_contDiffOn hsmK
  have hFbc : Continuous (fun w => star (F w)) := hFc.star
  have hGbc : Continuous (fun w => star (K w)) := hKc.star
  have hinvF : ∀ g : group (q*q), ∀ z, star (F (g • z)) = star (F z) := by
    rintro ⟨g, a, ha, rfl⟩ z
    have := hF.2.1 (⟨effectiveProjection a, ⟨a, (Gamma_mem.mp ha).2.2.1, rfl⟩⟩ : effectiveGamma0
        (q*q)) z
    exact congrArg star this
  have hinvK : ∀ g : group (q*q), ∀ z, star (K (g • z)) = star (K z) := by
    rintro ⟨g, a, ha, rfl⟩ z
    have ha0 : a ∈ CongruenceSubgroup.Gamma0 (q*q) := Gamma0_mem.2 (Gamma_mem.mp ha).2.2.1
    refine congrArg star ?_
    cases b
    · exact TernaryThetaAffineProjectedKernels.even_invariant ⟨a, ha0⟩ r z τ
    · exact TernaryThetaAffineProjectedKernels.odd_invariant ⟨a, ha0⟩ r z τ
  have hΔF := CompactQuotientGreen.continuous_Delta (hsmF.of_le (by simp))
  have hdecF := hF.2.2.1
  have hdecΔ := hF.2.2.2.1
  have hdecg := hF.2.2.2.2
  have hgc := continuous_hypGradNorm hsmF
  have hΔK := CompactQuotientGreen.continuous_Delta (hsmK.of_le (by simp))
  -- integrability hypotheses for the left limit
  have h0 : Integrable (fun z => star (star (K z)) * star (F z)) μ := by
    simpa [mul_comm] using integrable_pair_kernel (q := q) b hFc hdecF r τ
  have hL : Integrable (fun z => star (star (K z)) *
      CompactQuotientGreen.Delta (fun w => star (F w)) z) μ := by
    simp_rw [Delta_star, star_star]
    simpa [mul_comm] using integrable_pair_kernel (q := q) b hΔF hdecΔ r τ
  have hsd : ∀ v : ℂ, ‖v‖ = 1 → Integrable (fun z => star (star (K z)) *
      HyperbolicProductBounds.scaledDerivative (fun w => star (F w)) v z) μ := by
    intro v hv
    have hint := (integrable_pair_kernel (q := q) b hgc hdecg r τ).norm
    have hcont := continuous_scaledDerivative hsmFb v
    refine hint.mono' ((hKc.mul hcont).aestronglyMeasurable.congr (Filter.Eventually.of_forall fun z
        => ?_))
      (Filter.Eventually.of_forall fun z => ?_)
    · simp
    · have := CutoffJet.norm_D_le (CompactQuotientGreen.coord F) v z
      have e : HyperbolicProductBounds.scaledDerivative (fun w => star (F w)) v z =
          star (HyperbolicProductBounds.scaledDerivative F v z) := by
        simp only [HyperbolicProductBounds.scaledDerivative, star_mul', Complex.star_def,
          Complex.conj_ofReal]
        congr 1
        exact CompactEuclideanGreen.D_star _ _ _
      rw [star_star, e, norm_mul, norm_star, norm_mul, norm_star]
      simp only [HyperbolicProductBounds.scaledDerivative, hypGradNorm, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos z.im_pos, hv, mul_one] at this ⊢
      simp only [CompactEuclideanGreen.D] at this ⊢
      have key : ‖fderiv ℝ (CompactQuotientGreen.coord F) (z : ℂ) v‖ ≤
          ‖fderiv ℝ (CompactQuotientGreen.coord F) (z : ℂ)‖ := this
      have hk := norm_nonneg (TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ)
      have hy := z.im_pos
      simp only [hK, abs_norm]
      nlinarith [mul_le_mul_of_nonneg_left key (mul_nonneg hk hy.le)]
  have hLt := CutoffGreenLimit.integral_Delta_cutoff_tendsto (fun w => star (F w)) (fun w => star (K
      w)) μ
    hsmFb hGbc h0 hL (hsd 1 (by simp)) (hsd Complex.I (by simp))
  -- right limit
  have hRi : Integrable (fun z => star (F z) * CompactQuotientGreen.Delta K z) μ :=
    integrable_pair_Delta_kernel (q := q) b hFc hdecF r τ
  have hRt := CutoffGreenLimit.integral_cutoff_tendsto (CompactQuotientGreen.Delta K) F μ hΔK hFc
      hRi
  have heq : (fun Y : ℝ => ∫ z, star (star (K z)) *
      CompactQuotientGreen.Delta (fun w => ModularHeightCutoff.cutoff Y w * star (F w)) z ∂μ)
          =ᶠ[atTop]
      (fun Y : ℝ => ∫ z, star (F z) * (ModularHeightCutoff.cutoff Y z *
        CompactQuotientGreen.Delta K z) ∂μ) := by
    filter_upwards [eventually_ge_atTop (3:ℝ)] with Y hY
    have h := SubgroupCutoffGreen.green (group (q*q)) hY (fun w => star (F w)) (fun w => star (K w))
      hsmFb (hsmGb.of_le (by simp)) hinvF hinvK
    have e1 : ∀ z, star (star (K z)) *
        CompactQuotientGreen.Delta (fun w => ModularHeightCutoff.cutoff Y w * star (F w)) z =
        CompactQuotientGreen.Delta (fun w => ModularHeightCutoff.cutoff Y w * star (F w)) z *
          (starRingEnd ℂ) (star (K z)) := by
      intro z; rw [mul_comm]; simp [Complex.star_def]
    have e2 : ∀ z, star (F z) * (ModularHeightCutoff.cutoff Y z * CompactQuotientGreen.Delta K z) =
        ModularHeightCutoff.cutoff Y z * star (F z) *
          (starRingEnd ℂ) (CompactQuotientGreen.Delta (fun w => star (K w)) z) := by
      intro z; rw [Delta_star]; simp only [Complex.star_def, Complex.conj_conj]; ring
    exact (integral_congr_ae (Filter.Eventually.of_forall e1)).trans
      (h.2.2.trans (integral_congr_ae (Filter.Eventually.of_forall fun z => (e2 z).symm)))
  have := tendsto_nhds_unique (hLt.congr' heq) hRt
  simp only [star_star, Delta_star] at this
  refine Eq.trans ?_ this
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => mul_comm _ _)

/-- Expression of `shintaniVec` as a principal-domain integral against the projected kernel. -/
theorem shintaniVec_eq_integral (b : Bool) (F : ℍ → ℂ) (r : VecIndex q) (τ : ℍ) :
    shintaniVec (q := q) b F r τ = (coveringDegree (q*q) : ℂ)⁻¹ * ∫ z in domain (q*q), star (F z) *
      TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ := by
  cases b <;> rfl

/-- `τ`-Laplacian of the Shintani lift as a principal-domain integral. -/
theorem weightedDelta_shintaniVec (b : Bool) {F : ℍ → ℂ} (hF : IsTestFun (q := q) F) (r : VecIndex
    q)
    (τ : ℍ) :
    TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight b)
        (shintaniVec (q := q) b F r) τ =
      (coveringDegree (q*q) : ℂ)⁻¹ * ∫ z in domain (q*q), star (F z) *
        TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight b)
          (fun t => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z t) τ := by
  cases b
  · exact TernaryThetaAffineProjectedLiftDifferential.even_weightedDelta_lift (q*q) F hF.continuous
      hF.2.2.1 r τ
  · exact TernaryThetaAffineProjectedLiftDifferential.odd_weightedDelta_lift (q*q) F hF.continuous
      hF.2.2.1 r τ

/-- **EQ-GZ (`θ*` and `Δ`).**  `θ*(ΔF)_r = 4 Δ_k (θ*F)_r - shift · (θ*F)_r` for a test function `F`
(`even/odd_weightedDelta_lift` + `intertwining` + Green on `domain (q*q)`; boundary terms vanish by
the decay of `F`,
`ΔF`, `∇F`). -/
theorem shintaniVec_Delta (b : Bool) {F : ℍ → ℂ} (hF : IsTestFun (q := q) F) (r : VecIndex q) (τ :
    ℍ) :
    shintaniVec (q := q) b (CompactQuotientGreen.Delta F) r τ =
      4 * TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight
          b)
          (shintaniVec (q := q) b F r) τ -
        TernaryThetaHalfSummandDifferential.shift b * shintaniVec (q := q) b F r τ := by
  have hFc : Continuous F := hF.continuous
  have h1 := integrable_pair_weightedDelta_kernel (q := q) b hFc hF.2.2.1 r τ
  have h2 := integrable_pair_kernel (q := q) b hFc hF.2.2.1 r τ
  rw [shintaniVec_eq_integral, weightedDelta_shintaniVec b hF, shintaniVec_eq_integral,
    green_domain_kernel b hF]
  have : (fun z => star (F z) * CompactQuotientGreen.Delta
        (fun p => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r p τ) z) =
      fun z => 4 * (star (F z) * TernaryThetaKernelDifferential.weightedDelta
          (TernaryThetaHalfSummandDifferential.weight b)
          (fun t => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z t) τ) -
        TernaryThetaHalfSummandDifferential.shift b * (star (F z) *
          TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ) := by
    funext z
    rw [TernaryThetaAffineProjectedKernelDifferential.intertwining]
    ring
  rw [this, integral_sub (h1.const_mul 4) (h2.const_mul _), integral_const_mul, integral_const_mul]
  ring

/-- **EQ-G, integrability part.**  The three integrands of `green_fdo` are integrable on `fdo`:
`Θ_r(z,·)` and its `Δ_k`-image grow polynomially in `Im τ`
(`TernaryThetaCuspLaplacian`/`TernaryThetaCuspJets`
τ-jets), `θ*F` and `Δ_k θ*F = ¼(θ*ΔF + shift θ*F)` (EQ-GZ) decay rapidly (EQ-D1); `fdo ⊆ {Im ≥
√3/2}`.
(Hypothesis `IsRegTest`: without vanishing mean `θ*F` is not rapidly decaying.) -/
theorem green_fdo_integrable (b : Bool) {F : ℍ → ℂ} (hF : IsRegTest q F) (z : ℍ) :
    IntegrableOn (fun τ => (wB b τ : ℂ) * ∑ r, star (shintaniVec (q := q) b F r τ) *
      TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight b)
        (fun t => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z t) τ)
            ModularGroup.fdo ∧
    IntegrableOn (fun τ => (wB b τ : ℂ) * ∑ r, TernaryThetaAffineProjectedKernelDifferential.kernel
        b (q*q) r z τ *
      star (TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight
          b)
        (shintaniVec (q := q) b F r) τ)) ModularGroup.fdo ∧
    IntegrableOn (fun τ => (wB b τ : ℂ) * ∑ r, star (shintaniVec (q := q) b F r τ) *
      TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ) ModularGroup.fdo := by
  have hmeas : MeasurableSet ModularGroup.fdo := ModularGroup.isOpen_fdo.measurableSet
  refine ⟨?_, ?_, ?_⟩
  · -- integrand 1
    have hcoef := fun r => wB_coeff_data b hF.2.toRegularRep r
    have hD := fun r : VecIndex q => weightedDelta_kernel_bound (q := q) b r z
    choose D hD0 hDb using hD
    choose Cc hCc using fun r => (hcoef r).2 4
    have hwc : Continuous (fun τ : ℍ => (wB b τ : ℂ)) := by
      have hw : ∀ τ, wB b τ = RapidPeterssonPairing.weight b τ := by intro τ; cases b <;> rfl
      simp only [hw]
      exact Complex.continuous_ofReal.comp (RapidPeterssonPairing.continuous_weight b)
    have hcont : Continuous (fun τ => (wB b τ : ℂ) * ∑ r, star (shintaniVec (q := q) b F r τ) *
        TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight b)
          (fun t => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z t) τ) :=
      hwc.mul (continuous_finset_sum _ fun r _ =>
        (shintaniVec_continuous b hF.2 r).star.mul (continuous_weightedDelta_kernel b r z))
    refine (integrableOn_const HyperbolicQuotient.volume_fdo_lt_top.ne (C := ∑ r, D r * Cc r)).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hmeas] with τ hτ
    have hy := RapidPeterssonPairing.fdo_height hτ
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    have e : (wB b τ : ℂ) * (star (shintaniVec (q := q) b F r τ) *
        TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight b)
          (fun t => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z t) τ) =
        ((wB b τ : ℂ) * star (shintaniVec (q := q) b F r τ)) *
        TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight b)
          (fun t => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z t) τ := by ring
    rw [e, norm_mul]
    have h1 := hCc r τ hy
    have h2 := hDb r τ hy
    have hn := norm_nonneg ((wB b τ : ℂ) * star (shintaniVec (q := q) b F r τ))
    calc _ ≤ ‖(wB b τ : ℂ) * star (shintaniVec (q := q) b F r τ)‖ * (D r * τ.im ^ 4) :=
          mul_le_mul_of_nonneg_left h2 hn
      _ = D r * (τ.im ^ 4 * ‖(wB b τ : ℂ) * star (shintaniVec (q := q) b F r τ)‖) := by ring
      _ ≤ D r * Cc r := mul_le_mul_of_nonneg_left h1 (hD0 r)
  · -- integrand 2
    have hRΔ := regularRep_Delta hF
    have hDeq : ∀ r τ, TernaryThetaKernelDifferential.weightedDelta
        (TernaryThetaHalfSummandDifferential.weight b)
        (shintaniVec (q := q) b F r) τ =
        (shintaniVec (q := q) b (CompactQuotientGreen.Delta F) r τ +
          TernaryThetaHalfSummandDifferential.shift b * shintaniVec (q := q) b F r τ) / 4 := by
      intro r τ
      rw [shintaniVec_Delta b hF.1]
      ring
    have h2 : IntegrableOn (fun τ => ∑ r, ((1/4 : ℂ) * ((wB b τ : ℂ) *
          star (shintaniVec (q := q) b (CompactQuotientGreen.Delta F) r τ) *
            TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ) +
        (1/4 * star (TernaryThetaHalfSummandDifferential.shift b)) * ((wB b τ : ℂ) *
          star (shintaniVec (q := q) b F r τ) *
            TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ))) ModularGroup.fdo
                :=
      integrable_finset_sum _ fun r _ =>
        ((integrableOn_wB_shintani_kernel b hRΔ r z).const_mul _).add
          ((integrableOn_wB_shintani_kernel b hF.2 r z).const_mul _)
    refine h2.congr_fun (fun τ _ => ?_) hmeas
    simp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hDeq r τ]
    simp only [Complex.star_def, map_mul, map_add, map_div₀, map_one, map_ofNat]
    ring
  · -- integrand 3
    have h2 : IntegrableOn (fun τ => ∑ r, (wB b τ : ℂ) * star (shintaniVec (q := q) b F r τ) *
        TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ) ModularGroup.fdo :=
      integrable_finset_sum _ fun r _ => integrableOn_wB_shintani_kernel b hF.2 r z
    refine h2.congr_fun (fun τ _ => ?_) hmeas
    simp only
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring

/-- **EQ-G, equality part** (Stokes on `fdo`; see `green_fdo`). -/
theorem green_fdo_eq (b : Bool) {F : ℍ → ℂ} (hF : IsRegTest q F) (z : ℍ) :
    ∫ τ in ModularGroup.fdo, (wB b τ : ℂ) * ∑ r, star (shintaniVec (q := q) b F r τ) *
      TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight b)
        (fun t => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z t) τ =
    ∫ τ in ModularGroup.fdo, (wB b τ : ℂ) * ∑ r,
        TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ *
      star (TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight
          b)
        (shintaniVec (q := q) b F r) τ) := by
  obtain ⟨h1, h2, -⟩ := green_fdo_integrable b hF z
  have hw : ∀ τ : ℍ, (wB b τ : ℂ) = (RapidPeterssonPairing.weight b τ : ℂ) := fun τ => by
    cases b <;> rfl
  have hd : ∀ τ : ℍ, GreenFdo.greenDiff (q := q) b F z τ =
      (wB b τ : ℂ) * ∑ r, star (shintaniVec (q := q) b F r τ) *
        TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight b)
          (fun t => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z t) τ -
      (wB b τ : ℂ) * ∑ r, TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ *
        star (TernaryThetaKernelDifferential.weightedDelta
            (TernaryThetaHalfSummandDifferential.weight b)
          (shintaniVec (q := q) b F r) τ) := fun τ => by
    unfold GreenFdo.greenDiff
    rw [hw, ← mul_sub, Finset.sum_sub_distrib]
  have hint : IntegrableOn (GreenFdo.greenDiff (q := q) b F z) ModularGroup.fdo := by
    have := h1.sub h2
    exact this.congr_fun (fun τ _ => (hd τ).symm) ModularGroup.isOpen_fdo.measurableSet
  have h0 := GreenFdo.integral_greenDiff b hF.1 hF.2 z hint
  simp_rw [hd] at h0
  rw [integral_sub h1 h2, sub_eq_zero] at h0
  exact h0

/-- **EQ-G (Green on `fdo`, weight `±1/2`).**  For a test function `F` and `G = θ*F`:
`∫_{fdo} w Σ_r (Δ_k Θ_r)(z,·) conj G_r = ∫_{fdo} w Σ_r Θ_r(z,·) conj(Δ_k G_r)`, all integrands
integrable.
Proof: Stokes on `fdo`; the side boundaries cancel by the Weil law
(`WeilInvariance.density_translate/inverted`),
the cusp boundary vanishes by rapid decay of `θ*F` (EQ-D1) against polynomial growth of `Θ`. -/
theorem green_fdo (b : Bool) {F : ℍ → ℂ} (hF : IsRegTest q F) (z : ℍ) :
    IntegrableOn (fun τ => (wB b τ : ℂ) * ∑ r, star (shintaniVec (q := q) b F r τ) *
      TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight b)
        (fun t => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z t) τ)
            ModularGroup.fdo ∧
    IntegrableOn (fun τ => (wB b τ : ℂ) * ∑ r, TernaryThetaAffineProjectedKernelDifferential.kernel
        b (q*q) r z τ *
      star (TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight
          b)
        (shintaniVec (q := q) b F r) τ)) ModularGroup.fdo ∧
    IntegrableOn (fun τ => (wB b τ : ℂ) * ∑ r, star (shintaniVec (q := q) b F r τ) *
      TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ) ModularGroup.fdo ∧
    ∫ τ in ModularGroup.fdo, (wB b τ : ℂ) * ∑ r, star (shintaniVec (q := q) b F r τ) *
      TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight b)
        (fun t => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z t) τ =
    ∫ τ in ModularGroup.fdo, (wB b τ : ℂ) * ∑ r,
        TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ *
      star (TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight
          b)
        (shintaniVec (q := q) b F r) τ) := by
  obtain ⟨h1, h2, h3⟩ := green_fdo_integrable b hF z
  exact ⟨h1, h2, h3, green_fdo_eq b hF z⟩

/-- **EQ-Δ1 (pointwise).**  `Δ (Mvec b F) = Mvec b (Δ F)` for test functions `F`: differentiate
under the integral,
`intertwining` (factor 4), Green on `fdo` (EQ-G), `Δ_{1/2} θ*F = ¼ θ*(ΔF)` (EQ-GZ). -/
theorem Delta_Mvec (b : Bool) {F : ℍ → ℂ} (hF : IsRegTest q F) :
    CompactQuotientGreen.Delta (Mvec (q := q) b F) = Mvec (q := q) b (CompactQuotientGreen.Delta F)
        := by
  funext z
  obtain ⟨i1, i2, i3, hG⟩ := green_fdo b hF z
  rw [Delta_Mvec_integral b hF z, Mvec_eq_integral b (CompactQuotientGreen.Delta F) z]
  simp_rw [TernaryThetaAffineProjectedKernelDifferential.intertwining, shintaniVec_Delta b hF.1]
  set S : ℂ := TernaryThetaHalfSummandDifferential.shift b with hS
  have hSs : star S = S := by
    rw [hS]; unfold TernaryThetaHalfSummandDifferential.shift; split_ifs <;> simp
  have e1 : ∀ τ : ℍ, (wB b τ : ℂ) * ∑ r, star (shintaniVec (q := q) b F r τ) *
      (4 * TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight
          b)
        (fun t => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z t) τ -
        S * TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ) =
      4 * ((wB b τ : ℂ) * ∑ r, star (shintaniVec (q := q) b F r τ) *
        TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight b)
        (fun t => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z t) τ) -
      S * ((wB b τ : ℂ) * ∑ r, star (shintaniVec (q := q) b F r τ) *
        TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ) := by
    intro τ
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc, mul_left_comm _ S,
        mul_left_comm _ (4:ℂ)]
  have e2 : ∀ τ : ℍ, (wB b τ : ℂ) * ∑ r, star (4 * TernaryThetaKernelDifferential.weightedDelta
        (TernaryThetaHalfSummandDifferential.weight b) (shintaniVec (q := q) b F r) τ -
        S * shintaniVec (q := q) b F r τ) *
        TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ =
      4 * ((wB b τ : ℂ) * ∑ r, TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ *
      star (TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight
          b)
        (shintaniVec (q := q) b F r) τ)) -
      S * ((wB b τ : ℂ) * ∑ r, star (shintaniVec (q := q) b F r τ) *
        TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ) := by
    intro τ
    simp only [star_sub, star_mul', hSs, map_ofNat, mul_sub, sub_mul, Finset.sum_sub_distrib,
        Finset.mul_sum]
    have h4 : star (4 : ℂ) = 4 := by simp
    rw [h4]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [e1, e2]
  rw [integral_sub (i1.const_mul 4) (i3.const_mul S), integral_sub (i2.const_mul 4) (i3.const_mul
      S),
    integral_const_mul, integral_const_mul, integral_const_mul, hG]

/-- Scalar multiples preserve cusp decay. -/
theorem allCuspDecay_smul {f : ℍ → ℂ} (hf : TernaryThetaDomainPairing.AllCuspDecay f) (c : ℂ) :
    TernaryThetaDomainPairing.AllCuspDecay (c • f) := by
  intro σ
  obtain ⟨A, hA, b, hb, Y, h⟩ := hf σ
  refine ⟨‖c‖ * A, by positivity, b, hb, Y, fun z hz => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h z hz) (norm_nonneg _)

/-- An eigenvalue equation `ΔF = λF` transfers to `Mvec b F` (`Δ Mvec F = Mvec ΔF = λ Mvec F`). -/
theorem Mvec_eigen (b : Bool) {F : ℍ → ℂ} (hF : IsRegTest q F) {lam : ℂ}
    (hev : CompactQuotientGreen.Delta F =ᵐ[volume.restrict (domain (q*q))] lam • F) :
    CompactQuotientGreen.Delta (Mvec (q := q) b F) = lam • Mvec (q := q) b F := by
  rw [Delta_Mvec b hF, Mvec_congr_ae_restrict b hev, Mvec_smul]

/-- **EQ-D2d (Laplacian decay).**  `Δ (Mvec b F)` decays at every cusp for an eigenfunction `ΔF =
λF`
(`= λ Mvec b F`, route E of). -/
theorem Mvec_Delta_decay (b : Bool) {F : ℍ → ℂ} (hF : IsRegTest q F)
    (hev : DeltaEigenAE q F) :
    TernaryThetaDomainPairing.AllCuspDecay (CompactQuotientGreen.Delta (Mvec (q := q) b F)) := by
  obtain ⟨lam, hl, he⟩ := hev
  rw [Mvec_eigen b hF he]
  exact allCuspDecay_smul (Mvec_cuspDecay b hF ⟨lam, hl, Mvec_eigen b hF he⟩) lam

/-- **EQ-D2.**  For a regular test function `F` that is a `Δ`-eigenfunction (`ΔF = λF`, `λ ≠ 0`;
needed for the
constant-term argument that kills the isotropic cusp terms), `Mvec b F` is again a test function. -/
theorem isTestFun_Mvec (b : Bool) {F : ℍ → ℂ} (hF : IsRegTest q F)
    (hev : DeltaEigenAE q F) :
    IsTestFun (q := q) (Mvec (q := q) b F) := by
  obtain ⟨lam, hl, he⟩ := hev
  have hM := Mvec_eigen b hF he
  exact ⟨Mvec_contDiff b hF, Mvec_equivariant_testFun b F, Mvec_cuspDecay b hF ⟨lam, hl, hM⟩,
    Mvec_Delta_decay b hF ⟨lam, hl, he⟩, Mvec_hypGradNorm_decay b hF ⟨lam, hl, hM⟩⟩

/-- **EQ-L2.**  A smooth test function lies in `L²(Γ₀(q²)\ℍ)`: it is continuous, `Γ₀(q²)`-invariant
and
decays exponentially at every cusp. -/
theorem memLp_of_testFun {F : ℍ → ℂ} (hF : IsTestFun (q := q) F) :
    MemLp F 2 (volume.restrict (gamma0Domain (q*q))) := by
  have hc : Continuous F := hF.continuous
  obtain ⟨B, hB, hb⟩ := ActualThetaFiniteTransferL2.global_ae_bound (q := q) F hc hF.2.2.1
    (fun g z => hF.2.1 ⟨g.1, TernaryThetaPrincipalDomain.group_le _ g.2⟩ z)
  exact MemLp.of_bound hc.aestronglyMeasurable B (ae_restrict_of_ae hb)

/-- `Mvec b F ∈ L²` for a test function `F` (from `isTestFun_Mvec` and `memLp_of_testFun`). -/
theorem memLp_Mvec_of_testFun (b : Bool) {F : ℍ → ℂ} (hF : IsRegTest q F) (hev : DeltaEigenAE q F) :
    MemLp (Mvec (q := q) b F) 2 (volume.restrict (gamma0Domain (q*q))) :=
  memLp_of_testFun (isTestFun_Mvec b hF hev)

/-- A cusp vector with a regular representative `F` is a `MopWitness`. -/
theorem mopWitness_of_regTest (b : Bool) {f : DomainL2 (q*q)} {F : ℍ → ℂ}
    (hf : f ∈ CuspidalZeroModeClosed.closedSubmodule (1 : DirichletCharacter ℂ (q*q)))
    (hF : IsRegTest q F) (hev : DeltaEigenAE q F)
    (hrep : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) f
      =ᵐ[volume.restrict (domain (q*q))] F) : MopWitness b f F :=
  ⟨hf, ⟨hF, hev⟩, hrep, memLp_Mvec_of_testFun b hF hev⟩

/-- `Mop` represents `Mvec` on the regular class (a.e. on the principal domain). -/
theorem Mop_represents (b : Bool) {f : DomainL2 (q*q)} {F : ℍ → ℂ}
    (hf : f ∈ CuspidalZeroModeClosed.closedSubmodule (1 : DirichletCharacter ℂ (q*q)))
    (hF : IsRegTest q F) (hev : DeltaEigenAE q F)
    (hrep : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) f
      =ᵐ[volume.restrict (domain (q*q))] F) :
    CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) (Mop b f)
      =ᵐ[volume.restrict (domain (q*q))] Mvec (q := q) b F :=
  Mop_ae_of_witness b (mopWitness_of_regTest b hf hF hev hrep)

/-- For a Laplace eigenvector `f` with regular test representative `F`, `Delta F = lam • F` a.e. on
the domain. -/
theorem Delta_ae_of_eigen (lam : ℂ) {f : DomainL2 (q*q)} {F : ℍ → ℂ} (hF : IsRegTest q F)
    (hrep : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) f
      =ᵐ[volume.restrict (domain (q*q))] F)
    (hd : f ∈ Domain (character (1 : DirichletCharacter ℂ (q*q)))
      (norm_character (1 : DirichletCharacter ℂ (q*q))))
    (he : (laplacian (character (1 : DirichletCharacter ℂ (q*q)))
      (norm_character (1 : DirichletCharacter ℂ (q*q))) ⟨f, hd⟩ : DomainL2 (q*q)) = lam • f) :
    CompactQuotientGreen.Delta F =ᵐ[volume.restrict (domain (q*q))] lam • F := by
  obtain ⟨hdg, hΔg⟩ := mem_domain_of_testFun f F hrep hF.1
  have h1 : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) (lam • f)
      =ᵐ[volume.restrict (domain (q*q))] lam • F := by
    have := ae_restrict_of_ae (s := domain (q*q))
      (CuspidalZeroMode.representative_smul (1 : DirichletCharacter ℂ (q*q)) lam f)
    filter_upwards [this, hrep] with z h1 h2
    rw [h1]; simp [h2]
  have h2 : (laplacian (character (1 : DirichletCharacter ℂ (q*q)))
      (norm_character (1 : DirichletCharacter ℂ (q*q))) ⟨f, hdg⟩ : DomainL2 (q*q)) = lam • f := he
  rw [h2] at hΔg
  exact hΔg.symm.trans h1

/-- **`Mop` preserves cuspidality** on the regular class, for Laplace eigenvectors (`Mvec b F` is
then again an
eigenfunction: `Delta (Mvec F) = Mvec (Delta F) = lam Mvec F`, and `mem_cusp_of_decay` applies). -/
theorem Mop_mem_cusp (b : Bool) (lam : ℂ) (hlam : lam ≠ 0) {f : DomainL2 (q*q)} {F : ℍ → ℂ}
    (hf : f ∈ CuspidalZeroModeClosed.closedSubmodule (1 : DirichletCharacter ℂ (q*q)))
    (hF : IsRegTest q F)
    (hrep : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) f
      =ᵐ[volume.restrict (domain (q*q))] F)
    (hd : f ∈ Domain (character (1 : DirichletCharacter ℂ (q*q)))
      (norm_character (1 : DirichletCharacter ℂ (q*q))))
    (he : (laplacian (character (1 : DirichletCharacter ℂ (q*q)))
      (norm_character (1 : DirichletCharacter ℂ (q*q))) ⟨f, hd⟩ : DomainL2 (q*q)) = lam • f) :
    Mop b f ∈ CuspidalZeroModeClosed.closedSubmodule (1 : DirichletCharacter ℂ (q*q)) := by
  have hDF := Delta_ae_of_eigen lam hF hrep hd he
  have hMF := isTestFun_Mvec (q := q) b hF ⟨lam, hlam, hDF⟩
  have heig : ∀ z, CompactQuotientGreen.Delta (Mvec (q := q) b F) z = lam * Mvec (q := q) b F z :=
      by
    intro z
    rw [Delta_Mvec b hF, Mvec_congr_ae_restrict b hDF, Mvec_smul]
    rfl
  exact mem_cusp_of_decay _ _ (Mop_represents b hf hF ⟨lam, hlam, hDF⟩ hrep) hMF.continuous hMF.2.1
      hMF.2.2.1 hMF.1 lam heig

/-- **EQ-Δ1 (eigen form).**  If `f` is a cusp vector with a regular representative and `Δ f = lam
f`, then
`Mop b f ∈ dom Δ` and `Δ (Mop b f) = lam • Mop b f`.  (Pointwise: `Δ Mvec F = Mvec ΔF = Mvec (lam F)
= lam Mvec F`.) -/
theorem Mop_laplacian_eigen (b : Bool) (lam : ℂ) (hlam : lam ≠ 0) {f : DomainL2 (q*q)} {F : ℍ → ℂ}
    (hf : f ∈ CuspidalZeroModeClosed.closedSubmodule (1 : DirichletCharacter ℂ (q*q)))
    (hF : IsRegTest q F)
    (hrep : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) f
      =ᵐ[volume.restrict (domain (q*q))] F)
    (hd : f ∈ Domain (character (1 : DirichletCharacter ℂ (q*q)))
      (norm_character (1 : DirichletCharacter ℂ (q*q))))
    (he : (laplacian (character (1 : DirichletCharacter ℂ (q*q)))
      (norm_character (1 : DirichletCharacter ℂ (q*q))) ⟨f, hd⟩ : DomainL2 (q*q)) = lam • f) :
    ∃ hd' : Mop b f ∈ Domain (character (1 : DirichletCharacter ℂ (q*q)))
        (norm_character (1 : DirichletCharacter ℂ (q*q))),
      (laplacian (character (1 : DirichletCharacter ℂ (q*q)))
          (norm_character (1 : DirichletCharacter ℂ (q*q))) ⟨Mop b f, hd'⟩ : DomainL2 (q*q)) =
        lam • Mop b f := by
  have hDF0 := Delta_ae_of_eigen lam hF hrep hd he
  have hM := Mop_represents b hf hF ⟨lam, hlam, hDF0⟩ hrep
  have hMF := isTestFun_Mvec (q := q) b hF ⟨lam, hlam, hDF0⟩
  obtain ⟨hd', hΔ'⟩ := mem_domain_of_testFun (Mop b f) _ hM hMF
  obtain ⟨hdg, hΔg⟩ := mem_domain_of_testFun f F hrep hF.1
  refine ⟨hd', ?_⟩
  -- `Delta F = lam • F` a.e. on the domain
  have hDF : CompactQuotientGreen.Delta F =ᵐ[volume.restrict (domain (q*q))] lam • F := by
    have h1 : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) (lam • f)
        =ᵐ[volume.restrict (domain (q*q))] lam • F := by
      have := ae_restrict_of_ae (s := domain (q*q))
        (CuspidalZeroMode.representative_smul (1 : DirichletCharacter ℂ (q*q)) lam f)
      filter_upwards [this, hrep] with z h1 h2
      rw [h1]; simp [h2]
    have h2 : (laplacian (character (1 : DirichletCharacter ℂ (q*q)))
        (norm_character (1 : DirichletCharacter ℂ (q*q))) ⟨f, hdg⟩ : DomainL2 (q*q)) = lam • f := he
    rw [h2] at hΔg
    exact hΔg.symm.trans h1
  apply DomainL2_eq_of_ae_principal
  have hR := CuspidalZeroMode.representative_smul (1 : DirichletCharacter ℂ (q*q)) lam (Mop b f)
  refine hΔ'.trans ?_
  have hR' : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) (lam • Mop b f)
      =ᵐ[volume.restrict (domain (q*q))] lam • Mvec (q := q) b F := by
    filter_upwards [ae_restrict_of_ae hR, hM] with z h1 h2
    rw [h1]; simp [h2]
  refine Filter.EventuallyEq.trans ?_ hR'.symm
  rw [Delta_Mvec b hF, Mvec_congr_ae_restrict b hDF, Mvec_smul]

end DirichletWeylBound.POS
