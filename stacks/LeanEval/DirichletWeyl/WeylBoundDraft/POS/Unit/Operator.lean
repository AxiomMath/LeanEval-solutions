module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Api
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Eigenspace
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Psd
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.EquivHecke
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.EquivReflection
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.LaplacianCore
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.DeltaMvecU
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.GreenFdoU

set_option maxSynthPendingDepth 3

/-!
# POS-U operator side (U3–U6): `MopU = θ ∘ projectU ∘ θ*` (BLUEPRINT-POS-R7 §0, §5)

`MvecU`/`shintaniVecU` are in `POS/Unit/Defs.lean`.  Here: the operator `MopU` on `DomainL2 (q*q)` (a copy of the
construction of `Mop`), the elementary properties of `MvecU` (proved), and the analytic leaves
(`isTestFun_MvecU`, `mopU_psd`, `MopU_laplacian_eigen`, `MopU_reflection_eigen`, `MopU_hecke_eigen`,
`MopU_mem_cusp`; sorried) from which `MopU_mem_V` is assembled.

The leaves are the `U`-copies of the `Mvec` lemmas of `POS/Equiv*.lean`, `Psd.lean`; the only inputs that change
are the properties of the vector lift `g = projectU ∘ θ*F` (Weil law: `S_projectU`, `T_projectU`; fixed vector;
Hecke/reflection compatibility: `tauHecke_projectU`, `reflection_projectU`).
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Unit
open UpperHalfPlane Complex MeasureTheory Set Filter CongruenceSubgroup
open TernaryThetaPrincipalDomain EffectiveNebentypus AutomorphicLaplacian CompactQuotientL2 HyperbolicQuotient
open scoped InnerProductSpace
open DirichletWeylBound.POS

variable {q : ℕ} [NeZero q]

/-- `MvecU b F` is `Γ₀(q²)`-invariant in `z` (for every `F`; only the kernel's invariance is used). -/
theorem MvecU_invariant (b : Bool) (F : ℍ → ℂ) (g : Gamma0 (q*q)) (z : ℍ) :
    MvecU (q := q) b F (g.val • z) = MvecU (q := q) b F z := by
  cases b
  · exact AffineVectorInverse.even_invariant _ g z
  · exact AffineVectorInverse.odd_invariant _ g z

theorem MvecU_equivariant (b : Bool) (F : ℍ → ℂ) (g : effectiveGamma0 (q*q)) (z : ℍ) :
    MvecU (q := q) b F (g • z) =
      EffectiveNebentypus.character (1 : DirichletCharacter ℂ (q*q)) g * MvecU (q := q) b F z := by
  obtain ⟨a, rfl⟩ := gamma0Projection_surjective (q*q) g
  rw [EffectiveNebentypus.character_projection, ClassicalTwistCuspMeans.trivial_nebentypus, one_mul,
    gamma0Projection_smul]
  exact MvecU_invariant b F a z

theorem shintaniVecU_congr_ae (b : Bool) {F F' : ℍ → ℂ}
    (h : F =ᵐ[volume.restrict (domain (q*q))] F') : shintaniVecU (q := q) b F = shintaniVecU b F' := by
  funext r τ
  simp only [shintaniVecU, shintaniVec_congr_ae b h]

theorem MvecU_congr_ae_domain (b : Bool) {F F' : ℍ → ℂ}
    (h : F =ᵐ[volume.restrict (domain (q*q))] F') : MvecU (q := q) b F = MvecU (q := q) b F' := by
  funext z
  cases b <;> simp only [MvecU] <;> rw [shintaniVecU_congr_ae _ h]

theorem shintaniVecU_smul (b : Bool) (c : ℂ) (F : ℍ → ℂ) :
    shintaniVecU (q := q) b (c • F) = (starRingEnd ℂ c) • shintaniVecU b F := by
  funext r τ
  have : (fun s => shintaniVec (q := q) b (c • F) s τ) =
      (starRingEnd ℂ c) • (fun s => shintaniVec (q := q) b F s τ) := by
    funext s; rw [shintaniVec_smul]; rfl
  simp only [shintaniVecU, this, map_smul]
  rfl

theorem MvecU_smul (b : Bool) (c : ℂ) (F : ℍ → ℂ) :
    MvecU (q := q) b (c • F) = c • MvecU (q := q) b F := by
  funext z
  cases b
  · simp only [MvecU, AffineVectorInverse.even, shintaniVecU_smul, Pi.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    simp only [Finset.mul_sum, star_mul', Complex.star_def, Complex.conj_conj]
    refine Finset.sum_congr rfl fun r _ => by ring
  · simp only [MvecU, AffineVectorInverse.odd, shintaniVecU_smul, Pi.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    simp only [Finset.mul_sum, star_mul', Complex.star_def, Complex.conj_conj]
    refine Finset.sum_congr rfl fun r _ => by ring

/-- `MvecU` as an `fdo`-integral against the parity-`b` projected kernel (cf. `Mvec_eq_integral_B`). -/
theorem MvecU_eq_integral_B (b : Bool) (F : ℍ → ℂ) (z : ℍ) :
    MvecU (q := q) b F z = ∫ τ in ModularGroup.fdo, (wtB b τ : ℂ) *
      ∑ r : VecIndex q, star (shintaniVecU (q := q) b F r τ) * kernelB b r z τ := by
  cases b <;> rfl

theorem MvecU_eq_integral (b : Bool) (F : ℍ → ℂ) (z : ℍ) :
    MvecU (q := q) b F z = ∫ τ in ModularGroup.fdo, (wB b τ : ℂ) *
      ∑ r, star (shintaniVecU (q := q) b F r τ) *
        TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ := by
  cases b <;> rfl

/-- Exponential decay of `projectU θ*G` on `fdo` (finite combination of `shintaniVec_expDecay`). -/
theorem shintaniVecU_expDecay (b : Bool) {G : ℍ → ℂ} (hG : CuspRegularRep q G) :
    ∃ B c' : ℝ, 0 ≤ B ∧ 0 < c' ∧ ∀ r : VecIndex q, ∀ τ ∈ ModularGroup.fdo,
      ‖shintaniVecU (q := q) b G r τ‖ ≤ B * Real.exp (-c' * τ.im) := by
  obtain ⟨B, c', hB, hc', h⟩ := shintaniVec_expDecay (q := q) b hG
  refine ⟨(∑ r : VecIndex q, ∑ s : VecIndex q, ‖projectU (q*q) (Pi.single s 1) r‖) * B, c', by positivity, hc',
    fun r τ hτ => ?_⟩
  rw [shintaniVecU_eq_sum b G r]
  refine (norm_sum_le _ _).trans ?_
  have hs : ∀ s ∈ (Finset.univ : Finset (VecIndex q)), ‖projectU (q*q) (Pi.single s 1) r * shintaniVec (q := q) b G s τ‖ ≤
      ‖projectU (q*q) (Pi.single s 1) r‖ * (B * Real.exp (-c' * τ.im)) := fun s _ => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h s τ hτ) (norm_nonneg _)
  refine (Finset.sum_le_sum hs).trans ?_
  rw [← Finset.sum_mul]
  have : ∑ s : VecIndex q, ‖projectU (q*q) (Pi.single s 1) r‖ ≤
      ∑ r : VecIndex q, ∑ s : VecIndex q, ‖projectU (q*q) (Pi.single s 1) r‖ :=
    Finset.single_le_sum (f := fun r => ∑ s : VecIndex q, ‖projectU (q*q) (Pi.single s 1) r‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ r)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right this (by positivity)

/-- `MvecU b F` is smooth for a regular test function `F`. -/
theorem MvecU_contDiff (b : Bool) {F : ℍ → ℂ} (hF : IsRegTest q F) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (CompactQuotientGreen.coord (MvecU (q := q) b F))
      CompactPoincareSeries.upper := by
  have := vecOp_contDiff b (shintaniVecU (q := q) b F) (shintaniVecU_continuous b hF.2)
    (shintaniVecU_rapid b hF.2)
  rwa [show (fun z => ∫ τ in ModularGroup.fdo, (wB b τ : ℂ) * ∑ r, star (shintaniVecU (q := q) b F r τ) *
      TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ) = MvecU (q := q) b F from
    funext fun z => (MvecU_eq_integral b F z).symm] at this

/-- `MvecU b F` is `Γ₀(q²)`-invariant in the form required by `IsTestFun`. -/
theorem MvecU_equivariant_testFun (b : Bool) (F : ℍ → ℂ) (γ : effectiveGamma0 (q*q)) (z : ℍ) :
    MvecU (q := q) b F (γ • z) = MvecU (q := q) b F z := by
  rw [MvecU_equivariant]
  obtain ⟨a, rfl⟩ := gamma0Projection_surjective (q*q) γ
  rw [character_projection, ClassicalTwistCuspMeans.trivial_nebentypus, one_mul]

/-- **(U3a; route E)** both cusp terms of every cusp split pair to `0` with `projectU θ*G`, for a regular
test function `G` with `Δ (MvecU G) = λ MvecU G`, `λ ≠ 0` (constant term of an eigenfunction has no affine part;
U-version of `kernel_cusp_pairing_zero`). -/
theorem kernel_cusp_pairing_zeroU (b : Bool) {G : ℍ → ℂ} (hG : IsRegTest q G)
    (hev : ∃ lam : ℂ, lam ≠ 0 ∧ CompactQuotientGreen.Delta (MvecU (q := q) b G) = lam • MvecU (q := q) b G)
    (σ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (K0a K0b : VecIndex q → ℍ → ℂ) (C c Y : ℝ) (k : ℕ) (h : IsCuspSplit b σ K0a K0b C c Y k) :
    (IntegrableOn (fun τ => (wtB b τ : ℂ) * ∑ r : VecIndex q, star (shintaniVecU b G r τ) * K0a r τ)
        ModularGroup.fdo ∧
      ∫ τ in ModularGroup.fdo, (wtB b τ : ℂ) * ∑ r : VecIndex q, star (shintaniVecU b G r τ) * K0a r τ = 0) ∧
    (IntegrableOn (fun τ => (wtB b τ : ℂ) * ∑ r : VecIndex q, star (shintaniVecU b G r τ) * K0b r τ)
        ModularGroup.fdo ∧
      ∫ τ in ModularGroup.fdo, (wtB b τ : ℂ) * ∑ r : VecIndex q, star (shintaniVecU b G r τ) * K0b r τ = 0) := by
  obtain ⟨lam, hlam, heig⟩ := hev
  have hR : RegularRep q G := hG.2.toRegularRep
  obtain ⟨-, -, hKa, hKb, hpa, hpb, -⟩ := id h
  have hint0 := cuspSplit_pair_integrable b _ _ (shintaniVecU_continuous b hR) (shintaniVecU_rapid b hR) hKa C k hpa
  have hint1 := cuspSplit_pair_integrable b _ _ (shintaniVecU_continuous b hR) (shintaniVecU_rapid b hR) hKb C k hpb
  obtain ⟨D, κ, Y', -, hκ, hrem⟩ := vecOp_cuspRemainder b (shintaniVecU b G) (shintaniVecU_continuous b hR)
    (shintaniVecU_rapid b hR) (shintaniVecU_expDecay b hG.2) σ K0a K0b C c Y k h hint0 hint1
  have hinv : ∀ γ : CongruenceSubgroup.Gamma0 (q*q), ∀ z, MvecU (q := q) b G (γ • z) = MvecU (q := q) b G z := by
    intro γ z
    have := MvecU_equivariant_testFun b G (gamma0Projection (q*q) γ) z
    rwa [gamma0Projection_smul] at this
  have := cuspSplit_coeffs_zero_of_eigen (q*q) (M := MvecU (q := q) b G) (MvecU_contDiff b hG) hinv hlam
    (fun z => by simpa using congrFun heig z) σ hκ (D := D) (Y := Y') (fun z hz => by
      rw [MvecU_eq_integral_B]; exact hrem z hz)
  exact ⟨⟨hint0, this.1⟩, ⟨hint1, this.2⟩⟩

/-- Cusp decay of `MvecU b G` for a regular representative `G`. -/
theorem MvecU_cuspDecay (b : Bool) {G : ℍ → ℂ} (hG : IsRegTest q G)
    (hev : ∃ lam : ℂ, lam ≠ 0 ∧ CompactQuotientGreen.Delta (MvecU (q := q) b G) = lam • MvecU (q := q) b G) :
    TernaryThetaDomainPairing.AllCuspDecay (MvecU (q := q) b G) := by
  have := vecOp_cuspDecay b (shintaniVecU (q := q) b G) (shintaniVecU_continuous b hG.2.toRegularRep)
    (shintaniVecU_rapid b hG.2.toRegularRep) (shintaniVecU_expDecay b hG.2)
    (fun σ K0a K0b C c Y k h => kernel_cusp_pairing_zeroU b hG hev σ K0a K0b C c Y k h)
  rwa [show (fun z => ∫ τ in ModularGroup.fdo, (wtB b τ : ℂ) *
      ∑ r : VecIndex q, star (shintaniVecU (q := q) b G r τ) * kernelB b r z τ) = MvecU (q := q) b G from
    funext fun z => (MvecU_eq_integral_B b G z).symm] at this

/-- **(U3b, leaf)** `Δ (MvecU F) = MvecU (Δ F)` (copy of `Delta_Mvec`; the Green/Stokes boundary terms cancel
because `projectU ∘ θ*F` is a Weil vector, `S_projectU`, `T_projectU`). -/
theorem Delta_MvecU (b : Bool) {F : ℍ → ℂ} (hF : IsRegTest q F) :
    CompactQuotientGreen.Delta (MvecU (q := q) b F) = MvecU (q := q) b (CompactQuotientGreen.Delta F) := by
  have hR := regularRep_Delta hF
  rw [MvecU_eq_Mgen, MvecU_eq_Mgen]
  exact Delta_Mgen b (shintaniVecU_continuous b hF.2) (shintaniVecU_rapid b hF.2)
    (shintaniVecU_continuous b hR) (shintaniVecU_rapid b hR) (shintaniVecU_Delta b hF)
    (green_fdo_eqU b hF)

/-- **(U3c, leaf)** both gradient cusp terms of every gradient cusp split pair to `0` with `projectU θ*G`
(U-version of `kernel_cusp_grad_pairing_zero`). -/
theorem kernel_cusp_grad_pairing_zeroU (b : Bool) {G : ℍ → ℂ} (hG : IsRegTest q G)
    (hev : ∃ lam : ℂ, lam ≠ 0 ∧ CompactQuotientGreen.Delta (MvecU (q := q) b G) = lam • MvecU (q := q) b G)
    (σ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (K0a K0b : VecIndex q → ℍ → (ℂ →L[ℝ] ℂ)) (C c Y : ℝ) (k : ℕ) (h : IsCuspGradSplit b σ K0a K0b C c Y k) :
    (IntegrableOn (gradPair b (shintaniVecU b G) K0a) ModularGroup.fdo ∧
      ∫ τ in ModularGroup.fdo, gradPair b (shintaniVecU b G) K0a τ = 0) ∧
    (IntegrableOn (gradPair b (shintaniVecU b G) K0b) ModularGroup.fdo ∧
      ∫ τ in ModularGroup.fdo, gradPair b (shintaniVecU b G) K0b τ = 0) := by
  obtain ⟨-, -, -, -, -, -, Sa, Sb, C', c', Y', k', hS, hKa, hKb⟩ := h
  exact gradPair_zero_of_shape b _ hKa hKb
    (kernel_cusp_pairing_zeroU b hG hev σ Sa Sb C' c' Y' k' hS).2

/-- **(U3c)** the hyperbolic gradient of `MvecU b F` decays at every cusp (copy of
`Mvec_hypGradNorm_decay`, via `vecOp_hypGradDecay`). -/
theorem MvecU_hypGradNorm_decay (b : Bool) {F : ℍ → ℂ} (hF : IsRegTest q F)
    (hev : ∃ lam : ℂ, lam ≠ 0 ∧ CompactQuotientGreen.Delta (MvecU (q := q) b F) = lam • MvecU (q := q) b F) :
    TernaryThetaDomainPairing.AllCuspDecay (hypGradNorm (MvecU (q := q) b F)) := by
  have := vecOp_hypGradDecay b (shintaniVecU (q := q) b F) (shintaniVecU_continuous b hF.2)
    (shintaniVecU_rapid b hF.2.toRegularRep) (shintaniVecU_expDecay b hF.2)
    (fun σ K0a K0b C c Y k h => kernel_cusp_grad_pairing_zeroU b hF hev σ K0a K0b C c Y k h)
  rwa [show (fun z => ∫ τ in ModularGroup.fdo, (wtB b τ : ℂ) * ∑ r : VecIndex q,
      star (shintaniVecU (q := q) b F r τ) * kernelB b r z τ) = MvecU (q := q) b F from
    funext fun z => (MvecU_eq_integral_B b F z).symm] at this

/-- **(U3)** `MvecU b F` is a smooth test function for regular `F` (U-copy of `isTestFun_Mvec`). -/
theorem isTestFun_MvecU (b : Bool) {F : ℍ → ℂ} (hF : IsRegTest q F) (hev : DeltaEigenAE q F) :
    IsTestFun (q := q) (MvecU (q := q) b F) := by
  obtain ⟨lam, hl, he⟩ := hev
  have hM : CompactQuotientGreen.Delta (MvecU (q := q) b F) = lam • MvecU (q := q) b F := by
    rw [Delta_MvecU b hF, MvecU_congr_ae_domain b he, MvecU_smul]
  exact ⟨MvecU_contDiff b hF, MvecU_equivariant_testFun b F, MvecU_cuspDecay b hF ⟨lam, hl, hM⟩,
    by rw [hM]; exact allCuspDecay_smul (MvecU_cuspDecay b hF ⟨lam, hl, hM⟩) lam,
    MvecU_hypGradNorm_decay b hF ⟨lam, hl, hM⟩⟩

/-- The witness predicate for `MopU` (copy of `MopWitness`). -/
def MopWitnessU (b : Bool) (f : DomainL2 (q*q)) (F : ℍ → ℂ) : Prop :=
  f ∈ CuspidalZeroModeClosed.closedSubmodule (1 : DirichletCharacter ℂ (q*q)) ∧
  (IsRegTest q F ∧ DeltaEigenAE q F) ∧
  CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) f
    =ᵐ[volume.restrict (domain (q*q))] F ∧
  MemLp (MvecU (q := q) b F) 2 (volume.restrict (gamma0Domain (q*q)))

/-- **The operator `M_U = θ ∘ projectU ∘ θ*` on the regular class** (copy of `Mop` with `MvecU`). -/
def MopU (b : Bool) (f : DomainL2 (q*q)) : DomainL2 (q*q) := by
  classical
  exact if h : ∃ F, MopWitnessU b f F then h.choose_spec.2.2.2.toLp (MvecU (q := q) b h.choose) else 0

theorem MopU_ae_volume_of_witness (b : Bool) {f : DomainL2 (q*q)} {F : ℍ → ℂ} (hF : MopWitnessU b f F) :
    CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) (MopU b f)
      =ᵐ[volume] MvecU (q := q) b F := by
  classical
  have h : ∃ F, MopWitnessU b f F := ⟨F, hF⟩
  have hM : MopU b f = h.choose_spec.2.2.2.toLp (MvecU (q := q) b h.choose) := by
    unfold MopU; rw [dif_pos h]
  have hae : F =ᵐ[volume.restrict (domain (q*q))] h.choose :=
    hF.2.2.1.symm.trans h.choose_spec.2.2.1
  have hE : MvecU (q := q) b h.choose = MvecU (q := q) b F := (MvecU_congr_ae_domain b hae).symm
  rw [← hE]
  have h2 : ((MopU b f : DomainL2 (q*q)) : ℍ → ℂ) =ᵐ[volume.restrict (gamma0Domain (q*q))]
      MvecU (q := q) b h.choose := by
    rw [hM]; exact h.choose_spec.2.2.2.coeFn_toLp
  have h1 := (EquivariantDomainL2.ae_domain_iff (character (1 : DirichletCharacter ℂ (q*q)))
    (CuspidalZeroMode.representative_automorphic _ _) (fun g z => MvecU_equivariant b h.choose g z)).mp
    ((CuspidalZeroMode.representative_ae_domain _ _).trans h2)
  exact h1

theorem MopU_ae_of_witness (b : Bool) {f : DomainL2 (q*q)} {F : ℍ → ℂ} (hF : MopWitnessU b f F) :
    CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) (MopU b f)
      =ᵐ[volume.restrict (domain (q*q))] MvecU (q := q) b F :=
  ae_restrict_of_ae (MopU_ae_volume_of_witness b hF)

theorem mopWitnessU_of_regTest (b : Bool) {f : DomainL2 (q*q)} {F : ℍ → ℂ}
    (hf : f ∈ CuspidalZeroModeClosed.closedSubmodule (1 : DirichletCharacter ℂ (q*q)))
    (hF : IsRegTest q F) (hev : DeltaEigenAE q F)
    (hrep : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) f
      =ᵐ[volume.restrict (domain (q*q))] F) : MopWitnessU b f F :=
  ⟨hf, ⟨hF, hev⟩, hrep, memLp_of_testFun (isTestFun_MvecU b hF hev)⟩

/-- `MopU` represents `MvecU` on the regular class. -/
theorem MopU_represents (b : Bool) {f : DomainL2 (q*q)} {F : ℍ → ℂ}
    (hf : f ∈ CuspidalZeroModeClosed.closedSubmodule (1 : DirichletCharacter ℂ (q*q)))
    (hF : IsRegTest q F) (hev : DeltaEigenAE q F)
    (hrep : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) f
      =ᵐ[volume.restrict (domain (q*q))] F) :
    CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) (MopU b f)
      =ᵐ[volume.restrict (domain (q*q))] MvecU (q := q) b F :=
  MopU_ae_of_witness b (mopWitnessU_of_regTest b hf hF hev hrep)

/-- **(U6) PSD.**  `⟪f, MopU f⟫ = ‖projectU θ*F‖² ≥ 0` (copy of `mop_psd`: the ported
`even_adjoint/odd_adjoint` with `G = projectU ∘ θ*F` gives `pair θ*F G`, which equals `pair G G` since
`projectU` is the self-adjoint idempotent `projectU_self_adjoint`, `projectU_idempotent`, and `pair` is the
`gram`-sum; `FiniteVectorPetersson.mass_nonneg`). -/
theorem mopU_psd (b : Bool) (f : DomainL2 (q*q))
    (hf : f ∈ CuspidalZeroModeClosed.closedSubmodule (1 : DirichletCharacter ℂ (q*q)))
    (F : ℍ → ℂ) (hF : IsRegTest q F) (hev : DeltaEigenAE q F)
    (hrep : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) f
      =ᵐ[volume.restrict (domain (q*q))] F) :
    ∃ r : ℝ, 0 ≤ r ∧ ⟪f, MopU b f⟫_ℂ = (r : ℂ) := by
  have hpsd : ∃ r : ℝ, 0 ≤ r ∧ (coveringDegree (q*q) : ℂ)⁻¹ *
      ∫ z in domain (q*q), star (F z) * MvecU (q := q) b F z = (r : ℂ) := by
    have hR := hF.2
    have hL : FiniteVectorPetersson.pair b (shintaniVec (q := q) b F) (shintaniVecU (q := q) b F) =
        FiniteVectorPetersson.pair b (shintaniVecU (q := q) b F) (shintaniVecU (q := q) b F) := by
      unfold FiniteVectorPetersson.pair
      refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
      simp only
      congr 1
      have h1 := projectU_self_adjoint (q*q) (fun s => shintaniVec (q := q) b F s τ)
        (projectU (q*q) (fun s => shintaniVec (q := q) b F s τ))
      rw [projectU_idempotent] at h1
      exact h1.symm
    cases b
    · have hc := fun r => TernaryThetaAffineProjectedContinuity.even (q*q) F hF.2.continuous hF.2.decay r
      have hr := fun r => TernaryThetaAffineProjectedDecay.even_rapid (q*q) F hF.2.continuous hF.2.decay
        hF.2.integrable hF.2.mean r
      have hG := projectU_components (V := fun s τ => TernaryThetaAffineProjectedLifts.even (q*q) F s τ) hc hr
      have h := TernaryThetaAffineProjectedAdjoint.even_adjoint (q*q) F hF.2.continuous hF.2.decay
        (shintaniVecU (q := q) false F) (fun r => (hG r).1) (fun r => (hG r).2)
      refine ⟨FiniteVectorPetersson.mass false (shintaniVecU (q := q) false F),
        FiniteVectorPetersson.mass_nonneg false _, ?_⟩
      rw [← FiniteVectorPetersson.pair_self false, ← hL]
      exact h.symm
    · have hc := fun r => TernaryThetaAffineProjectedContinuity.odd (q*q) F hF.2.continuous hF.2.decay r
      have hr := fun r => TernaryThetaAffineProjectedDecay.odd_rapid (q*q) F hF.2.continuous hF.2.decay
        hF.2.integrable hF.2.mean r
      have hG := projectU_components (V := fun s τ => TernaryThetaAffineProjectedLifts.odd (q*q) F s τ) hc hr
      have h := TernaryThetaAffineProjectedAdjoint.odd_adjoint (q*q) F hF.2.continuous hF.2.decay
        (shintaniVecU (q := q) true F) (fun r => (hG r).1) (fun r => (hG r).2)
      refine ⟨FiniteVectorPetersson.mass true (shintaniVecU (q := q) true F),
        FiniteVectorPetersson.mass_nonneg true _, ?_⟩
      rw [← FiniteVectorPetersson.pair_self true, ← hL]
      exact h.symm
  obtain ⟨r, hr, hpos⟩ := hpsd
  refine ⟨r, hr, ?_⟩
  rw [← hpos]
  have hA1 := CuspidalZeroMode.representative_ae_domain (1 : DirichletCharacter ℂ (q*q)) f
  have hA2 := CuspidalZeroMode.representative_ae_domain (1 : DirichletCharacter ℂ (q*q)) (MopU b f)
  have hau1 := CuspidalZeroMode.representative_automorphic (1 : DirichletCharacter ℂ (q*q)) f
  have hau2 := CuspidalZeroMode.representative_automorphic (1 : DirichletCharacter ℂ (q*q)) (MopU b f)
  have hM := MopU_represents b hf hF hev hrep
  generalize CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) f = R at *
  generalize CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) (MopU b f) = R' at *
  have hinner : ⟪f, MopU b f⟫_ℂ = ∫ z in gamma0Domain (q*q), star (R z) * R' z := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hA1, hA2] with z h1 h2
    rw [h1, h2]
    simp [mul_comm]
  have hint : IntegrableOn (fun z => star (R z) * R' z) (gamma0Domain (q*q)) := by
    have := MeasureTheory.L2.integrable_inner (𝕜 := ℂ) f (MopU b f)
    refine this.congr ?_
    filter_upwards [hA1, hA2] with z h1 h2
    rw [h1, h2]
    simp [mul_comm]
  have hinv : ∀ g : effectiveGamma0 (q*q), ∀ z : ℍ, star (R (g • z)) * R' (g • z) = star (R z) * R' z := by
    intro g z
    rw [hau1, hau2]
    have hn : ‖character (1 : DirichletCharacter ℂ (q*q)) g‖ = 1 := norm_character _ g
    have h1 : star (character (1 : DirichletCharacter ℂ (q*q)) g) * character (1 : DirichletCharacter ℂ (q*q)) g = 1 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
    calc _ = (star (character (1 : DirichletCharacter ℂ (q*q)) g) * character (1 : DirichletCharacter ℂ (q*q)) g)
          * (star (R z) * R' z) := by simp only [star_mul']; ring
      _ = _ := by rw [h1, one_mul]
  haveI : ((group (q*q)).subgroupOf (effectiveGamma0 (q*q))).FiniteIndex :=
    ⟨(coveringDegree_pos (q*q)).ne'⟩
  have hscale := FiniteIndexDomainIntegral.integral_subgroup (effectiveGamma0 (q*q)) (group (q*q))
    (group_le (q*q)) (fun z => star (R z) * R' z) hinv hint
  have hdom : ∫ z in domain (q*q), star (R z) * R' z =
      ∫ z in domain (q*q), star (F z) * MvecU (q := q) b F z := by
    refine integral_congr_ae ?_
    filter_upwards [hrep, hM] with z h1 h2
    rw [h1, h2]
  rw [hinner, ← hdom]
  change _ = (coveringDegree (q*q) : ℂ)⁻¹ * ∫ z in subgroupDomain (group (q*q)), star (R z) * R' z
  rw [hscale]
  have : (coveringDegree (q*q) : ℂ) ≠ 0 := by exact_mod_cast (coveringDegree_pos (q*q)).ne'
  change _ = (coveringDegree (q*q) : ℂ)⁻¹ * ((coveringDegree (q*q) : ℂ) * _)
  rw [← mul_assoc, inv_mul_cancel₀ this, one_mul]
  rfl

/-- **(U4, leaf)** `MopU` preserves Laplace eigenvectors (copy of `Mop_laplacian_eigen`; needs
`Delta_MvecU : Δ (MvecU F) = MvecU (Δ F)`, the copy of `Delta_Mvec`, with the projected vector in place of `θ*F`:
the Green/Stokes boundary terms cancel because `projectU ∘ θ*F` is a Weil vector, `S_projectU`, `T_projectU`). -/
theorem MopU_laplacian_eigen (b : Bool) (lam : ℂ) (hlam : lam ≠ 0) {f : DomainL2 (q*q)} {F : ℍ → ℂ}
    (hf : f ∈ CuspidalZeroModeClosed.closedSubmodule (1 : DirichletCharacter ℂ (q*q)))
    (hF : IsRegTest q F)
    (hrep : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) f
      =ᵐ[volume.restrict (domain (q*q))] F)
    (hd : f ∈ Domain (character (1 : DirichletCharacter ℂ (q*q)))
      (norm_character (1 : DirichletCharacter ℂ (q*q))))
    (he : (laplacian (character (1 : DirichletCharacter ℂ (q*q)))
      (norm_character (1 : DirichletCharacter ℂ (q*q))) ⟨f, hd⟩ : DomainL2 (q*q)) = lam • f) :
    ∃ hd' : MopU b f ∈ Domain (character (1 : DirichletCharacter ℂ (q*q)))
        (norm_character (1 : DirichletCharacter ℂ (q*q))),
      (laplacian (character (1 : DirichletCharacter ℂ (q*q)))
          (norm_character (1 : DirichletCharacter ℂ (q*q))) ⟨MopU b f, hd'⟩ : DomainL2 (q*q)) =
        lam • MopU b f := by
  have hDF := Delta_ae_of_eigen lam hF hrep hd he
  have hM := MopU_represents b hf hF ⟨lam, hlam, hDF⟩ hrep
  have hMF := isTestFun_MvecU (q := q) b hF ⟨lam, hlam, hDF⟩
  obtain ⟨hd', hΔ'⟩ := mem_domain_of_testFun (MopU b f) _ hM hMF
  refine ⟨hd', ?_⟩
  apply DomainL2_eq_of_ae_principal
  have hR := CuspidalZeroMode.representative_smul (1 : DirichletCharacter ℂ (q*q)) lam (MopU b f)
  refine hΔ'.trans ?_
  have hR' : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) (lam • MopU b f)
      =ᵐ[volume.restrict (domain (q*q))] lam • MvecU (q := q) b F := by
    filter_upwards [ae_restrict_of_ae hR, hM] with z h1 h2
    rw [h1]; simp [h2]
  refine Filter.EventuallyEq.trans ?_ hR'.symm
  rw [Delta_MvecU b hF, MvecU_congr_ae_domain b hDF, MvecU_smul]

/-- **(U4, leaf)** `MopU f` is cuspidal (copy of `Mop_mem_cusp`; from `isTestFun_MvecU` and `Delta_MvecU`). -/
theorem MopU_mem_cusp (b : Bool) (lam : ℂ) (hlam : lam ≠ 0) {f : DomainL2 (q*q)} {F : ℍ → ℂ}
    (hf : f ∈ CuspidalZeroModeClosed.closedSubmodule (1 : DirichletCharacter ℂ (q*q)))
    (hF : IsRegTest q F)
    (hrep : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) f
      =ᵐ[volume.restrict (domain (q*q))] F)
    (hd : f ∈ Domain (character (1 : DirichletCharacter ℂ (q*q)))
      (norm_character (1 : DirichletCharacter ℂ (q*q))))
    (he : (laplacian (character (1 : DirichletCharacter ℂ (q*q)))
      (norm_character (1 : DirichletCharacter ℂ (q*q))) ⟨f, hd⟩ : DomainL2 (q*q)) = lam • f) :
    MopU b f ∈ CuspidalZeroModeClosed.closedSubmodule (1 : DirichletCharacter ℂ (q*q)) := by
  have hDF := Delta_ae_of_eigen lam hF hrep hd he
  have hMF := isTestFun_MvecU (q := q) b hF ⟨lam, hlam, hDF⟩
  have heig : ∀ z, CompactQuotientGreen.Delta (MvecU (q := q) b F) z = lam * MvecU (q := q) b F z := by
    intro z
    rw [Delta_MvecU b hF, MvecU_congr_ae_domain b hDF, MvecU_smul]
    rfl
  exact mem_cusp_of_decay _ _ (MopU_represents b hf hF ⟨lam, hlam, hDF⟩ hrep) hMF.continuous hMF.2.1 hMF.2.2.1 hMF.1 lam heig

theorem shintaniVecU_reflection (b : Bool) (F : ℍ → ℂ)
    (hF : ∀ g : Gamma0 (q*q), ∀ z, F (g.val • z) = F z) (r : VecIndex q) (τ : ℍ) :
    shintaniVecU (q := q) b (fun w => F (J • w)) r τ = shintaniVecU (q := q) b F (resRefl (q*q) r) τ := by
  have h : (fun s => shintaniVec (q := q) b (fun w => F (J • w)) s τ) =
      fun s => shintaniVec (q := q) b F (resRefl (q*q) s) τ := by
    funext s
    cases b
    · exact lift_reflection_even _ _ hF s τ
    · exact lift_reflection_odd _ _ hF s τ
  simp only [shintaniVecU, h]
  exact congrFun (reflection_projectU (q*q) (fun s => shintaniVec (q := q) b F s τ)) r

/-- `MvecU` commutes with the reflection, for `Γ₀(q²)`-invariant sources. -/
theorem MvecU_reflection (b : Bool) (F : ℍ → ℂ)
    (hF : ∀ g : Gamma0 (q*q), ∀ z, F (g.val • z) = F z) (z : ℍ) :
    MvecU (q := q) b (fun w => F (J • w)) z = MvecU (q := q) b F (J • z) := by
  have key : ∀ r τ, shintaniVecU (q := q) b (fun w => F (J • w)) r τ =
      shintaniVecU (q := q) b F (resRefl (q*q) r) τ := shintaniVecU_reflection b F hF
  cases b
  · simp only [MvecU, AffineVectorInverse.even, key, even_reflection]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    beta_reduce
    congr 1
    refine Fintype.sum_equiv (Function.Involutive.toPerm (resRefl (q*q)) (resRefl_involutive (q*q))) _ _ ?_
    intro r
    simp [Function.Involutive.toPerm, resRefl_involutive]
  · simp only [MvecU, AffineVectorInverse.odd, key, odd_reflection]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    beta_reduce
    congr 1
    refine Fintype.sum_equiv (Function.Involutive.toPerm (resRefl (q*q)) (resRefl_involutive (q*q))) _ _ ?_
    intro r
    simp [Function.Involutive.toPerm, resRefl_involutive]

theorem MvecU_congr_ae (b : Bool) {F G : ℍ → ℂ} (h : F =ᵐ[volume] G) :
    MvecU (q := q) b F = MvecU (q := q) b G := by
  have hs : shintaniVec (q := q) b F = shintaniVec (q := q) b G := by
    funext r τ
    cases b <;>
    · simp only [shintaniVec, TernaryThetaAffineProjectedLifts.even,
        TernaryThetaAffineProjectedLifts.odd]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae h] with w hw
      rw [hw]
  have hU : shintaniVecU (q := q) b F = shintaniVecU (q := q) b G := by
    funext r τ; simp only [shintaniVecU, hs]
  funext z
  cases b <;> simp only [MvecU, hU]

/-- **(U5)** `MopU` commutes with the reflection on eigenvectors (copy of `Mop_reflection_eigen`). -/
theorem MopU_reflection_eigen (b : Bool) (par : ℂ) {g : DomainL2 (q*q)} {F : ℍ → ℂ}
    (hg : g ∈ CuspidalZeroModeClosed.closedSubmodule (1 : DirichletCharacter ℂ (q*q)))
    (hF : IsRegTest q F) (hev : DeltaEigenAE q F)
    (hrep : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) g
      =ᵐ[volume.restrict (domain (q*q))] F)
    (hR : OriginalReflection.operator (1 : DirichletCharacter ℂ (q*q)) g = par • g) :
    OriginalReflection.operator (1 : DirichletCharacter ℂ (q*q)) (MopU b g) = par • MopU b g := by
  have hFinv : ∀ γ : Gamma0 (q*q), ∀ z, F (γ.val • z) = F z := fun γ z => hF.1.gamma0_inv γ.val γ.property z
  have hgF : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) g =ᵐ[volume] F :=
    ae_eq_of_ae_principal (representative_gamma0_invariant _) hFinv hrep
  have hM : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) (MopU b g) =ᵐ[volume]
      MvecU (q := q) b F :=
    ae_eq_of_ae_principal (representative_gamma0_invariant _) (MvecU_invariant b _)
      (MopU_represents b hg hF hev hrep)
  have hFJ : (fun w => F (J • w)) =ᵐ[volume] par • F := by
    have h1 := OriginalReflection.operator_representative (1 : DirichletCharacter ℂ (q*q)) g
    rw [hR] at h1
    have h2 := (measurePreserving_smul J volume).quasiMeasurePreserving.ae_eq_comp hgF
    have h3 := CuspidalZeroMode.representative_smul (1 : DirichletCharacter ℂ (q*q)) par g
    filter_upwards [h1, h2, h3, hgF] with z a1 a2 a3 a4
    simp only [Function.comp_def] at a2
    rw [← a2, ← a1, a3]
    simp [a4]
  apply DomainL2_eq_of_ae_principal
  have hA := OriginalReflection.operator_representative (1 : DirichletCharacter ℂ (q*q)) (MopU b g)
  have hA' := (measurePreserving_smul J volume).quasiMeasurePreserving.ae_eq_comp hM
  have h3 := CuspidalZeroMode.representative_smul (1 : DirichletCharacter ℂ (q*q)) par (MopU b g)
  have hC : MvecU (q := q) b (fun w => F (J • w)) = par • MvecU (q := q) b F := by
    rw [MvecU_congr_ae b hFJ, MvecU_smul]
  refine ae_restrict_of_ae ?_
  filter_upwards [hA, hA', h3, hM] with z a1 a2 a3 a4
  simp only [Function.comp_def] at a2
  have := congrFun hC z
  rw [MvecU_reflection b F hFinv z] at this
  rw [a1, a2, a3, Pi.smul_apply, a4]
  exact this

/-- `projectU` preserves the Weil law (`S_projectU`, `T_projectU`, `projectU_mem`). -/
theorem isWeil_projectU {N : ℕ} [NeZero N] (b : Bool) {A : Equiv.VecFun N} (hA : Equiv.IsWeil N b A) :
    Equiv.IsWeil N b (fun r τ => projectU N (fun s => A s τ) r) where
  translate τ r := by
    have : (fun s => A s (TernaryThetaCosetTranslation.translate τ)) = TernaryThetaAffineSourceSpace.T N (fun s => A s τ) :=
      funext fun s => hA.translate τ s
    simp only [this]
    rw [T_projectU]
  inverted τ r := by
    have : (fun s => A s (TernaryThetaFourierInversion.inverted τ)) =
        Equiv.sFactor N b τ • TernaryThetaAffineSourceSpace.S N (fun s => A s τ) :=
      funext fun s => hA.inverted τ s
    simp only [this, map_smul, Pi.smul_apply, smul_eq_mul]
    rw [S_projectU]
  fixed τ := by
    intro h r
    exact projectU_mem N (fun s => A s τ) ⟨h.val, Subgroup.subset_closure (Or.inl h.property)⟩ r

open HalfPlaneRapidDecay in
theorem MvecU_eq_pair (b : Bool) (G : ℍ → ℂ) (z : ℍ) :
    MvecU (q := q) b G z =
      FiniteVectorPetersson.pair b (Equiv.kernelVec (q := q) b z) (shintaniVecU (q := q) b G) := by
  cases b <;>
  · simp only [MvecU, Equiv.kernelVec, AffineVectorInverse.even, AffineVectorInverse.odd,
      FiniteVectorPetersson.pair, AffineCompactAdjoint.evenWeight, AffineCompactAdjoint.oddWeight,
      RapidPeterssonPairing.weight, Bool.false_eq_true, if_false, if_true]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    simp only [mul_comm]

open HalfPlaneRapidDecay in
/-- `shintaniVecU F` is a Weil vector, continuous and rapidly decaying, for `F` in the Hecke test class. -/
theorem isWeil_shintaniVecU (b : Bool) {F : ℍ → ℂ} (hF : Equiv.IsHeckeTest (q * q) F) :
    Equiv.IsWeil (q * q) b (shintaniVecU (q := q) b F) ∧ (∀ s, Continuous (shintaniVecU (q := q) b F s)) ∧
      (∀ s, Rapid (shintaniVecU (q := q) b F s)) := by
  obtain ⟨hW, hc, hr⟩ := Equiv.isWeil_shintaniVec (q := q) b hF
  exact ⟨isWeil_projectU b hW, fun s => (projectU_components hc hr s).1,
    fun s => (projectU_components hc hr s).2⟩

variable (p : ℕ) [Fact p.Prime]

/-- **(U5)** `MvecU b (T_p F) = T_p (MvecU b F)` for `F` in the Hecke test class and `p ∤ 2q`
(copy of `Equiv.Mvec_hecke` with the vector lift `projectU ∘ θ*F`; `tauHecke_projectU`). -/
theorem MvecU_hecke (hgood : ¬ p ∣ 2 * q) (b : Bool) {F : ℍ → ℂ} (hF : Equiv.IsHeckeTest (q * q) F) (z : ℍ) :
    MvecU (q := q) b (PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ (q * q)) F) z =
      PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ (q * q)) (MvecU (q := q) b F) z := by
  have hp2 : p ≠ 2 := by
    rintro rfl; exact hgood (dvd_mul_right _ _)
  set h := OriginalAffineThetaPrimeHecke.coprime p q hgood
  obtain ⟨hWF, hFc, hFr⟩ := isWeil_shintaniVecU (q := q) b hF
  have hK := fun w : ℍ => Equiv.isWeil_kernel (q * q) b w
  have hKe : ∀ w, Equiv.kernelVec (q := q) b w = fun s τ => if b then TernaryThetaAffineProjectedKernels.odd (q * q) s w τ
      else TernaryThetaAffineProjectedKernels.even (q * q) s w τ := fun w => rfl
  have e1 : MvecU (q := q) b (PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ (q * q)) F) z =
      FiniteVectorPetersson.pair b (Equiv.tauHecke p (q * q) h b (Equiv.kernelVec (q := q) b z))
        (shintaniVecU (q := q) b F) := by
    rw [MvecU_eq_pair]
    have : shintaniVecU (q := q) b (PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ (q * q)) F) =
        Equiv.tauHecke p (q * q) h b (shintaniVecU (q := q) b F) := by
      funext r τ
      have e : (fun s => shintaniVec (q := q) b (PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ (q * q)) F) s τ) =
          fun s => Equiv.tauHecke p (q * q) h b (fun s τ => shintaniVec (q := q) b F s τ) s τ :=
        funext fun s => Equiv.shintaniVec_hecke p q hgood b hF s τ
      unfold shintaniVecU
      rw [e]
      exact (tauHecke_projectU (q*q) p h b (fun s τ => shintaniVec (q := q) b F s τ) r τ).symm
    have hsa := Equiv.tauHecke_selfAdjoint (p := p) (N := q * q) (h := h) hp2 b (Equiv.kernelVec (q := q) b z)
      (shintaniVecU (q := q) b F) (hKe z ▸ (hK z).1) hWF (fun r => by simpa [hKe] using (hK z).2.1 r) hFc
      (fun r => by simpa [hKe] using (hK z).2.2 r) hFr
    rw [this]; exact hsa.symm
  rw [e1]
  have hMv : MvecU (q := q) b F = fun w => FiniteVectorPetersson.pair b (Equiv.kernelVec (q := q) b w)
      (shintaniVecU (q := q) b F) := funext fun w => MvecU_eq_pair b F w
  rw [hMv]
  have htk : ∀ r τ, Equiv.tauHecke p (q * q) h b (Equiv.kernelVec (q := q) b z) r τ =
      PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ (q * q)) (fun w => Equiv.kernelVec (q := q) b w r τ) z := by
    intro r τ
    exact (Equiv.tauHecke_kernel p (q * q) h hp2 b r z τ).symm
  have hint : ∀ i, IntegrableOn (fun τ => (RapidPeterssonPairing.weight b τ : ℂ) *
      ∑ r, Equiv.kernelVec (q := q) b (PrimeHeckeAction.real p i • z) r τ * star (shintaniVecU (q := q) b F r τ))
      ModularGroup.fdo := by
    intro i
    simp_rw [Finset.mul_sum]
    refine integrable_finset_sum _ fun r _ => ?_
    exact Equiv.integrableOn_pairTerm b (by simpa [hKe] using (hK _).2.1 r) (hFc r)
      (by simpa [hKe] using (hK _).2.2 r) (hFr r)
  unfold FiniteVectorPetersson.pair PrimeHeckeAction.apply PrimeHeckeAction.sum
  simp_rw [← integral_const_mul]
  rw [← integral_finset_sum _ (fun i _ => (hint i).const_mul _), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  simp only [htk, PrimeHeckeAction.apply, PrimeHeckeAction.sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- **(U5)** `MopU` commutes with `T_p`, `p ∤ 2q` (copy of `Mop_hecke_eigen` via `MvecU_hecke`). -/
theorem MopU_hecke_eigen (b : Bool) (p : ℕ) [Fact p.Prime]
    (hpq : p.Coprime (q*q)) (hp2 : p ≠ 2) (μ : ℂ) {g : DomainL2 (q*q)} {F : ℍ → ℂ}
    (hgc : g ∈ CuspidalZeroModeClosed.closedSubmodule (1 : DirichletCharacter ℂ (q*q)))
    (hF : IsRegTest q F) (hev : DeltaEigenAE q F)
    (hgF : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) g
      =ᵐ[volume.restrict (domain (q*q))] F)
    (hT : PrimeHeckeL2.operator p hpq (1 : DirichletCharacter ℂ (q*q)) g = μ • g) :
    PrimeHeckeL2.operator p hpq (1 : DirichletCharacter ℂ (q*q)) (MopU b g) = μ • MopU b g := by
  have hgood : ¬ p ∣ 2 * q := by
    intro hd
    rcases (Nat.Prime.dvd_mul (Fact.out : p.Prime)).mp hd with h2 | h2
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp h2)
    · exact (Fact.out : p.Prime).one_lt.ne' (Nat.Coprime.eq_one_of_dvd hpq (h2.mul_right q))
  have hFinv : ∀ γ : Gamma0 (q*q), ∀ z, F (γ.val • z) = F z :=
    fun γ z => hF.1.gamma0_inv γ.val γ.property z
  have hHT : Equiv.IsHeckeTest (q*q) F :=
    ⟨hF.2.continuous, fun γ hγ z => hF.1.gamma0_inv γ hγ z, hF.2.decay, hF.2.integrable, hF.2.mean⟩
  have hgF' : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) g =ᵐ[volume] F :=
    ae_eq_of_ae_principal (representative_gamma0_invariant _) hFinv hgF
  have hM : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) (MopU b g) =ᵐ[volume]
      MvecU (q := q) b F :=
    ae_eq_of_ae_principal (representative_gamma0_invariant _)
      (fun γ z => MvecU_invariant b F γ z) (MopU_represents b hgc hF hev hgF)
  have hL : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q))
      (PrimeHeckeL2.operator p hpq (1 : DirichletCharacter ℂ (q*q)) (MopU b g)) =ᵐ[volume]
      PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ (q*q)) (MvecU (q := q) b F) :=
    (OriginalPrimeHecke.representative_operator p hpq (1 : DirichletCharacter ℂ (q*q)) (MopU b g)).trans
      (PrimeHeckeSection.apply_ae_congr p (1 : DirichletCharacter ℂ (q*q)) hM)
  have hR1 : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q))
      (PrimeHeckeL2.operator p hpq (1 : DirichletCharacter ℂ (q*q)) g) =ᵐ[volume]
      PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ (q*q)) F :=
    (OriginalPrimeHecke.representative_operator p hpq (1 : DirichletCharacter ℂ (q*q)) g).trans
      (PrimeHeckeSection.apply_ae_congr p (1 : DirichletCharacter ℂ (q*q)) hgF')
  have hAF : PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ (q*q)) F =ᵐ[volume] μ • F := by
    rw [hT] at hR1
    filter_upwards [hR1, CuspidalZeroMode.representative_smul (1 : DirichletCharacter ℂ (q*q)) μ g, hgF']
      with z a1 a2 a3
    rw [← a1, a2]; simp [a3]
  have hC : PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ (q*q)) (MvecU (q := q) b F) =
      μ • MvecU (q := q) b F := by
    funext z
    rw [← MvecU_hecke p hgood b hHT z, MvecU_congr_ae_domain b (ae_restrict_of_ae hAF), MvecU_smul]
  apply DomainL2_eq_of_ae_principal
  refine ae_restrict_of_ae ?_
  filter_upwards [hL, CuspidalZeroMode.representative_smul (1 : DirichletCharacter ℂ (q*q)) μ (MopU b g), hM]
    with z a1 a2 a3
  rw [a1, hC, a2]
  simp [a3]

/-- `MopU` maps a regular element of `V` into `V` (copy of `Mop_mem_V`). -/
theorem MopU_mem_V (b : Bool) (lam par : ℝ) (hlam : lam ≠ 0) (μ : ℕ → ℝ) {v : DomainL2 (q*q)} {F : ℍ → ℂ}
    (hv : v ∈ jointEigenspace (q := q) lam par μ) (hF : IsRegTest q F)
    (hrep : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) v
      =ᵐ[volume.restrict (domain (q*q))] F) :
    MopU b v ∈ jointEigenspace (q := q) lam par μ := by
  obtain ⟨hv1, ⟨hd, hv2⟩, hv3, hv4⟩ := hv
  have hlamC : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam
  have hev : DeltaEigenAE q F := ⟨(lam : ℂ), hlamC, Delta_ae_of_eigen (lam : ℂ) hF hrep hd hv2⟩
  obtain ⟨hd', hl⟩ := MopU_laplacian_eigen b (lam : ℂ) hlamC hv1 hF hrep hd hv2
  refine ⟨MopU_mem_cusp b (lam : ℂ) hlamC hv1 hF hrep hd hv2, ⟨hd', hl⟩, ?_, ?_⟩
  · exact MopU_reflection_eigen b (par : ℂ) hv1 hF hev hrep hv3
  · intro p hp hpq h2
    haveI : Fact p.Prime := ⟨hp⟩
    exact MopU_hecke_eigen b p hpq h2 (μ p : ℂ) hv1 hF hev hrep (hv4 p hp hpq h2)

end DirichletWeylBound.POS.Unit
