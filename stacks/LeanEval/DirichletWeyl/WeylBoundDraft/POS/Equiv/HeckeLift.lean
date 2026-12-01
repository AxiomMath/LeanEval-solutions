module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeTau
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Assembly
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Operator
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedContinuity
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckePointwise

set_option maxSynthPendingDepth 3

/-!
# EQ-T1, EQ-T2, EQ-T4: the Hecke operator intertwines `θ*` and `Mvec`

* **EQ-T1** `pairing_hecke_switch`: `z`-side self-adjointness of `T_p` for the *pointwise* pairing integral over `domain N`.
* **EQ-T2** `shintaniVec_hecke`: `θ*(T_p F) = 𝒯_p (θ* F)`.
* **EQ-W′** `isWeil_kernel`, `isWeil_shintaniVec`: `Θ(z,·)` and `θ*F` satisfy the Weil law of parity `b`.
* **EQ-T4** `Mvec_hecke`: `Mvec b (T_p F) = T_p (Mvec b F)` for `F` in the test class.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Equiv
open DirichletWeylBound.POS
open UpperHalfPlane MeasureTheory CongruenceSubgroup
open TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates TernaryThetaPrincipalDomain
open TernaryThetaSelectedDilation TernaryThetaAffineSourceSpace

/-- **Test class for the Hecke commutation**: continuous, `Γ₀(N)`-invariant, rapidly decaying at every cusp, and
cuspidal in the sense `∫_{domain N} conj F = 0` (orthogonal to the constants; this is what makes `θ*F` rapidly
decaying, `TernaryThetaAffineProjectedDecay`). -/
def IsHeckeTest (N : ℕ) (F : ℍ → ℂ) : Prop :=
  Continuous F ∧ (∀ g ∈ Gamma0 N, ∀ z, F (g • z) = F z) ∧ TernaryThetaDomainPairing.AllCuspDecay F ∧
    IntegrableOn (fun z => star (F z)) (domain N) ∧ (∫ z in domain N, star (F z)) = 0

lemma nebentypus_one {N : ℕ} (g : Gamma0 N) :
    KloostermanCosets.nebentypus (1 : DirichletCharacter ℂ N) g = 1 := by
  rw [KloostermanCosets.nebentypus_apply, inv_one]
  have hu : IsUnit (g.val 1 1 : ZMod N) := KloostermanCosets.Gamma0Map_isUnit g
  rw [MulChar.one_apply hu, one_pow]

/-- Cusp decay is preserved by the prime Hecke action (finite sum of `F ∘ γ_i ∘ α_j`, with
`Im (α_j z) ≥ Im z / p`). -/
lemma allCuspDecay_hecke (p N : ℕ) [Fact p.Prime] (hpN : p.Coprime N) {F : ℍ → ℂ}
    (hd : TernaryThetaDomainPairing.AllCuspDecay F) :
    TernaryThetaDomainPairing.AllCuspDecay (PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ N) F) := by
  intro σ
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  choose A hA b hb Y hY using fun i : PrimeHeckeRepresentatives.Index p =>
    hd (PrimeHeckeReduction.gamma p σ i)
  haveI : Nonempty (PrimeHeckeRepresentatives.Index p) := ⟨OnePoint.infty⟩
  obtain ⟨i0, hi0⟩ := Finite.exists_min b
  have hc : (0:ℝ) ≤ (Real.sqrt p)⁻¹ := by positivity
  refine ⟨(Real.sqrt p)⁻¹ * ∑ i, A i, mul_nonneg hc (Finset.sum_nonneg fun i _ => hA i),
    b i0 / p, div_pos (hb i0) hp, p * ∑ i, |Y i|, fun z hz => ?_⟩
  have hz0 := z.im_pos
  have hterm : ∀ i, ‖F (PrimeHeckeAction.real p i • σ • z)‖ ≤ A i * Real.exp (-(b i0 / p) * z.im) := by
    intro i
    rw [HeckePointwise.point_factorization' p σ i z]
    have hw := HeckePointwise.im_real_ge p (PrimeHeckeRepresentatives.reindex p σ i) z
    set w := PrimeHeckeAction.real p (PrimeHeckeRepresentatives.reindex p σ i) • z
    have hS : ∑ j, |Y j| ≤ z.im / p := by
      rw [le_div_iff₀ hp]; linarith
    have hYi : Y i ≤ w.im :=
      (le_abs_self _).trans ((Finset.single_le_sum (fun j _ => abs_nonneg (Y j))
        (Finset.mem_univ i)).trans (hS.trans hw))
    calc ‖F (PrimeHeckeReduction.gamma p σ i • w)‖ ≤ A i * Real.exp (-b i * w.im) := hY i w hYi
      _ ≤ A i * Real.exp (-(b i0 / p) * z.im) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hA i)
        have h1 : b i0 / p * z.im ≤ b i * w.im := by
          calc b i0 / p * z.im = b i0 * (z.im / p) := by ring
            _ ≤ b i * (z.im / p) := mul_le_mul_of_nonneg_right (hi0 i) (by positivity)
            _ ≤ b i * w.im := mul_le_mul_of_nonneg_left hw (hb i).le
        linarith
  rw [HeckePointwise.apply_eq p hpN, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc (Real.sqrt p)⁻¹ * ‖∑ i, F (PrimeHeckeAction.real p i • σ • z)‖
      ≤ (Real.sqrt p)⁻¹ * ∑ i, A i * Real.exp (-(b i0 / p) * z.im) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hterm i)) hc
    _ = _ := by rw [← Finset.sum_mul]; ring

lemma continuous_hecke (p N : ℕ) [Fact p.Prime] (hpN : p.Coprime N) {F : ℍ → ℂ} (hFc : Continuous F) :
    Continuous (PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ N) F) := by
  have : PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ N) F = fun z =>
      (Real.sqrt p : ℂ)⁻¹ * ∑ i, F (PrimeHeckeAction.real p i • z) :=
    funext (HeckePointwise.apply_eq p hpN F)
  rw [this]
  exact continuous_const.mul (continuous_finset_sum _ fun i _ => hFc.comp (continuous_const_smul _))

lemma invariant_hecke (p N : ℕ) [Fact p.Prime] (hpN : p.Coprime N) {F : ℍ → ℂ}
    (hFi : ∀ g ∈ Gamma0 N, ∀ z, F (g • z) = F z) :
    ∀ g ∈ Gamma0 N, ∀ z, PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ N) F (g • z) =
      PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ N) F z := by
  intro g hg z
  have h := PrimeHeckeAction.apply_automorphic p hpN (1 : DirichletCharacter ℂ N) (F := F)
    (fun g z => by rw [nebentypus_one, one_mul]; exact hFi g.val g.property z) ⟨g, hg⟩ z
  rwa [nebentypus_one, one_mul] at h

lemma bounded_hecke (p N : ℕ) [Fact p.Prime] (hpN : p.Coprime N) {F : ℍ → ℂ} (C : ℝ)
    (hb : ∀ z, ‖F z‖ ≤ C) (z : ℍ) :
    ‖PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ N) F z‖ ≤
      (Real.sqrt p)⁻¹ * ((Fintype.card (PrimeHeckeRepresentatives.Index p) : ℝ) * C) := by
  rw [HeckePointwise.apply_eq p hpN, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc _ ≤ ∑ i : PrimeHeckeRepresentatives.Index p, ‖F (PrimeHeckeAction.real p i • z)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : PrimeHeckeRepresentatives.Index p, C := Finset.sum_le_sum fun i _ => hb _
    _ = _ := by simp

/-- **Core of EQ-T1.**  For `F` continuous, `Γ₀(N)`-invariant with cusp decay, `G` continuous `Γ₀(N)`-invariant, and
all branch terms `z ↦ F(α_i z)·conj G(z)` integrable over `gamma0Domain N`:
`∫_{domain N} conj(T_p F)·G = ∫_{domain N} conj F·T_p G`. -/
theorem switch_aux (p N : ℕ) [Fact p.Prime] [NeZero N] (hpN : p.Coprime N) {F G : ℍ → ℂ}
    (hFc : Continuous F) (hFi : ∀ g ∈ Gamma0 N, ∀ z, F (g • z) = F z)
    (hGc : Continuous G) (hGi : ∀ g ∈ Gamma0 N, ∀ z, G (g • z) = G z)
    (hbr : ∀ i, IntegrableOn (fun z => F (PrimeHeckeAction.real p i • z) * star (G z))
      (HyperbolicQuotient.gamma0Domain N)) :
    ∫ z in domain N, star (PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ N) F z) * G z =
      ∫ z in domain N, star (F z) * PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ N) G z := by
  have hGi' : ∀ (g : Gamma0 N) z, G (g.val • z) = G z := fun g z => hGi g.val g.property z
  have hFi' : ∀ (g : Gamma0 N) z, F (g.val • z) = F z := fun g z => hFi g.val g.property z
  have hTi := invariant_hecke p N hpN hFi
  have hTGi := invariant_hecke p N hpN hGi
  obtain ⟨hI1, hI2⟩ := HeckePointwise.integrable_pairings p hpN hFi' hGi' hbr
  have e1 := HeckePointwise.integral_domain N
    (fun z => star (PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ N) F z) * G z)
    (fun g hg z => by simp only [hTi g hg, hGi g hg]) hI1
  have e2 := HeckePointwise.integral_domain N
    (fun z => star (F z) * PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ N) G z)
    (fun g hg z => by simp only [hFi g hg, hTGi g hg]) hI2
  rw [e1, e2]
  congr 1
  exact HeckePointwise.switch_gamma0Domain p hpN hFc hGc hFi' hGi' hbr

/-- The (trivial character) prime Hecke action preserves the test class. -/
theorem isHeckeTest_hecke (p N : ℕ) [Fact p.Prime] [NeZero N] (hpN : p.Coprime N) {F : ℍ → ℂ}
    (hF : IsHeckeTest N F) :
    IsHeckeTest N (PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ N) F) := by
  obtain ⟨hFc, hFi, hFd, -, hFmean⟩ := hF
  obtain ⟨CF, -, hFb⟩ := HeckePointwise.bounded_of_decay N hFc hFi hFd
  have hTc := continuous_hecke p N hpN hFc
  refine ⟨hTc, invariant_hecke p N hpN hFi, allCuspDecay_hecke p N hpN hFd, ?_, ?_⟩
  · refine (integrableOn_const (TernaryThetaPrincipalDomain.volume_lt_top N).ne
      (C := (Real.sqrt p)⁻¹ * ((Fintype.card (PrimeHeckeRepresentatives.Index p) : ℝ) * CF))).mono'
      hTc.star.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_star]
    exact bounded_hecke p N hpN CF hFb z
  · have hbr : ∀ i, IntegrableOn (fun z => F (PrimeHeckeAction.real p i • z) * star ((fun _ : ℍ => (1:ℂ)) z))
        (HyperbolicQuotient.gamma0Domain N) := fun i =>
      HeckePointwise.integrableOn_of_bounded (f := fun z => F (PrimeHeckeAction.real p i • z) * star ((fun _ : ℍ => (1:ℂ)) z))
        ((hFc.comp (continuous_const_smul _)).mul continuous_const) CF (fun z => by
          simp only [star_one, mul_one]; exact hFb _)
    have h := switch_aux p N hpN hFc hFi (G := fun _ => (1:ℂ)) continuous_const (fun _ _ _ => rfl) hbr
    simp only [mul_one] at h
    rw [h]
    have h1 : ∀ z, PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ N) (fun _ : ℍ => (1:ℂ)) z =
        (Real.sqrt p : ℂ)⁻¹ * (Fintype.card (PrimeHeckeRepresentatives.Index p) : ℂ) := by
      intro z; rw [HeckePointwise.apply_eq p hpN]; simp
    simp_rw [h1]
    rw [integral_mul_const, hFmean, zero_mul]

/-- **EQ-T1 (z-side switch, pointwise).**  For `F` in the test class and `G` continuous `Γ₀(N)`-invariant:
`∫_{domain N} conj(T_p F)·G = ∫_{domain N} conj F·T_p G`.  Pointwise version of `PrimeHeckeSymmetry.integral_switch`
(`T_p` has real coefficients `p^{-1/2}` for the trivial character, so `conj` commutes).

NOTE: the hypothesis `hbr` (each branch integral `∫_{γ₀(N)\ℍ} F(α_i z)·conj G(z)` converges *separately*) was added
to the drafted statement: the coset unfolding needs it, and it does not follow from integrability of the sum alone.
`_hint1`, `_hint2` are then implied but kept for signature stability. -/
theorem pairing_hecke_switch (p N : ℕ) [Fact p.Prime] [NeZero N] (hpN : p.Coprime N) {F G : ℍ → ℂ}
    (hF : IsHeckeTest N F) (hGc : Continuous G) (hGi : ∀ g ∈ Gamma0 N, ∀ z, G (g • z) = G z)
    (_hint1 : IntegrableOn (fun z => star (PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ N) F z) * G z)
      (domain N))
    (_hint2 : IntegrableOn (fun z => star (F z) * PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ N) G z)
      (domain N))
    (hbr : ∀ i, IntegrableOn (fun z => F (PrimeHeckeAction.real p i • z) * star (G z))
      (HyperbolicQuotient.gamma0Domain N)) :
    ∫ z in domain N, star (PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ N) F z) * G z =
      ∫ z in domain N, star (F z) * PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ N) G z :=
  switch_aux p N hpN hF.1 hF.2.1 hGc hGi hbr

/-- Cusp decay is preserved by precomposition with a single Hecke branch `α_i`. -/
lemma allCuspDecay_comp_real (p : ℕ) [Fact p.Prime] (i : PrimeHeckeRepresentatives.Index p) {F : ℍ → ℂ}
    (hd : TernaryThetaDomainPairing.AllCuspDecay F) :
    TernaryThetaDomainPairing.AllCuspDecay (fun z => F (PrimeHeckeAction.real p i • z)) := by
  intro σ
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨A, hA, b, hb, Y, hY⟩ := hd (PrimeHeckeReduction.gamma p σ i)
  refine ⟨A, hA, b / p, div_pos hb hp, p * |Y|, fun z hz => ?_⟩
  have hz0 := z.im_pos
  show ‖F (PrimeHeckeAction.real p i • σ • z)‖ ≤ _
  rw [HeckePointwise.point_factorization' p σ i z]
  have hw := HeckePointwise.im_real_ge p (PrimeHeckeRepresentatives.reindex p σ i) z
  set w := PrimeHeckeAction.real p (PrimeHeckeRepresentatives.reindex p σ i) • z
  have hYw : Y ≤ w.im := by
    refine (le_abs_self Y).trans (le_trans ?_ hw)
    rw [le_div_iff₀ hp]; linarith
  refine (hY w hYw).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA)
  have : b / p * z.im ≤ b * w.im := by
    calc b / p * z.im = b * (z.im / p) := by ring
      _ ≤ b * w.im := mul_le_mul_of_nonneg_left hw hb.le
  linarith

/-- Generic integrability of a pairing `conj F · Θ` over `gamma0Domain N`, for `Θ` of polynomial growth at
every cusp and `F` continuous with cusp decay (no invariance needed). -/
lemma integrable_gamma0Domain_pairing (N : ℕ) [NeZero N] (F : ℍ → ℂ) (Θ : ℍ → ℍ → ℂ) (hF : Continuous F)
    (hΘ : Continuous (fun p : ℍ × ℍ => Θ p.1 p.2)) {k : ℕ} (hg : ThetaPolynomialDomainPairing.Growth k Θ)
    (hd : TernaryThetaDomainPairing.AllCuspDecay F) (τ : ℍ) :
    Integrable (fun z => ThetaPolynomialDomainPairing.pairing F Θ z τ)
      (volume.restrict (HyperbolicQuotient.gamma0Domain N)) := by
  let _ := Fintype.ofFinite (HyperbolicQuotient.EffectiveModular ⧸ HyperbolicQuotient.effectiveGamma0 N)
  have hi (i : HyperbolicQuotient.EffectiveModular ⧸ HyperbolicQuotient.effectiveGamma0 N) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ z ∈ ModularGroup.fd, ‖ThetaPolynomialDomainPairing.pairing F Θ
        ((HyperbolicQuotient.effectiveProjection_surjective (Quotient.out i)⁻¹).choose • z) τ‖ ≤ B := by
    obtain ⟨A, hA, b, hb, Y, h⟩ := hd (HyperbolicQuotient.effectiveProjection_surjective (Quotient.out i)⁻¹).choose
    obtain ⟨B, hB, hB'⟩ := ThetaPolynomialDomainPairing.tile_bound F Θ hF hΘ hg _ hA hb h
      (isCompact_singleton (x := τ))
    exact ⟨B, hB, fun z hz => hB' z hz τ rfl⟩
  choose B hB hbound using hi
  have hc : Continuous (fun z => ThetaPolynomialDomainPairing.pairing F Θ z τ) :=
    (ThetaPolynomialDomainPairing.continuous_pairing F Θ hF hΘ).comp
      (continuous_id.prodMk continuous_const)
  refine (integrableOn_const (HyperbolicQuotient.gamma0Domain_finite_positive_volume N).2.ne
    (C := ∑ i, B i)).mono' hc.aestronglyMeasurable ?_
  refine (ae_restrict_mem (HyperbolicQuotient.measurableSet_gamma0Domain N)).mono (fun z hz => ?_)
  obtain ⟨i, w, hw, rfl⟩ := Set.mem_iUnion.mp hz
  have hs : (HyperbolicQuotient.effectiveProjection_surjective (Quotient.out i)⁻¹).choose • w = (Quotient.out i)⁻¹ • w := by
    change HyperbolicQuotient.effectiveProjection _ • w = _
    rw [(HyperbolicQuotient.effectiveProjection_surjective (Quotient.out i)⁻¹).choose_spec]
  have hsz : (fun x => (Quotient.out i)⁻¹ • x) w = (Quotient.out i)⁻¹ • w := rfl
  rw [hsz, ← hs]
  exact (hbound i w (ModularGroup.fdo_subset_fd hw)).trans
    (Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ i))

variable (p q : ℕ) [Fact p.Prime] [NeZero q]

/-- **Branch integrability of the theta kernel** (input of `pairing_hecke_switch` for `G = Θ_r(·,τ)`):
for `F` in the test class, each branch pairing `z ↦ F(α_i z)·conj Θ_r(z,τ)` is integrable over
`gamma0Domain (q*q)`.  Proof idea: `gamma0Domain` is a finite union of tiles `σ·fdo`, `σ ∈ SL₂(ℤ)`; on the tile `σ`,
`F(α_i σ z) = F(γ_i α_j z)` (`HeckePointwise.point_factorization'`) decays like `exp(-c Im z)` (`allCuspDecay_hecke`-style
estimate) while the kernel has polynomial growth in `Im z` (`TernaryThetaCuspBound.normalized_bound`); compact parts by
continuity.  Alternatively, apply `TernaryThetaAffineProjectedLifts.{even,odd}_integrable` to `F ∘ h` for `h ∈ Γ(N)`-
translates. -/
theorem kernel_branch_integrable (hpN : p.Coprime (q * q)) (b : Bool) {F : ℍ → ℂ}
    (hF : IsHeckeTest (q * q) F) (r : Residues (width (q * q)) (period (q * q))) (τ : ℍ)
    (i : PrimeHeckeRepresentatives.Index p) :
    IntegrableOn (fun z => F (PrimeHeckeAction.real p i • z) * star
      (if b then TernaryThetaAffineProjectedKernels.odd (q * q) r z τ
        else TernaryThetaAffineProjectedKernels.even (q * q) r z τ))
      (HyperbolicQuotient.gamma0Domain (q * q)) := by
  have hFc : Continuous (fun z => F (PrimeHeckeAction.real p i • z)) :=
    hF.1.comp (continuous_const_smul _)
  have hd := allCuspDecay_comp_real p i hF.2.2.1
  have hmain : IntegrableOn (fun z => star (F (PrimeHeckeAction.real p i • z)) *
      (if b then TernaryThetaAffineProjectedKernels.odd (q * q) r z τ
        else TernaryThetaAffineProjectedKernels.even (q * q) r z τ))
      (HyperbolicQuotient.gamma0Domain (q * q)) := by
    cases b
    · show IntegrableOn (fun z => star (F (PrimeHeckeAction.real p i • z)) *
        TernaryThetaAffineProjectedKernels.even (q * q) r z τ) _
      refine IntegrableOn.congr_fun (TernaryThetaAffineProjectedLifts.integrable_project (q * q)
        (fun z s => star (F (PrimeHeckeAction.real p i • z)) * TernaryThetaHalfComponentIntegrability.evenKernel (width (q * q)) (period (q * q)) s z τ) _
        (fun s => integrable_gamma0Domain_pairing (q * q) _ _ hFc
          (TernaryThetaHalfComponentIntegrability.continuous_evenKernel _ _ s)
          (TernaryThetaHalfComponentIntegrability.even_growth _ _ s) hd τ) r)
        (fun z _ => (TernaryThetaAffineProjectedLifts.even_pairing_project (q * q) (fun z => F (PrimeHeckeAction.real p i • z)) r z τ).symm)
        (HyperbolicQuotient.measurableSet_gamma0Domain _)
    · show IntegrableOn (fun z => star (F (PrimeHeckeAction.real p i • z)) *
        TernaryThetaAffineProjectedKernels.odd (q * q) r z τ) _
      refine IntegrableOn.congr_fun (TernaryThetaAffineProjectedLifts.integrable_project (q * q)
        (fun z s => star (F (PrimeHeckeAction.real p i • z)) * TernaryThetaHalfComponentIntegrability.oddKernel (width (q * q)) (period (q * q)) s z τ) _
        (fun s => integrable_gamma0Domain_pairing (q * q) _ _ hFc
          (TernaryThetaHalfComponentIntegrability.continuous_oddKernel _ _ s)
          (TernaryThetaHalfComponentIntegrability.odd_growth _ _ s) hd τ) r)
        (fun z _ => (TernaryThetaAffineProjectedLifts.odd_pairing_project (q * q) (fun z => F (PrimeHeckeAction.real p i • z)) r z τ).symm)
        (HyperbolicQuotient.measurableSet_gamma0Domain _)
  refine (HeckePointwise.integrableOn_star hmain).congr_fun (fun z _ => ?_)
    (HyperbolicQuotient.measurableSet_gamma0Domain _)
  simp only [star_mul', star_star]

/-- **EQ-T2 (`θ*` intertwines `T_p` and `𝒯_p`).**  For `F` in the test class (level `q²`), `p ∤ 2q`:
`θ*(T_p F) = 𝒯_p (θ* F)`.  Proof: `EQ-T1` with `G = Θ_r(·,τ)` (integrability: `TernaryThetaDomainPairing.domain_bound`,
uniform for `τ` in compact sets), then `tauHecke_kernel` (Niwa–Shintani: `T_p^z Θ = 𝒯_p Θ`) and exchange of the
finite sum `𝒯_p` (shifts/dilations in `τ` and permutations of `r`) with the `z`-integral (linearity of `∫`). -/
theorem shintaniVec_hecke (hgood : ¬ p ∣ 2 * q) (b : Bool) {F : ℍ → ℂ} (hF : IsHeckeTest (q * q) F)
    (r : Residues (width (q * q)) (period (q * q))) (τ : ℍ) :
    shintaniVec (q := q) b (PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ (q * q)) F) r τ =
      tauHecke p (q * q) (OriginalAffineThetaPrimeHecke.coprime p q hgood) b
        (fun s τ => shintaniVec (q := q) b F s τ) r τ := by
  have hp2 : p ≠ 2 := by rintro rfl; exact hgood (dvd_mul_right _ _)
  have hpN : p.Coprime (q * q) :=
    (OriginalAffineThetaPrimeHecke.coprime p q hgood).coprime_mul_left_right
  obtain ⟨hFc, hFi, hFd, hFint, hFmean⟩ := hF
  have hTF := isHeckeTest_hecke p (q * q) hpN ⟨hFc, hFi, hFd, hFint, hFmean⟩
  -- the kernel, as a function of `(s, z, τ)`
  let K : Residues (width (q * q)) (period (q * q)) → ℍ → ℍ → ℂ := fun s z τ =>
    if b then TernaryThetaAffineProjectedKernels.odd (q * q) s z τ
      else TernaryThetaAffineProjectedKernels.even (q * q) s z τ
  have hLift : ∀ (G : ℍ → ℂ) s τ, shintaniVec (q := q) b G s τ =
      (coveringDegree (q * q) : ℂ)⁻¹ * ∫ z in domain (q * q), star (G z) * K s z τ := by
    intro G s τ; cases b <;> rfl
  have hint : ∀ (G : ℍ → ℂ), Continuous G → TernaryThetaDomainPairing.AllCuspDecay G → ∀ s τ,
      IntegrableOn (fun z => star (G z) * K s z τ) (domain (q * q)) := by
    intro G hG hd s τ
    cases b
    · exact TernaryThetaAffineProjectedLifts.even_integrable (q * q) G hG hd s τ
    · exact TernaryThetaAffineProjectedLifts.odd_integrable (q * q) G hG hd s τ
  have hKc : ∀ s τ, Continuous fun z => K s z τ := by
    intro s τ
    have := TernaryThetaAffineProjectedDoubleIntegral.continuous_kernel b (q * q) s
    exact (this.comp (continuous_id.prodMk continuous_const) : _)
  have hKi : ∀ s τ, ∀ g ∈ Gamma0 (q * q), ∀ z, K s (g • z) τ = K s z τ := by
    intro s τ g hg z
    cases b
    · exact TernaryThetaAffineProjectedKernels.even_invariant ⟨g, hg⟩ s z τ
    · exact TernaryThetaAffineProjectedKernels.odd_invariant ⟨g, hg⟩ s z τ
  have hker : ∀ z, PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ (q * q)) (fun z => K r z τ) z =
      ∑ c : Coset p, Coset.coeff p b c * K (Coset.perm p (q * q) (OriginalAffineThetaPrimeHecke.coprime p q hgood) c r) z (Coset.point p (q * q) c τ) := by
    intro z
    have := tauHecke_kernel p (q * q) (OriginalAffineThetaPrimeHecke.coprime p q hgood) hp2 b r z τ
    simpa only [K, tauHecke] using this
  have hterm : ∀ c : Coset p, IntegrableOn (fun z => star (F z) * (Coset.coeff p b c *
      K (Coset.perm p (q * q) (OriginalAffineThetaPrimeHecke.coprime p q hgood) c r) z (Coset.point p (q * q) c τ))) (domain (q * q)) := by
    intro c
    have := (hint F hFc hFd (Coset.perm p (q * q) (OriginalAffineThetaPrimeHecke.coprime p q hgood) c r)
      (Coset.point p (q * q) c τ)).const_mul (Coset.coeff p b c)
    exact IntegrableOn.congr_fun this (fun z _ => by ring) (measurableSet_domain _)
  have h2 : IntegrableOn (fun z => star (F z) *
      PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ (q * q)) (fun z => K r z τ) z) (domain (q * q)) := by
    simp_rw [hker, Finset.mul_sum]
    exact integrable_finset_sum _ (fun c _ => hterm c)
  rw [hLift _ r τ]
  unfold tauHecke
  simp_rw [hLift F]
  rw [pairing_hecke_switch p (q * q) hpN ⟨hFc, hFi, hFd, hFint, hFmean⟩ (hKc r τ) (hKi r τ)
    (hint _ hTF.1 hTF.2.2.1 r τ) h2 (fun i => kernel_branch_integrable p q hpN b
      ⟨hFc, hFi, hFd, hFint, hFmean⟩ r τ i)]
  simp_rw [hker, Finset.mul_sum]
  rw [integral_finset_sum _ (fun c _ => hterm c), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  have : ∀ z, star (F z) * (Coset.coeff p b c *
      K (Coset.perm p (q * q) (OriginalAffineThetaPrimeHecke.coprime p q hgood) c r) z (Coset.point p (q * q) c τ)) = Coset.coeff p b c * (star (F z) *
      K (Coset.perm p (q * q) (OriginalAffineThetaPrimeHecke.coprime p q hgood) c r) z (Coset.point p (q * q) c τ)) := fun z => by ring
  simp_rw [this]
  rw [integral_const_mul, mul_left_comm]

/-- Polynomial bound of the rectangular even component for `Im τ ≥ 1/2`. -/
private lemma even_comp_bound (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (z : ℍ) :
    ∃ B : ℝ, ∀ τ : ℍ, 1 / 2 ≤ τ.im →
      ‖TernaryThetaRectangularEvenKernel.normalized (width N) (period N) s (halfSource z) τ‖ ≤ B * τ.im ^ 2 := by
  obtain ⟨b, hb, h⟩ := TernaryThetaRectangularEvenRegularity.uniform_bound (width N) (period N) s
    (isCompact_singleton (x := halfSource z)) (δ := 1 / 2) (by norm_num)
  refine ⟨4 * ∑' w, b w, fun τ hτ => ?_⟩
  have hraw : ‖TernaryThetaRectangularEvenKernel.raw (width N) (period N) s (halfSource z) τ‖ ≤ ∑' w, b w := by
    refine (norm_tsum_le_tsum_norm ?_).trans ?_
    · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun w => h _ rfl τ hτ w) hb
    · exact Summable.tsum_le_tsum (fun w => h _ rfl τ hτ w)
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => h _ rfl τ hτ w) hb) hb
  have hB : 0 ≤ ∑' w, b w := (norm_nonneg _).trans hraw
  have hs : Real.sqrt τ.im ≤ 4 * τ.im ^ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.sqrt τ.im := by
      exact (Real.le_sqrt' (by norm_num)).mpr (by nlinarith)
    have h2 := Real.sq_sqrt τ.im_pos.le
    have h3 : 1 ≤ 4 * Real.sqrt τ.im ^ 3 := by nlinarith [Real.sqrt_nonneg τ.im]
    have h4 : τ.im ^ 2 = Real.sqrt τ.im ^ 4 := by
      calc τ.im ^ 2 = (Real.sqrt τ.im ^ 2) ^ 2 := by rw [h2]
        _ = _ := by ring
    rw [h4]
    nlinarith [Real.sqrt_nonneg τ.im, mul_nonneg (Real.sqrt_nonneg τ.im) (sub_nonneg.mpr h3)]
  rw [TernaryThetaRectangularEvenKernel.normalized, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  calc _ ≤ (4 * τ.im ^ 2) * (∑' w, b w) := mul_le_mul hs hraw (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Polynomial bound of the rectangular odd component for `Im τ ≥ 1/2`. -/
private lemma odd_comp_bound (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (z : ℍ) :
    ∃ B : ℝ, ∀ τ : ℍ, 1 / 2 ≤ τ.im →
      ‖TernaryThetaRectangularVectorKernel.normalized (width N) (period N) s (halfSource z) τ‖ ≤ B * τ.im ^ 2 := by
  obtain ⟨b, hb, h⟩ := TernaryThetaRectangularVectorBounds.uniform_bound (width N) (period N) s
    (isCompact_singleton (x := halfSource z)) (δ := 1 / 2) (by norm_num)
  refine ⟨4 * ∑' w, b w, fun τ hτ => ?_⟩
  have hsum : Summable (fun w => ‖TernaryThetaRectangularVectorKernel.term (width N) (period N) s
      (halfSource z) τ w‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => h _ rfl τ hτ w) hb
  have hraw : ‖TernaryThetaRectangularVectorKernel.raw (width N) (period N) s (halfSource z) τ‖ ≤ ∑' w, b w :=
    (norm_tsum_le_tsum_norm hsum).trans (Summable.tsum_le_tsum (fun w => h _ rfl τ hτ w) hsum hb)
  have hB : 0 ≤ ∑' w, b w := (norm_nonneg _).trans hraw
  have hs : τ.im ^ (3 / 2 : ℝ) ≤ 4 * τ.im ^ 2 := by
    have hy := τ.im_pos
    have h1 : (1 / 2 : ℝ) ≤ Real.sqrt τ.im := by
      exact (Real.le_sqrt' (by norm_num)).mpr (by nlinarith)
    have h2 := Real.sq_sqrt hy.le
    have h3 : τ.im ^ (3 / 2 : ℝ) = τ.im * Real.sqrt τ.im := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hy.le (by norm_num)]; norm_num
    rw [h3]
    have h4 : τ.im ^ 2 = τ.im * (Real.sqrt τ.im ^ 2) := by rw [h2]; ring
    rw [h4]
    nlinarith [Real.sqrt_nonneg τ.im, mul_nonneg hy.le (Real.sqrt_nonneg τ.im)]
  rw [TernaryThetaRectangularVectorKernel.normalized, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg τ.im_pos.le _)]
  calc _ ≤ (4 * τ.im ^ 2) * (∑' w, b w) := mul_le_mul hs hraw (norm_nonneg _) (by positivity)
    _ = _ := by ring

private lemma project_polyGrowth (N : ℕ) [NeZero N]
    (c : Residues (width N) (period N) → ℍ → ℂ)
    (hc : ∀ s, ∃ B : ℝ, ∀ τ : ℍ, 1 / 2 ≤ τ.im → ‖c s τ‖ ≤ B * τ.im ^ 2)
    (r : Residues (width N) (period N)) :
    PolyGrowth fun τ => project N (fun s => c s τ) r := by
  choose B hB using hc
  refine ⟨(Fintype.card (image N) : ℝ)⁻¹ * ∑ h : image N, B (h.val r), 2, fun τ hτ => ?_⟩
  change ‖(Fintype.card (image N) : ℂ)⁻¹ * ∑ h : image N, c (h.val r) τ‖ ≤ _
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc _ ≤ (Fintype.card (image N) : ℝ)⁻¹ * ∑ h : image N, B (h.val r) * τ.im ^ 2 := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => hB _ τ hτ)
    _ = _ := by rw [← Finset.sum_mul]; ring

private lemma project_continuous (N : ℕ) [NeZero N]
    (c : Residues (width N) (period N) → ℍ → ℂ) (hc : ∀ s, Continuous (c s))
    (r : Residues (width N) (period N)) : Continuous fun τ => project N (fun s => c s τ) r := by
  change Continuous fun τ => (Fintype.card (image N) : ℂ)⁻¹ * ∑ h : image N, c (h.val r) τ
  exact continuous_const.mul (continuous_finset_sum _ fun h _ => hc _)

/-- **EQ-W′ (kernel).**  For fixed `z`, `Θ(z,·) = (TernaryThetaAffineProjectedKernels.{even,odd} N r z ·)_r` satisfies the
Weil law of parity `b` (`TernaryThetaAffineProjectedKernels.{even,odd}_{S,T}`, `fixed N`-membership: `…ProjectedKernels`),
is continuous in `τ` and has polynomial growth (`TernaryThetaCuspBound.normalized_bound`,
`TernaryThetaAffineProjectedBoundaryJets`). -/
theorem isWeil_kernel (N : ℕ) [NeZero N] (b : Bool) (z : ℍ) :
    IsWeil N b (fun s τ => if b then TernaryThetaAffineProjectedKernels.odd N s z τ
      else TernaryThetaAffineProjectedKernels.even N s z τ) ∧
    (∀ s, Continuous fun τ => if b then TernaryThetaAffineProjectedKernels.odd N s z τ
      else TernaryThetaAffineProjectedKernels.even N s z τ) ∧
    (∀ s, PolyGrowth fun τ => if b then TernaryThetaAffineProjectedKernels.odd N s z τ
      else TernaryThetaAffineProjectedKernels.even N s z τ) := by
  cases b
  · refine ⟨⟨fun τ r => ?_, fun τ r => ?_, fun τ => ?_⟩, fun s => ?_, fun s => ?_⟩
    · exact TernaryThetaAffineProjectedKernels.even_T N r z τ
    · exact TernaryThetaAffineProjectedKernels.even_S N r z τ
    · exact TernaryThetaAffineProjectedKernels.even_mem_fixed N z τ
    · exact project_continuous N (fun s τ => TernaryThetaRectangularEvenKernel.normalized (width N)
        (period N) s (halfSource z) τ) (fun s => (TernaryThetaRectangularEvenRegularity.continuous_normalized
          (width N) (period N) s).comp (continuous_const.prodMk continuous_id)) s
    · exact project_polyGrowth N (fun s τ => TernaryThetaRectangularEvenKernel.normalized (width N)
        (period N) s (halfSource z) τ) (fun s => even_comp_bound N s z) s
  · refine ⟨⟨fun τ r => ?_, fun τ r => ?_, fun τ => ?_⟩, fun s => ?_, fun s => ?_⟩
    · exact TernaryThetaAffineProjectedKernels.odd_T N r z τ
    · exact TernaryThetaAffineProjectedKernels.odd_S N r z τ
    · exact TernaryThetaAffineProjectedKernels.odd_mem_fixed N z τ
    · exact project_continuous N (fun s τ => TernaryThetaRectangularVectorKernel.normalized (width N)
        (period N) s (halfSource z) τ) (fun s => (TernaryThetaRectangularVectorRegularity.continuous_normalized
          (width N) (period N) s).comp (continuous_const.prodMk continuous_id)) s
    · exact project_polyGrowth N (fun s τ => TernaryThetaRectangularVectorKernel.normalized (width N)
        (period N) s (halfSource z) τ) (fun s => odd_comp_bound N s z) s

/-- **EQ-W′ (lift).**  For `F` in the test class, `θ*F = shintaniVec b F` satisfies the Weil law of parity `b`
(`TernaryThetaAffineProjectedLifts.{even,odd}_{S,T}`), is continuous and rapidly decaying
(`TernaryThetaAffineProjectedDecay`, `TernaryThetaTargetDecay.lift_bound` with cuspidality `hzero` — **cuspidality of `F`
must be added to `IsHeckeTest`** (vanishing of the constant terms at all cusps) when this is proved). -/
theorem isWeil_shintaniVec (b : Bool) {F : ℍ → ℂ} (hF : IsHeckeTest (q * q) F) :
    IsWeil (q * q) b (fun s τ => shintaniVec (q := q) b F s τ) ∧
    (∀ s, Continuous fun τ => shintaniVec (q := q) b F s τ) ∧
    (∀ s, HalfPlaneRapidDecay.Rapid fun τ => shintaniVec (q := q) b F s τ) := by
  obtain ⟨hc, -, hd, hi, hm⟩ := hF
  cases b
  · refine ⟨⟨fun τ r => ?_, fun τ r => ?_, fun τ => ?_⟩, fun s => ?_, fun s => ?_⟩
    · exact TernaryThetaAffineProjectedLifts.even_T _ F r τ
    · exact TernaryThetaAffineProjectedLifts.even_S _ F hc hd r τ
    · have : (fun s => TernaryThetaAffineProjectedLifts.even (q * q) F s τ) =
          project (q * q) (fun s => TernaryThetaHalfComponentLift.even (q * q) (width (q * q))
            (period (q * q)) F s τ) :=
        funext fun r => TernaryThetaAffineProjectedLifts.even_components _ F hc hd r τ
      exact this ▸ project_mem _ _
    · exact DirichletWeylBound.TernaryThetaAffineProjectedContinuity.even _ F hc hd s
    · exact DirichletWeylBound.TernaryThetaAffineProjectedDecay.even_rapid _ F hc hd hi hm s
  · refine ⟨⟨fun τ r => ?_, fun τ r => ?_, fun τ => ?_⟩, fun s => ?_, fun s => ?_⟩
    · exact TernaryThetaAffineProjectedLifts.odd_T _ F r τ
    · exact TernaryThetaAffineProjectedLifts.odd_S _ F hc hd r τ
    · have : (fun s => TernaryThetaAffineProjectedLifts.odd (q * q) F s τ) =
          project (q * q) (fun s => TernaryThetaHalfComponentLift.odd (q * q) (width (q * q))
            (period (q * q)) F s τ) :=
        funext fun r => TernaryThetaAffineProjectedLifts.odd_components _ F hc hd r τ
      exact this ▸ project_mem _ _
    · exact DirichletWeylBound.TernaryThetaAffineProjectedContinuity.odd _ F hc hd s
    · exact DirichletWeylBound.TernaryThetaAffineProjectedDecay.odd_rapid _ F hc hd hi hm s

open RapidPeterssonPairing HalfPlaneRapidDecay in
/-- Integrability on `fdo` of `w_b · A · conj B` for `A` continuous of polynomial growth and `B` continuous, rapid. -/
theorem integrableOn_pairTerm (b : Bool) {A B : ℍ → ℂ} (hA : Continuous A) (hB : Continuous B)
    (hAg : PolyGrowth A) (hBr : Rapid B) :
    IntegrableOn (fun τ => (weight b τ : ℂ) * (A τ * star (B τ))) ModularGroup.fdo := by
  obtain ⟨C, k, hC⟩ := hAg
  obtain ⟨C', -, hC'⟩ := hBr (k + 2)
  have hcont : Continuous fun τ => (weight b τ : ℂ) * (A τ * star (B τ)) :=
    (Complex.continuous_ofReal.comp (continuous_weight b)).mul (hA.mul hB.star)
  apply (integrableOn_const HyperbolicQuotient.volume_fdo_lt_top.ne
    (C := 8 * |C| * C')).mono' hcont.aestronglyMeasurable
  refine (ae_restrict_mem ModularGroup.isOpen_fdo.measurableSet).mono fun τ hτ => ?_
  have hy := fdo_height hτ
  have hw := weight_bound b τ hy
  have hw0 := (weight_pos b τ).le
  have hA1 : ‖A τ‖ ≤ |C| * τ.im ^ k := (hC τ hy).trans (by gcongr; exact le_abs_self _)
  have hB1 := hC' τ hy
  rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hw0]
  calc weight b τ * (‖A τ‖ * ‖B τ‖)
      ≤ (8 * τ.im ^ 2) * ((|C| * τ.im ^ k) * ‖B τ‖) := by gcongr
    _ = 8 * |C| * (τ.im ^ (k + 2) * ‖B τ‖) := by ring
    _ ≤ 8 * |C| * C' := by gcongr

/-- The kernel vector `Θ(z,·)` of parity `b`. -/
def kernelVec (b : Bool) (z : ℍ) : VecFun (q * q) := fun s τ =>
  if b then TernaryThetaAffineProjectedKernels.odd (q * q) s z τ
  else TernaryThetaAffineProjectedKernels.even (q * q) s z τ

/-- `Mvec b G z` is the finite Petersson pairing of `Θ(z,·)` with `θ*G`. -/
theorem Mvec_eq_pair (b : Bool) (G : ℍ → ℂ) (z : ℍ) :
    Mvec (q := q) b G z = FiniteVectorPetersson.pair b (kernelVec (q := q) b z) (shintaniVec (q := q) b G) := by
  cases b <;>
  · simp only [Mvec, kernelVec, AffineVectorInverse.even, AffineVectorInverse.odd, FiniteVectorPetersson.pair,
      AffineCompactAdjoint.evenWeight, AffineCompactAdjoint.oddWeight, RapidPeterssonPairing.weight,
      Bool.false_eq_true, if_false, if_true]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    simp only [mul_comm]

/-- **EQ-T4 (kernel form of the Hecke commutation).**  For `F` in the test class and `p ∤ 2q`:
`Mvec b (T_p F) = T_p (Mvec b F)` pointwise on `ℍ`.
Proof: `Mvec b G z = pair b Θ(z) θ*G` (`Mvec_eq_pair`), then `shintaniVec_hecke` (EQ-T2), `tauHecke_selfAdjoint`
(EQ-T3, using `isWeil_kernel`/`isWeil_shintaniVec`), `tauHecke_kernel`, and linearity of the `τ`-integral over the
finite sum `p^{-1/2} Σ_i Θ(α_i z,·)` (integrability by `integrableOn_pairTerm`). -/
theorem Mvec_hecke (hgood : ¬ p ∣ 2 * q) (b : Bool) {F : ℍ → ℂ} (hF : IsHeckeTest (q * q) F) (z : ℍ) :
    Mvec (q := q) b (PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ (q * q)) F) z =
      PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ (q * q)) (Mvec (q := q) b F) z := by
  have hp2 : p ≠ 2 := by
    rintro rfl; exact hgood (dvd_mul_right _ _)
  set h := OriginalAffineThetaPrimeHecke.coprime p q hgood
  obtain ⟨hWF, hFc, hFr⟩ := isWeil_shintaniVec (q := q) b hF
  have hK := fun w : ℍ => isWeil_kernel (q * q) b w
  have hKe : ∀ w, kernelVec (q := q) b w = fun s τ => if b then TernaryThetaAffineProjectedKernels.odd (q * q) s w τ
      else TernaryThetaAffineProjectedKernels.even (q * q) s w τ := fun w => rfl
  -- step 1: T2 and T3
  have e1 : Mvec (q := q) b (PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ (q * q)) F) z =
      FiniteVectorPetersson.pair b (tauHecke p (q * q) h b (kernelVec (q := q) b z))
        (shintaniVec (q := q) b F) := by
    rw [Mvec_eq_pair]
    have : shintaniVec (q := q) b (PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ (q * q)) F) =
        tauHecke p (q * q) h b (shintaniVec (q := q) b F) := by
      funext r τ; exact shintaniVec_hecke p q hgood b hF r τ
    have hsa := tauHecke_selfAdjoint (p := p) (N := q * q) (h := h) hp2 b (kernelVec (q := q) b z)
      (shintaniVec (q := q) b F) (hKe z ▸ (hK z).1) hWF (fun r => by simpa [hKe] using (hK z).2.1 r) hFc
      (fun r => by simpa [hKe] using (hK z).2.2 r) hFr
    rw [this]; exact hsa.symm
  rw [e1]
  have hMv : Mvec (q := q) b F = fun w => FiniteVectorPetersson.pair b (kernelVec (q := q) b w)
      (shintaniVec (q := q) b F) := funext fun w => Mvec_eq_pair q b F w
  rw [hMv]
  have htk : ∀ r τ, tauHecke p (q * q) h b (kernelVec (q := q) b z) r τ =
      PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ (q * q)) (fun w => kernelVec (q := q) b w r τ) z := by
    intro r τ
    exact (tauHecke_kernel p (q * q) h hp2 b r z τ).symm
  have hint : ∀ i, IntegrableOn (fun τ => (RapidPeterssonPairing.weight b τ : ℂ) *
      ∑ r, kernelVec (q := q) b (PrimeHeckeAction.real p i • z) r τ * star (shintaniVec (q := q) b F r τ))
      ModularGroup.fdo := by
    intro i
    simp_rw [Finset.mul_sum]
    refine integrable_finset_sum _ fun r _ => ?_
    exact integrableOn_pairTerm b (by simpa [hKe] using (hK _).2.1 r) (hFc r)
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

/-- `Mvec b F` is `Γ₀(q²)`-invariant for `F` in the test class (kernel invariance in `z`,
`TernaryThetaAffineProjectedKernels` + `fixed N`; needed to compare `Mvec` with the a.e.-defined representatives). -/
theorem Mvec_invariant (b : Bool) {F : ℍ → ℂ} (hF : IsHeckeTest (q * q) F) :
    ∀ g ∈ Gamma0 (q * q), ∀ z, Mvec (q := q) b F (g • z) = Mvec (q := q) b F z := by
  intro g hg z
  cases b
  · exact AffineVectorInverse.even_invariant _ ⟨g, hg⟩ z
  · exact AffineVectorInverse.odd_invariant _ ⟨g, hg⟩ z

end DirichletWeylBound.POS.Equiv
