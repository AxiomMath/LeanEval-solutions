module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalBesselFourierModes
public import LeanEval.DirichletWeyl.WeylBoundDraft.FundamentalPackingMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalCuspModeClassification
open Complex UpperHalfPlane MeasureTheory CompactQuotientL2 EffectiveNebentypus
open CuspFourierMode CuspFourierTail CuspScaling CuspEndDisjointness CuspChartDomain
open HyperbolicQuotient CuspidalZeroMode CuspNebentypus AutomorphicLaplacian
open scoped ENNReal Pointwise
variable {q : ℕ} [NeZero q]

/-- Every integral normalized cusp strip is a packing for the original effective group. -/
lemma strip_eq_one (σ : KloostermanCosets.SL2) {Y : ℝ} (hY : 1≤Y)
    (g : effectiveGamma0 q) {z : ℍ}
    (hz : z∈scaling q σ • strip Y) (hgz : g • z∈scaling q σ • strip Y) : g=1 := by
  obtain ⟨u,hu,rfl⟩ := hz
  obtain ⟨v,hv,hvEq⟩ := hgz
  obtain ⟨a,rfl⟩ := gamma0Projection_surjective q g
  have he : Matrix.SpecialLinearGroup.mapGL ℝ a.val • (scaling q σ • u)=scaling q σ • v := hvEq.symm
  have ha := high_ends_stabilizer σ a hY u v hu.2.2 hv.2.2 he
  obtain ⟨n,hn⟩ := stabilizer_coordinates σ a ha
  have huv := he
  rw [hn] at huv
  have huv' := strip_translation_unique n u v hu.1 hu.2.1 hv.1 hv.2.1
    (MulAction.injective (scaling q σ) huv)
  subst v
  exact high_effective_free σ a hY u hu.2.2 he

lemma strip_packing (σ : KloostermanCosets.SL2) {Y : ℝ} (hY : 1≤Y) :
    Pairwise (fun g h : effectiveGamma0 q =>
      Disjoint (g • (scaling q σ • strip Y)) (h • (scaling q σ • strip Y))) := by
  intro g h hgh
  apply Set.disjoint_left.mpr
  rintro z ⟨u,hu,rfl⟩ ⟨v,hv,hvEq⟩
  change h • v = g • u at hvEq
  have he : g⁻¹*h=1 := strip_eq_one σ hY (g⁻¹*h) hv (by
    rw [mul_smul,hvEq,inv_smul_smul]
    exact hu)
  exact hgh (inv_mul_eq_one.mp he)

/-- Actual quotient norm bounds every integral cusp strip, independent of atlas choices. -/
lemma strip_mass_le (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (σ : KloostermanCosets.SL2) {Y : ℝ} (hY : 1≤Y) :
    (∫⁻z in scaling q σ • strip Y,ENNReal.ofReal (‖representative χ f z‖^2))≤
      ENNReal.ofReal (‖f‖^2) := by
  have hi : ∀g : effectiveGamma0 q,∀z : ℍ,
      ENNReal.ofReal (‖representative χ f (g • z)‖^2)=ENNReal.ofReal (‖representative χ f z‖^2) := by
    intro g z
    rw [representative_automorphic,norm_mul,norm_character,one_mul]
  apply (FundamentalPackingMass.lintegral_le (gamma0Domain_fundamental q)
    (CuspStripMeasure.scaled_strip_measurable σ Y) (strip_packing σ hY) _ hi).trans_eq
  calc
    _ = ∫⁻z in gamma0Domain q,ENNReal.ofReal (‖f z‖^2) :=
      lintegral_congr_ae ((representative_ae_domain χ f).fun_comp (fun z : ℂ => ENNReal.ofReal (‖z‖^2)))
    _ = _ := L2MassControl.lintegral_sq_norm f

lemma tail_le_norm (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (σ : KloostermanCosets.SL2) (n : ℤ) {Y : ℝ} (hY : 1≤Y) :
    (∫⁻y in Set.Ioi Y,ENNReal.ofReal (‖mode χ f σ n y‖^2/y^2))≤ENNReal.ofReal (‖f‖^2) :=
  (tail_le_strip χ f σ n (zero_le_one.trans hY)).trans (strip_mass_le χ f σ hY)

/-- True original nonzero eigenvector modes at every integral singular cusp are K profiles. -/
theorem classify (χ : DirichletCharacter ℂ q)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
    (σ : KloostermanCosets.SL2) (hs : Singular χ σ)
    (n : ℤ) (hn : n≠0) (ν : ℂ) (hν : ν^2=1/4-(lam:ℂ)) :
    ∃C : ℂ,mode χ u.val σ n =ᵐ[volume.restrict (Set.Ioi (0:ℝ))]
      (fun y => C*((Real.sqrt y:ℂ)*BesselK.K ν (2*Real.pi*|(n:ℝ)| *y))) := by
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn
  have ha : 0<2*Real.pi*|(n:ℝ)| := mul_pos (mul_pos (by norm_num) Real.pi_pos) (abs_pos.mpr hnR)
  apply WeakBesselClassification.weak ν ha (locallyIntegrableOn_mode χ u.val σ n)
  · rw [OriginalBesselFourierModes.potential_eq lam n ν hν]
    exact OriginalRegularFourierModes.weak_real χ u lam he σ hs n
  · exact (tail_le_norm χ u.val σ n le_rfl).trans_lt ENNReal.ofReal_lt_top

end DirichletWeylBound.OriginalCuspModeClassification
