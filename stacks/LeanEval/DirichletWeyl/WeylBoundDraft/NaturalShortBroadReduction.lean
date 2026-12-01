module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalShortCutoffReduction
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadHReplacement
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortConductorWidthScale

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NaturalShortBroadReduction
open Complex WeightedShortAFEOffDiagonalTails
open scoped ComplexConjugate

def sign {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : Bool) (T Δ : ℝ) (M : ℕ) : ℂ :=
  WeightedShortAFERawTerms.factor b*conj (AdmissibleShortBroadHReplacement.broad χ b T Δ M)

/-- Broad H family with the SAME actual signed spectral residual as the original reduction. -/
def value {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ : ℝ)
    (hΔ : 1≤Δ) (hT : Δ^2≤T) (M : ℕ) : ℂ :=
  sign χ false T Δ M+sign χ true T Δ M-NaturalShortReduction.residual χ T Δ hΔ hT

/-- The genuine remaining broad-family estimate; all widths/caps and original residual retained. -/
def Bound (M : ℕ) : Prop :=
  ∀ η : ℝ,0<η → ∀ δ : ℝ,0<δ → ∀ cap : ℝ,0<cap →
    ∃ ε₀ : ℝ,0<ε₀ ∧ ε₀≤cap ∧ ε₀≤1/2 ∧ ∃ C : ℝ,0≤C ∧ ∃ K : ℝ,1≤K ∧
      ∀ q (_hq : q.IsCubeFree') [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → χ≠1 → ∀ T : ℝ,K*(q:ℝ)^δ≤T →
        ∀ hΔ : 1≤T^ε₀,∀ hT : (T^ε₀)^2≤T,
          (value χ T (T^ε₀) hΔ hT M).re≤C*(q:ℝ)^η*T^(1+η)

/-- The actual both-sign H replacement, with exact spectral factors and no projected tail bound. -/
theorem exists_error (δ γ : ℝ) (hδ : 0<δ) (hγ : 0<γ) (M : ℕ) (hM : 182≤M) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q),χ.IsPrimitive → ∀T Δ : ℝ,
      64*Real.pi*(q:ℝ)^γ≤T → T^δ≤Δ → ∀hΔ : 1≤Δ,∀hDT : Δ^2≤T,
      ‖NaturalShortCutoffReduction.value χ T Δ hΔ hDT M-value χ T Δ hΔ hDT M‖≤
        C*((q:ℝ)*T)^(182-(M:ℝ)) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortBroadHReplacement.exists_error δ γ hδ hγ M hM
  refine ⟨(4/Real.pi)*C,by positivity,?_⟩
  intro q iq χ hχ T Δ hT hD hΔ hDT
  have hq0 : (0:ℝ)<q := by exact_mod_cast (NeZero.pos q)
  have hT0 : 0<T := lt_of_lt_of_le (by positivity : 0<64*Real.pi*(q:ℝ)^γ) hT
  have hQ : 0≤(q:ℝ)*T := by positivity
  have he (b : Bool) : ‖hPart T Δ χ b M-sign χ b T Δ M‖≤
      (2/Real.pi)*C*((q:ℝ)*T)^(182-(M:ℝ)) := by
    have h := hb q χ hχ T Δ hT hD hDT b
    have heq :
        (∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : HOctantPoisson.Signs,∑'z : GlobalHSeries.Index,
          HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
            (AdmissibleShortHFullFamily.profile χ b T Δ M v e) z)-AdmissibleShortBroadHReplacement.broad χ b T Δ M=
        AdmissibleShortFiniteRestriction.finite χ b T Δ M-
          (AdmissibleShortHFullFamily.zeroResidual χ b T Δ M+AdmissibleShortBroadHReplacement.broad χ b T Δ M) := by
      rw [AdmissibleShortHFullFamily.finite_eq χ hχ b T Δ M hQ]
      ring
    unfold hPart sign
    rw [←mul_sub,←map_sub,norm_mul,norm_conj,heq]
    exact (mul_le_mul (norm_factor_le b) h (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hid : NaturalShortCutoffReduction.value χ T Δ hΔ hDT M-value χ T Δ hΔ hDT M=
      (hPart T Δ χ false M-sign χ false T Δ M)+(hPart T Δ χ true M-sign χ true T Δ M) := by
    unfold NaturalShortCutoffReduction.value value
    ring
  rw [hid]
  exact ((norm_add_le _ _).trans (add_le_add (he false) (he true))).trans_eq (by ring)

/-- A true broad H bound at a fixed cutoff at least182 gives the ORIGINAL H bound.
The cutoff correction costs only a uniform constant, absorbed without spending eta. -/
theorem original_of_broad (M : ℕ) (hM : 182≤M) (hB : Bound M) : NaturalShortCutoffReduction.Bound M := by
  intro η hη δ hδ cap hcap
  obtain ⟨e,he,hecap,hehalf,C,hC,K,hK,hb⟩ := hB η hη δ hδ cap hcap
  obtain ⟨E,hE,herr⟩ := exists_error e δ he hδ M hM
  refine ⟨e,he,hecap,hehalf,C+E,by positivity,max K (64*Real.pi),hK.trans (le_max_left _ _),?_⟩
  intro q hq iq χ hp hn T hT hΔ hDT
  have hqd : 0≤(q:ℝ)^δ := by positivity
  have htK := (mul_le_mul_of_nonneg_right (le_max_left K (64*Real.pi)) hqd).trans hT
  have htpi := (mul_le_mul_of_nonneg_right (le_max_right K (64*Real.pi)) hqd).trans hT
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have ht := SmallXPowerAbsorption.threshold hq1 hδ.le (by nlinarith [Real.pi_gt_three] : 1≤64*Real.pi) htpi
  have hT1 : 1≤T := by nlinarith [Real.pi_gt_three]
  have hbound := hb q hq χ hp hn T htK hΔ hDT
  have he' := (herr q χ hp T (T^e) htpi le_rfl hΔ hDT).trans (mul_le_mul_of_nonneg_left
    (ShortConductorWidthScale.boundary_le_target hq1 hT1 hη hM) hE.le)
  have hre := Complex.re_le_norm (NaturalShortCutoffReduction.value χ T (T^e) hΔ hDT M-value χ T (T^e) hΔ hDT M)
  rw [Complex.sub_re] at hre
  change (NaturalShortCutoffReduction.value χ T (T^e) hΔ hDT M).re≤_
  nlinarith

end DirichletWeylBound.NaturalShortBroadReduction
