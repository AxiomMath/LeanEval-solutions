module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadPhysicalMassBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortFourierMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.AdmissibleShortBroadPolynomial
open ProductMellin PhysicalProfileDyadic HOctantPoisson
open AdmissibleShortBroadPhysicalMassBound

/-- The genuine broad complementary modulus is polynomially bounded on its actual sample box. -/
lemma modulus_le {q : ℕ}[NeZero q]{T : ℝ}(hT : 1≤T)(hQ : 2≤(q:ℝ)*T)(M : ℕ)
    {z : GlobalHSeries.Index}(hz : z∈PositiveFourReindex.box
      (AdmissibleShortBroadPhysicalMass.cutoffs (AdmissibleShortHFullFamily.cutoffs q T M))) :
    ((q*z.2.2.val:ℕ):ℝ)≤4*((q:ℝ)*T)^(AdmissibleShortFiniteRestriction.modulusOrder M+1) := by
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hq0 : (0:ℝ)<q := by linarith
  have hQ0 : 0<(q:ℝ)*T := by linarith
  have hqQ : (q:ℝ)≤(q:ℝ)*T := le_mul_of_one_le_right hq0.le hT
  have hm : (AdmissibleShortHFullFamily.modulusCutoff q T M:ℝ)≤((q:ℝ)*T)^AdmissibleShortFiniteRestriction.modulusOrder M :=
    (Nat.floor_le (by positivity : 0≤((q:ℝ)*T)^AdmissibleShortFiniteRestriction.modulusOrder M/(q:ℝ))).trans
      (div_le_self (by positivity) hq)
  have hm1 : 1≤((q:ℝ)*T)^AdmissibleShortFiniteRestriction.modulusOrder M := by
    apply Real.one_le_rpow (by linarith)
    unfold AdmissibleShortFiniteRestriction.modulusOrder
    positivity
  have hz' : (z.2.2:ℝ)≤2*((AdmissibleShortHFullFamily.modulusCutoff q T M:ℝ)+1) := by
    exact_mod_cast (PositiveFourReindex.mem_box _ z).mp hz 3
  rw [Nat.cast_mul]
  calc
    _ ≤ (q:ℝ)*(4*((q:ℝ)*T)^AdmissibleShortFiniteRestriction.modulusOrder M) :=
      mul_le_mul_of_nonneg_left (by linarith only [hz',hm,hm1]) hq0.le
    _ ≤ ((q:ℝ)*T)*(4*((q:ℝ)*T)^AdmissibleShortFiniteRestriction.modulusOrder M) :=
      mul_le_mul_of_nonneg_right hqQ (by positivity)
    _ = _ := by rw [Real.rpow_add hQ0,Real.rpow_one];ring

/-- A coarse absolute bound for the actual unprojected broad sample, valid for both branches. -/
theorem exists_term_bound (M : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ),1≤Δ → Δ^2≤T → 2≤(q:ℝ)*T →
    ∀v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∀(b : Bool)(z : GlobalHSeries.Index)(m : Fin 3→ℤ),
    z∈PositiveFourReindex.box (AdmissibleShortBroadPhysicalMass.cutoffs (AdmissibleShortHFullFamily.cutoffs q T M)) →
    ‖AdmissibleShortDyadicPoisson.positiveTerm χ T Δ ((v.1+1:ℕ):ℝ) v.2 b z.2.2 m‖≤
      C*((q:ℝ)*T)^(AdmissibleShortFiniteRestriction.modulusOrder M+9)*Real.sqrt (NormalizedMinusEstimate.volumeScale v.2) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortFourierMass.exists_zero_bound 1 (by norm_num)
  refine ⟨4*C,by positivity,?_⟩
  intro q iq χ T Δ hΔ hDT hQ v hv b z m hz
  let : NeZero z.2.2.val := ⟨z.2.2.ne_zero⟩
  have hT : 1≤T := by nlinarith only [hΔ,hDT]
  have hT0 : 0<T := by linarith
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hTQ : T≤(q:ℝ)*T := le_mul_of_one_le_left hT0.le hq
  have hDQ : Δ≤(q:ℝ)*T := (by nlinarith only [hΔ,hDT] : Δ≤T).trans hTQ
  have hQ0 : 0<(q:ℝ)*T := by linarith
  let c : ℝ := ((q*z.2.2.val:ℕ):ℝ)
  have hc : 1≤c := by
    dsimp [c]
    exact_mod_cast (NeZero.one_le : 1≤q*z.2.2.val)
  have hc0 : 0<c := by linarith
  have hcQ := modulus_le hT hQ M hz
  have hvol := AdmissibleShortSmallXCount.volume_bound hQ hv
  have hrad := ShortDyadicCoarseBounds.radius_le v.2 hc
  have hrad0 : 0≤ShortFrequencyDecay.radius (NormalizedMinusEstimate.argumentScale v.2 c) := by
    unfold ShortFrequencyDecay.radius;positivity
  have hradQ := hrad.trans (mul_le_mul hcQ hvol (Real.sqrt_nonneg _) (by positivity))
  have hdec0 := (AdmissibleShortAFEFrequencyDecay.afeDecay_pos (q:=q) 1 hT0 (by positivity : 0<((v.1+1:ℕ):ℝ)) v.2).le
  have hdec : AdmissibleShortAFEFrequencyDecay.afeDecay 1 q T ((v.1+1:ℕ):ℝ) v.2≤1 := by
    rw [AdmissibleShortAFEFrequencyDecay.afeDecay_eq]
    have hn0 := (DyadicPoisson.scales_pos v.2 0).le
    have hn1 := (DyadicPoisson.scales_pos v.2 1).le
    have hn2 := (DyadicPoisson.scales_pos v.2 2).le
    have h₁ := Real.rpow_le_one_of_one_le_of_nonpos
      (show 1≤1+DyadicPoisson.scales v.2 0/((q:ℝ)*T) by
        have h : 0≤DyadicPoisson.scales v.2 0/((q:ℝ)*T) := by positivity
        linarith) (show -(1:ℝ)≤0 by norm_num)
    have h₂ := Real.rpow_le_one_of_one_le_of_nonpos
      (show 1≤1+((v.1+1:ℕ):ℝ)^2*DyadicPoisson.scales v.2 1*DyadicPoisson.scales v.2 2/(((q:ℝ)*T)^2) by
        have h : 0≤((v.1+1:ℕ):ℝ)^2*DyadicPoisson.scales v.2 1*DyadicPoisson.scales v.2 2/(((q:ℝ)*T)^2) := by positivity
        linarith)
      (show -(1:ℝ)≤0 by norm_num)
    exact (mul_le_mul h₁ h₂ (by positivity) zero_le_one).trans_eq (by norm_num)
  apply (AdmissibleShortCompleteSumBound.norm_term_le χ T Δ ((v.1+1:ℕ):ℝ) v.2 b m).trans
  apply (hb q χ T Δ ((v.1+1:ℕ):ℝ) c v.2 hΔ hDT (by positivity) hc0 b _).trans
  calc
    _ ≤ C*Real.sqrt (NormalizedMinusEstimate.volumeScale v.2)*((q:ℝ)*T)*
        ((4*((q:ℝ)*T)^(AdmissibleShortFiniteRestriction.modulusOrder M+1))*((q:ℝ)*T)^5)*((q:ℝ)*T)^2*1 := by
      gcongr
    _ = _ := by
      rw [Real.rpow_add hQ0 _ (9:ℝ),Real.rpow_add hQ0 _ (1:ℝ),Real.rpow_one,Real.rpow_ofNat]
      ring

end DirichletWeylBound.AdmissibleShortBroadPolynomial
