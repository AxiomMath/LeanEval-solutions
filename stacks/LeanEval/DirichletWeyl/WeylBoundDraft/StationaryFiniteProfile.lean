module

public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryCorrectionParameters

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set
open scoped ContDiff
namespace DirichletWeylBound.StationaryFiniteProfile
open RescaledFourierProfile TriplePhaseStationaryDyadic
open StationaryCorrectionPhysical (parameters)

/-- All actual coefficients through R-1, retaining the leading term and every correction. -/
def profile {q : ℕ} (χ : DirichletCharacter ℂ q) (T d C s : ℝ) (n : DyadicSeries.Scale)
    (ε M : Fin 3 → ℝ) (R : ℕ) (z : FourSpace) : ℂ :=
  ∑ J ∈ Finset.range R, StationaryCorrectionPhysical.profile χ T d C s n ε M J z

/-- The exact finite-sum oscillation size; no lower bound on X has been assumed. -/
def size (R : ℕ) (T C : ℝ) (n : DyadicSeries.Scale) : ℝ :=
  heightScale n*T^2*∑ J ∈ Finset.range R, (NormalizedMinusEstimate.argumentScale n C)^(-2-(J : ℝ))

lemma size_nonneg (R : ℕ) (T : ℝ) {C : ℝ} (hC : 0<C) (n : DyadicSeries.Scale) : 0≤size R T C n := by
  have hH := heightScale_pos n
  unfold size
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg (fun J _ => Real.rpow_nonneg (by unfold NormalizedMinusEstimate.argumentScale; positivity) _)

lemma contDiff_profile {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T d C : ℝ}
    (hT : 1≤T) (hd : 0<d) (hC : 0<C) (s : ℝ) (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ) (R : ℕ) :
    ContDiff ℝ ∞ (profile χ T d C s n ε M R) :=
  ContDiff.sum (fun J _ => StationaryCorrectionPhysical.contDiff_profile χ hT hd hC s n ε M J)

lemma support_profile {q : ℕ} (χ : DirichletCharacter ℂ q) (T d C s : ℝ)
    (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ) (R : ℕ) :
    Function.support (profile χ T d C s n ε M R) ⊆ FourierProfileGeometry.box := by
  intro z hz
  by_contra h
  exact hz (Finset.sum_eq_zero (fun J _ => not_not.mp (fun hn => h
    (StationaryCorrectionPhysical.support_profile χ T d C s n ε M J hn))))

lemma profile_eq_remove_phase {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T d C s : ℝ) (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ) (R : ℕ)
    (hT : 1≤T) (hd : 0<d) (hC : 0<C) (hs : s^2=1)
    (ha : parameters s n ε M∈StationaryCorrectionProfile.centerBox)
    (z : FourSpace) (hz : z∈FourierProfileGeometry.box) :
    ∃ (hcz : 0<C*z 3) (hm : frequencyParameters s n (StationaryLeadingPhysical.frequencies ε M z)∈TriplePhaseStationaryAmplitude.parameterBox),
      profile χ T d C s n ε M R z=
        (DyadicFourierCutoff.window z : ℂ)*
          TripleStationaryDyadic.coshMain R χ T d (C*z 3) s n (StationaryLeadingPhysical.frequencies ε M z) hT hd hcz hm*
          Complex.exp (I*((2*Real.pi*((StationaryLeadingPhysical.frequencies ε M z) 0*
            (StationaryLeadingPhysical.frequencies ε M z) 1*(StationaryLeadingPhysical.frequencies ε M z) 2)/(C*z 3) : ℝ) : ℂ)) := by
  have hcz : 0<C*z 3 := mul_pos hC (lt_of_lt_of_le (by norm_num) (hz 3).1)
  have hm : frequencyParameters s n (StationaryLeadingPhysical.frequencies ε M z)∈TriplePhaseStationaryAmplitude.parameterBox := by
    rw [StationaryCorrectionPhysical.frequency_parameters]
    exact StationaryCorrectionProfile.parameters_mem ha hz
  refine ⟨hcz,hm,?_⟩
  rw [StationaryCorrectionPhysical.coshMain_eq_sum _ χ T d (C*z 3) s n _ hT hd hcz hs hm]
  unfold profile StationaryCorrectionPhysical.profile
  rw [← Finset.mul_sum]
  have he : Complex.exp (-I*((2*Real.pi*((StationaryLeadingPhysical.frequencies ε M z) 0*
      (StationaryLeadingPhysical.frequencies ε M z) 1*(StationaryLeadingPhysical.frequencies ε M z) 2)/(C*z 3) : ℝ) : ℂ))*
      Complex.exp (I*((2*Real.pi*((StationaryLeadingPhysical.frequencies ε M z) 0*
      (StationaryLeadingPhysical.frequencies ε M z) 1*(StationaryLeadingPhysical.frequencies ε M z) 2)/(C*z 3) : ℝ) : ℂ))=1 := by rw [← Complex.exp_add];simp
  linear_combination -((DyadicFourierCutoff.window z : ℂ)*∑ J ∈ Finset.range R, StationaryCorrectionPhysical.bare χ T d (C*z 3) s n (StationaryLeadingPhysical.frequencies ε M z) J)*he

/-- The zero-index correction is exactly the previously verified physical leading term. -/
lemma zero_eq_leading {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T d C s : ℝ) (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ)
    (hT : 1≤T) (hd : 0<d) (hC : 0<C) (hs : s^2=1)
    (ha : parameters s n ε M∈StationaryCorrectionProfile.centerBox) :
    StationaryCorrectionPhysical.profile χ T d C s n ε M 0=StationaryLeadingPhysical.profile χ T d C n ε M := by
  funext z
  by_cases hz : DyadicFourierCutoff.window z=0
  · simp [StationaryCorrectionPhysical.profile,StationaryLeadingPhysical.profile,hz]
  · obtain ⟨hcz,hm,he⟩ := profile_eq_remove_phase χ T d C s n ε M 1 hT hd hC hs ha z (DyadicFourierCutoff.support_window hz)
    rw [TripleStationaryDyadic.coshMain_one χ T d (C*z 3) s n _ hT hd hcz hs hm] at he
    simpa [profile,StationaryLeadingPhysical.profile,StationaryLeadingPhysical.bare_eq_remove_phase,mul_assoc] using he

/-- Actual finite-sum parameter jets, retaining each X^(-2-J) factor. -/
theorem exists_profile_bound (R N : ℕ) : ∃ K : ℝ, 0<K ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d C s : ℝ) (n : DyadicSeries.Scale)
      (ε M : Fin 3 → ℝ), 1≤T → 0<d → 0<C → |s|≤1 →
      parameters s n ε M∈StationaryCorrectionProfile.centerBox →
      ∀ j≤N, ∀ z : FourSpace,
      ‖iteratedFDeriv ℝ j (profile χ T d C s n ε M R) z‖≤K*size R T C n := by
  choose K hK hKb using (fun J => StationaryCorrectionPhysical.exists_profile_bound J N)
  let B := (∑ J ∈ Finset.range R, K J)+1
  have hsum : 0≤∑ J ∈ Finset.range R, K J := Finset.sum_nonneg (fun J _ => (hK J).le)
  have hB : 0<B := by dsimp [B];linarith
  refine ⟨B,hB,?_⟩
  intro q _ χ T d C s n ε M hT hd hC hs ha j hj z
  have hH := heightScale_pos n
  have hX : 0<NormalizedMinusEstimate.argumentScale n C := div_pos (heightScale_pos n) hC
  unfold profile
  rw [iteratedFDeriv_fun_sum_apply (fun J _ => (StationaryCorrectionPhysical.contDiff_profile χ hT hd hC s n ε M J).contDiffAt.of_le (by simp))]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ J ∈ Finset.range R, B*heightScale n*T^2*(NormalizedMinusEstimate.argumentScale n C)^(-2-(J : ℝ)) := by
      apply Finset.sum_le_sum
      intro J hJ
      apply (hKb J χ T d C s n ε M hT hd hC hs ha j hj z).trans
      have hJB : K J≤B := (Finset.single_le_sum (fun I _ => (hK I).le) hJ).trans (by dsimp [B];linarith)
      gcongr
    _ = _ := by unfold size;simp only [Finset.mul_sum];apply Finset.sum_congr rfl;intro J hJ;ring

/-- Exact physical dilation of the entire finite expansion, with c=q*r in every term. -/
lemma dilate_profile {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d s : ℝ)
    (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ) (hM : ∀ i, M i≠0) {C : ℝ} (hC : C≠0) (R : ℕ) :
    MellinScaling.dilate (physicalScales q M C) (profile χ T d C s n ε M R)=fun x =>
      (DyadicFourierCutoff.window (MellinScaling.scalePoint (physicalScales q M C) x) : ℂ)*
        ∑ J ∈ Finset.range R, StationaryCorrectionPhysical.bare χ T d ((q : ℝ)*x 3) s n (fun i => ε i*x i.castSucc) J := by
  funext x
  change (∑ J ∈ Finset.range R, MellinScaling.dilate (physicalScales q M C)
    (StationaryCorrectionPhysical.profile χ T d C s n ε M J) x)=_
  simp_rw [StationaryCorrectionPhysical.dilate_profile χ T d s n ε M hM hC]
  rw [Finset.mul_sum]

/-- On X>=1 the full finite expansion has the same leading physical size. -/
lemma size_le {R : ℕ} {T C : ℝ} {n : DyadicSeries.Scale}
    (hX : 1≤NormalizedMinusEstimate.argumentScale n C) :
    size R T C n≤(R : ℝ)*heightScale n*T^2*(NormalizedMinusEstimate.argumentScale n C)^(-2 : ℝ) := by
  have hH := heightScale_pos n
  unfold size
  calc
    _ ≤ heightScale n*T^2*∑ J ∈ Finset.range R, (NormalizedMinusEstimate.argumentScale n C)^(-2 : ℝ) := by
      apply mul_le_mul_of_nonneg_left ?_ (by positivity)
      apply Finset.sum_le_sum
      intro J _
      exact Real.rpow_le_rpow_of_exponent_le hX (by have := Nat.cast_nonneg (α := ℝ) J;linarith)
    _ = _ := by simp;ring

end DirichletWeylBound.StationaryFiniteProfile
