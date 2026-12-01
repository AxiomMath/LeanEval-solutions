module

public import LeanEval.DirichletWeyl.WeylBoundDraft.RetainedAFEValue
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortRetainedHSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadPhysicalCount
public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicTailDecay

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.RetainedAFESeries
open Complex Real Set MeasureTheory PhysicalProfileDyadic ProductMellin HOctantPoisson

/-- The literal sampled packet keeps arbitrary AFE suppression; the broad frequency cutoff
cost is explicit and independent of the physical dyadic packet index. -/
theorem exists_bound (A : ℝ) (hA : 0<A) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q),χ.IsPrimitive →
      ∀(T Δ σ : ℝ)(M : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(k : Index 4),
      1≤Δ → Δ^2≤T → 2≤(q:ℝ)*T → v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T) →
      ‖AdmissibleShortRetainedHSeries.series χ T Δ M v e k σ AdmissibleShortRetainedHCompact.cutoff‖≤
        C*‖AdmissibleShortHFullFamily.coefficient q v‖*((q:ℝ)*T)^(AdmissibleShortSmallXCount.exponent M+7)*
          AdmissibleShortAFEFrequencyDecay.afeDecay A q T ((v.1+1:ℕ):ℝ) v.2 := by
  classical
  obtain ⟨C,hC,hb⟩ := RetainedAFEValue.exists_bound A hA
  refine ⟨256*C,by positivity,?_⟩
  intro q _ χ hχ T Δ σ M v e k hΔ hDT hQ hv
  let Q : ℝ := (q:ℝ)*T
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hT : 0<T := by nlinarith
  have hΔ0 : 0≤Δ := by linarith
  have hQ0 : 0<Q := by dsimp [Q];linarith
  have hTQ : T≤Q := le_mul_of_one_le_left hT.le hq1
  have hw : Δ*T≤Q^2 := by nlinarith [show Δ≤T by nlinarith]
  have hV := AdmissibleShortSmallXCount.volume_bound hQ hv
  have hE := (AdmissibleShortAFEFrequencyDecay.afeDecay_pos (q:=q) A hT (by positivity : (0:ℝ)<(v.1+1:ℕ)) v.2).le
  have hpoint (z : GlobalHSeries.Index) :
      ‖((weight k (HSeriesMellin.point z)*BroadFourCutoff.value (AdmissibleShortHFullFamily.cutoffs q T M)
          (HSeriesMellin.point z):ℝ):ℂ)*
        AdmissibleShortRetainedHArithmetic.value χ T Δ ((v.1+1:ℕ):ℝ) v.2 σ AdmissibleShortRetainedHCompact.cutoff z.2.2
          (octant e (HActualMellin.frequency z))‖≤
      C*Q^7*AdmissibleShortAFEFrequencyDecay.afeDecay A q T ((v.1+1:ℕ):ℝ) v.2 := by
    have hcut : ‖((weight k (HSeriesMellin.point z)*BroadFourCutoff.value (AdmissibleShortHFullFamily.cutoffs q T M)
        (HSeriesMellin.point z):ℝ):ℂ)‖≤1 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (weight_nonneg _ _) (BroadFourCutoff.nonneg _ _))]
      exact (mul_le_of_le_one_left (BroadFourCutoff.nonneg _ _) (weight_le_one _ _)).trans (BroadFourCutoff.le_one _ _)
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) hcut).trans
    apply (hb q χ T Δ ((v.1+1:ℕ):ℝ) v.2 σ z.2.2 (octant e (HActualMellin.frequency z)) hΔ hDT (by positivity)).trans
    calc
      _ = C*(Δ*T)*Real.sqrt (NormalizedMinusEstimate.volumeScale v.2)*
        AdmissibleShortAFEFrequencyDecay.afeDecay A q T ((v.1+1:ℕ):ℝ) v.2 := by ring
      _ ≤ C*Q^2*Q^5*AdmissibleShortAFEFrequencyDecay.afeDecay A q T ((v.1+1:ℕ):ℝ) v.2 := by gcongr
      _ = _ := by ring
  rw [AdmissibleShortRetainedHSeries.series_eq χ hχ,norm_mul]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun z _=>hpoint z))) (norm_nonneg _)).trans
  simp only [Finset.sum_const,nsmul_eq_mul]
  calc
    _ ≤ ‖AdmissibleShortHFullFamily.coefficient q v‖*(256*Q^AdmissibleShortSmallXCount.exponent M*
        (C*Q^7*AdmissibleShortAFEFrequencyDecay.afeDecay A q T ((v.1+1:ℕ):ℝ) v.2)) := by
      gcongr
      exact AdmissibleShortBroadPhysicalCount.cutoff_card_bound hQ M
    _ = _ := by rw [Real.rpow_add hQ0,Real.rpow_ofNat];ring

lemma decay_bad {q : ℕ}[NeZero q] {T A ρ : ℝ} (hT : 0<T) (hA : 0<A)
    (v : DyadicTailSummation.Index) (hv : DyadicTailMajorant.bad ((q:ℝ)*T) ρ v) :
    AdmissibleShortAFEFrequencyDecay.afeDecay A q T ((v.1+1:ℕ):ℝ) v.2≤((q:ℝ)*T)^(-ρ*A) := by
  rw [AdmissibleShortAFEFrequencyDecay.afeDecay_eq]
  exact DyadicTailDecay.tail_bound (mul_pos (by exact_mod_cast NeZero.pos q) hT) hA
    (by positivity : (0:ℝ)<(v.1+1:ℕ)) (DyadicPoisson.scales_pos v.2 0)
    (DyadicPoisson.scales_pos v.2 1) (DyadicPoisson.scales_pos v.2 2) hv

/-- Arbitrary AFE-bad saving for each unchanged original retained packet, uniformly in k. -/
theorem exists_bad_bound (ρ B : ℝ) (hρ : 0<ρ) (hB : 0<B) (M : ℕ) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q),χ.IsPrimitive →
      ∀(T Δ σ : ℝ)(v : DyadicTailSummation.Index)(e : Signs)(k : Index 4),
      1≤Δ → Δ^2≤T → 2≤(q:ℝ)*T → v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T) →
      DyadicTailMajorant.bad ((q:ℝ)*T) ρ v →
      ‖AdmissibleShortRetainedHSeries.series χ T Δ M v e k σ AdmissibleShortRetainedHCompact.cutoff‖≤
        C*‖AdmissibleShortHFullFamily.coefficient q v‖*((q:ℝ)*T)^(-B) := by
  let A : ℝ := (AdmissibleShortSmallXCount.exponent M+7+B)/ρ
  have hA : 0<A := div_pos (by linarith [AdmissibleShortSmallXCount.exponent_nonneg M]) hρ
  obtain ⟨C,hC,hb⟩ := exists_bound A hA
  refine ⟨C,hC,?_⟩
  intro q _ χ hχ T Δ σ v e k hΔ hDT hQ hv hbad
  have hT : 0<T := by nlinarith
  have hQ0 : 0<(q:ℝ)*T := by linarith
  have he : AdmissibleShortSmallXCount.exponent M+7+(-ρ*A)=-B := by dsimp [A];field_simp;ring
  apply (hb q χ hχ T Δ σ M v e k hΔ hDT hQ hv).trans
  calc
    _ ≤ C*‖AdmissibleShortHFullFamily.coefficient q v‖*((q:ℝ)*T)^(AdmissibleShortSmallXCount.exponent M+7)*((q:ℝ)*T)^(-ρ*A) :=
      mul_le_mul_of_nonneg_left (decay_bad hT hA v hbad) (by positivity)
    _ = C*‖AdmissibleShortHFullFamily.coefficient q v‖*
      (((q:ℝ)*T)^(AdmissibleShortSmallXCount.exponent M+7)*((q:ℝ)*T)^(-ρ*A)) := by ring
    _ = _ := by rw [←Real.rpow_add hQ0,he]

end DirichletWeylBound.RetainedAFESeries
