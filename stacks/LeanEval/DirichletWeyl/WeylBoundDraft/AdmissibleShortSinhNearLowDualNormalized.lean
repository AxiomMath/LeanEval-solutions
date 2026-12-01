module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearLowDual
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearHalfNormalization

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearLowDualNormalized
open Complex Real Set MeasureTheory ProductMellin HOctantPoisson
open AdmissibleShortHGaussianNormalized AdmissibleShortSinhNearHSpectrum

/-- Original nonprincipal nearzero H mass at the half-plus-epsilon contour. All cutoff
losses are explicit small-radius polynomials, and the original d-weight is preserved. -/
theorem exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (ε : ℝ) (hε : 0<ε) (hε1 : ε≤1) : ∃C : ℝ,0<C ∧
    ∀ {q : ℕ} [NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀ (T Δ R L : ℝ) (M : ℕ) (v : DyadicTailSummation.Index) (e : Signs)
        (k : PhysicalProfileDyadic.Index 4),
      1≤Δ → Δ≤T → 0<R → R≤T → 0<L →
      T/(64*Real.pi)≤center q v.2 (PhysicalProfileDyadic.scales k) →
      ‖∫t : Space 4,verticalSpectrum (AdmissibleShortSinhNearHProfile.low χ T Δ R L M v e k)
        (fun _=>1/2+ε) t*SignedHDual.nonprincipal χ (AdmissibleShortHProfile.twist q true e)
          (verticalLine (fun _=>1/2+ε) t)‖≤
        C*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*T*R*Real.sqrt ((8*L)^3)*
          (AdmissibleShortSinhNearCubicScale.bound R L)^10*
          ((∏i,PhysicalProfileDyadic.scales k i)*(q:ℝ))^ε := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortSinhNearLowDual.exists_bound hA hprime (1/2+ε) ε
    (by linarith) hε hε1 (fun _=>1/2+ε) (fun _=>le_rfl)
  refine ⟨32*C,by positivity,?_⟩
  intro q _ hq χ hχ T Δ R L M v e k hΔ hDT hR hRT hL hTX
  have hT : 0≤T := le_trans (by norm_num) (hΔ.trans hDT)
  have hD : 0≤Δ := le_trans (by norm_num) hΔ
  have hP : 0<(∏i,PhysicalProfileDyadic.scales k i)*(q:ℝ) :=
    mul_pos (Finset.prod_pos (fun i _=>PhysicalProfileDyadic.scales_pos k i)) (by exact_mod_cast NeZero.pos q)
  by_cases hm : ∀i,|AdmissibleShortSinhNearHProfile.normalizedFrequency q v.2 e (base (PhysicalProfileDyadic.scales k)) i|≤8*L
  · have hc := AdmissibleShortSinhNearCubicScale.cubic_bound v.2 e (PhysicalProfileDyadic.scales k)
      (PhysicalProfileDyadic.scales_pos k) (hΔ.trans hDT) hL hTX hm
    have hs : Real.sqrt |AdmissibleShortSinhNearCompactIdentity.cubicScale q e (PhysicalProfileDyadic.scales k)|≤
        (64*Real.pi)*Real.sqrt ((8*L)^3) := by
      apply (Real.sqrt_le_sqrt hc).trans_eq
      rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_pos (by positivity : (0:ℝ)<64*Real.pi)]
    apply (hb hq χ hχ T Δ R L M v e k hΔ hDT hR hRT hL hTX).trans
    calc
      _ = C*(‖AdmissibleShortSinhNearHChart.amplitude χ T Δ R v (PhysicalProfileDyadic.scales k)‖*
        (∏i,PhysicalProfileDyadic.scales k i^(1/2+ε))*(q:ℝ)^(3/2+ε))*
        (AdmissibleShortSinhNearCubicScale.bound R L)^10 := by ring
      _ = C*(‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*T*R/(2*Real.pi)*
        Real.sqrt |AdmissibleShortSinhNearCompactIdentity.cubicScale q e (PhysicalProfileDyadic.scales k)| *
        ((∏i,PhysicalProfileDyadic.scales k i)*(q:ℝ))^ε)*
        (AdmissibleShortSinhNearCubicScale.bound R L)^10 := by
          rw [AdmissibleShortSinhNearHalfNormalization.shifted_mass χ hT hD hR v e _ (PhysicalProfileDyadic.scales_pos k)]
      _ ≤ C*(‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*T*R/(2*Real.pi)*
        ((64*Real.pi)*Real.sqrt ((8*L)^3))*((∏i,PhysicalProfileDyadic.scales k i)*(q:ℝ))^ε)*
        (AdmissibleShortSinhNearCubicScale.bound R L)^10 := by gcongr
      _ = _ := by field_simp;ring
  · push Not at hm
    have hz (t : Space 4) : verticalSpectrum (AdmissibleShortSinhNearHProfile.low χ T Δ R L M v e k) (fun _=>1/2+ε) t=0 := by
      rw [spectrum_eq χ hΔ hDT hR L M v e k,
        AdmissibleShortSinhNearLowMellin.carrier_zero χ T Δ R 1 hL M v e k hm,
        AdmissibleShortSinhNearLowMellin.carrier_zero χ T Δ R (-1) hL M v e k hm]
      simp only [CompactLogMellin.transform,Pi.zero_apply,mul_zero,integral_zero,add_zero]
    simp only [hz,zero_mul,integral_zero,norm_zero]
    positivity
end DirichletWeylBound.AdmissibleShortSinhNearLowDualNormalized
