module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhHScaleBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhHDual

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.SinhHNormalizedDual
open ProductMellin PhysicalProfileDyadic HOctantPoisson AdmissibleShortHGaussianNormalized
open AdmissibleShortSinhHProfile AdmissibleShortSinhHSpectrum

/-- Actual normalized MINUS shell nonprincipal bound. The radius appears with positive first
power after true physical half-contour cancellation; inactive original shells vanish exactly. -/
theorem exists_bound {A : ℝ}(hA : 2≤A)(hprime : PrimeFieldCharacterSumBound A)
    (ε : ℝ)(hε : 0<ε)(hε1 : ε≤1)(N : ℕ) :
    ∃C R₀ : ℝ,0<C ∧ 4≤R₀ ∧ ∀(q : ℕ)[NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀w : (ZMod q)ˣ,
      ∀T Δ σ r R : ℝ,∀M : ℕ,∀v : DyadicTailSummation.Index,∀e : Signs,∀k : Index 4,
      64*Real.pi≤T → σ^2=1 → 1≤Δ → Δ^2≤T → 0<r → r≤1/2 → R₀≤R →
      v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T) →
      T/(64*Real.pi)≤center q v.2 (scales k) → center q v.2 (scales k)≤16*T →
      Integrable (fun t : Space 4=>verticalSpectrum (profile χ T Δ R r M v e k σ) (fun _=>1/2+ε) t*
        SignedHDual.nonprincipal χ w (verticalLine (fun _=>1/2+ε) t)) ∧
      ‖AnisotropicProfileError.error χ w (verticalSpectrum (profile χ T Δ R r M v e k σ) (fun _=>1/2+ε))
        (fun _=>1/2+ε)‖≤
      C*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*T*r/(1+Δ*r/2)^N*((q:ℝ)*T)^(21*ε) := by
  obtain ⟨C₁,R₀,hC₁,hR₀,h₁⟩ := AdmissibleShortSinhHDual.exists_bound hA hprime (1/2+ε) ε
    (by linarith) hε hε1 (fun _=>1/2+ε) (fun _=>le_refl _) N
  obtain ⟨C₂,hC₂,h₂⟩ := SinhHScaleBounds.exists_bound ε hε.le N
  refine ⟨C₁*C₂,R₀,by positivity,hR₀,?_⟩
  intro q _ hq χ hχ w T Δ σ r R M v e k hT hσ hΔ hDT hr hr1 hR hv hXlo hXhi
  have hb := h₁ hq χ hχ w T Δ σ r R M v e k hσ hΔ hDT hr hr1 hR hXlo hXhi
  refine ⟨hb.1,?_⟩
  by_cases ha : SinhHSupportGeometry.active σ v.2 e (scales k) r
  · have hn := h₂ q χ T Δ σ r v e k hT (by linarith) hσ hr hr1 hv ha hXlo
    apply hb.2.trans
    calc
      _ = C₁*(‖amplitude χ T Δ v (scales k)‖*r*
        (Real.exp (Real.log (center q v.2 (scales k)*r)))^(-3/2:ℝ)/(1+Δ*r/2)^N*(T*r)^ε*
        (∏i,scales k i^(1/2+ε))*(q:ℝ)^(3/2+ε)) := by ring
      _ ≤ C₁*(C₂*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*T*r/(1+Δ*r/2)^N*((q:ℝ)*T)^(21*ε)) :=
        mul_le_mul_of_nonneg_left hn hC₁.le
      _ = _ := by ring
  · have hRpos : 0<R := by linarith only [hR₀,hR]
    have hz (t : Space 4) : verticalSpectrum (profile χ T Δ R r M v e k σ) (fun _=>1/2+ε) t=0 := by
      rw [spectrum_eq χ hΔ (by nlinarith only [hΔ,hDT]) hσ hr hRpos M v e k]
      unfold CompactLogMellin.transform
      simp only [SinhHSupportGeometry.carrier_zero χ T Δ T hr hr1 hRpos M v e k σ ha,
        SinhHSupportGeometry.carrier_zero χ T Δ (-T) hr hr1 hRpos M v e k σ ha,mul_zero,integral_zero,add_zero]
    simp only [AnisotropicProfileError.error,hz,zero_mul,integral_zero,mul_zero,norm_zero]
    have hT0 : 0<T := lt_of_lt_of_le (by positivity) hT
    positivity

end DirichletWeylBound.SinhHNormalizedDual
