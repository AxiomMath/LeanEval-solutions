module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortParabolicFull
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalRightSpectrum

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortParabolicFullPrincipal
open Complex Real Set MeasureTheory ProductMellin PhysicalProfileDyadic HOctantPoisson
open scoped ContDiff

/-- The full original compact H contribution has a genuine right-principal bound. -/
theorem exists_bound {c ε : ℝ}(hc : 0<c)(hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀ {q : ℕ}[NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀(T Δ σ : ℝ)(M K : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(k : Index 4),
    64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 →
    k∈AdmissibleShortRetainedHSelection.selected q T K v e σ →
    let H := AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ AdmissibleShortRetainedHCompact.cutoff
    ‖AnisotropicPrincipalProfile.error χ (verticalSpectrum H (fun _=>1+c)) (fun _=>1+c)‖≤
      C*(q:ℝ)^ε*Δ^20*(∏i,(PhysicalProfileDyadic.scales k i)^(1+c))*
        ‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖*
        (AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k))^(-3/2:ℝ)/T*
        (1+T^2/AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k))^10 := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortParabolicFull.exists_profile_bound (fun _=>1+c)
  obtain ⟨J,hJ,hj⟩ := PrincipalRightSpectrum.exists_bound c ε hc hε
  refine ⟨J*C,by positivity,?_⟩
  intro q hq hcube χ hχ T Δ σ M K v e k hT hΔ hDT hσ hk
  let H := AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ AdmissibleShortRetainedHCompact.cutoff
  have hH := AdmissibleShortRetainedHSmooth.smooth χ hΔ (by nlinarith : Δ≤T) hσ M v e k
    AdmissibleShortRetainedHCompact.smooth
    AdmissibleShortRetainedHCompact.compact
  have hcont := PrincipalResidueStrata.continuous_verticalSpectrum hH (fun _=>by norm_num : ∀i : Fin 4,(0:ℝ)<1/2)
    (AdmissibleShortRetainedHSmooth.support χ T Δ M v e k σ _) (fun _=>1+c)
  obtain ⟨hi,hm⟩ := hb χ T Δ σ M K v e k hT hΔ hDT hσ hk
  have hpoint (t : Space 4) : ‖verticalSpectrum H (fun _=>1+c) t‖≤
      (1+‖verticalLine (fun _=>1+c) t‖)^4*‖verticalSpectrum H (fun _=>1+c) t‖ := by
    have hw : (1:ℝ)≤(1+‖verticalLine (fun _=>1+c) t‖)^4 := one_le_pow₀ (by linarith [norm_nonneg (verticalLine (fun _=>1+c) t)])
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  have hir : Integrable (fun t : Space 4=>‖verticalSpectrum H (fun _=>1+c) t‖) :=
    hi.mono' hcont.norm.aestronglyMeasurable (Filter.Eventually.of_forall (fun t=>by simpa only [norm_norm] using hpoint t))
  have hmass := (integral_mono hir hi hpoint).trans hm
  exact (hj q hcube χ hχ _ hir).trans ((mul_le_mul_of_nonneg_left hmass (by positivity)).trans_eq (by ring))

end DirichletWeylBound.AdmissibleShortParabolicFullPrincipal
