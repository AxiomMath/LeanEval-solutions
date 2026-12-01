module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortParabolicSpectrum
public import LeanEval.DirichletWeyl.WeylBoundDraft.MellinDualBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortParabolicNonprincipal
open Complex Real Set MeasureTheory ProductMellin PhysicalProfileDyadic HOctantPoisson
open scoped ContDiff

/-- The actual full compact profile is consumed by the genuine nonprincipal mean theorem. -/
theorem exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    {a : ℝ} (ha : 0<a) (ha1 : a≤1) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ)[NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀(T Δ σ : ℝ)(M K : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(k : Index 4),
    64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 →
    k∈AdmissibleShortRetainedHSelection.selected q T K v e σ →
    let H := AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ AdmissibleShortRetainedHCompact.cutoff
    ‖AnisotropicProfileError.error χ (AdmissibleShortHProfile.twist q false e)
      (verticalSpectrum H (fun _=>1/2+a)) (fun _=>1/2+a)‖≤
      C*Δ^22*(∏i,(scales k i)^(1/2+a))*
        ‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (scales k)‖*
        (AdmissibleShortHGaussianNormalized.center q v.2 (scales k))^(-3/2:ℝ)/T*
        (q:ℝ)^(3/2+a)*(1+T^2/AdmissibleShortHGaussianNormalized.center q v.2 (scales k))^11 := by
  obtain ⟨D,hD,hd⟩ := AdmissibleShortParabolicSpectrum.exists_profile_bound (fun _=>1/2+a)
  obtain ⟨E,hE,he⟩ := MellinDualBound.exists_mellin_bound hA hprime (1/2+a) a (by linarith) ha ha1
  have hn : 0<‖((2*π:ℝ)^4:ℂ)⁻¹‖ := norm_pos_iff.mpr (by norm_cast;positivity)
  refine ⟨‖((2*π:ℝ)^4:ℂ)⁻¹‖*E*D,by positivity,?_⟩
  intro q _ hq χ hχ T Δ σ M K v e k hT hΔ hDT hσ hk
  have hP : 0≤∏i,scales k i^(1/2+a) := Finset.prod_nonneg (fun i _=>Real.rpow_nonneg (scales_pos k i).le _)
  have hX := AdmissibleShortHGaussianNormalized.center_pos q v.2 (scales k) (scales_pos k)
  have hT0 : 0<T := lt_of_lt_of_le (by positivity) hT
  have h := he q hq χ hχ (AdmissibleShortHProfile.twist q false e) _ _ _
    (AdmissibleShortRetainedHSmooth.smooth χ hΔ (by nlinarith : Δ≤T) hσ M v e k
      AdmissibleShortRetainedHCompact.smooth AdmissibleShortRetainedHCompact.compact)
    (fun _=>by norm_num) (AdmissibleShortRetainedHSmooth.support χ T Δ M v e k σ _)
    (fun _=>1/2+a) (fun _=>le_rfl) _ (by positivity)
    (hd χ T Δ σ M K v e k hT hΔ hDT hσ hk)
  dsimp only
  rw [AnisotropicProfileError.error,norm_mul]
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)

end DirichletWeylBound.AdmissibleShortParabolicNonprincipal
