module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearJointAmplitude
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhNearPhaseCoefficients

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearLogKernel
open Complex Real Set ProductMellin
open scoped ContDiff
open SinhNearLogPhase
abbrev Spatial := Space 3

/-- Literal compensated nearzero spatial integrand on the fixed logarithmic/w chart. -/
def kernel {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ s X R c : ℝ)
    (m : Fin 3→ℝ) (p : Chart×Spatial) : ℂ :=
  (DyadicRescale.profile p.2:ℂ)*
    (wave 1 (R/X) (SinhNearPhaseCoefficients.coefficients s R c m p.2) p.1*
      AdmissibleShortSinhNearJointAmplitude.amplitude χ 0 0 T Δ Y₁ Y₂ X R p)

lemma smooth {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ Y₁ Y₂ : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) (s X R c : ℝ) (m : Fin 3→ℝ) :
    ContDiff ℝ ∞ (kernel χ T Δ Y₁ Y₂ s X R c m) := by
  have hg : ContDiff ℝ ∞ (fun p : Chart×Spatial=>geometry
      (p.1,(R/X,SinhNearPhaseCoefficients.coefficients s R c m p.2))) :=
    smooth_geometry.comp (contDiff_fst.prodMk (contDiff_const.prodMk
      ((SinhNearPhaseCoefficients.smooth_coefficients s R c m).comp contDiff_snd)))
  have hw : ContDiff ℝ ∞ (fun p : Chart×Spatial=>wave 1 (R/X)
      (SinhNearPhaseCoefficients.coefficients s R c m p.2) p.1) := by
    unfold wave
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hg))).cexp
  exact (Complex.ofRealCLM.contDiff.comp (DyadicRescale.contDiff_profile.comp contDiff_snd)).mul
    (hw.mul (AdmissibleShortSinhNearJointAmplitude.smooth χ 0 0 hΔ hDT hY₁ hY₂ X R))

lemma zero_outside {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ s X R c : ℝ)
    (m : Fin 3→ℝ) (p : Chart) {u : Spatial} (hu : u∉TriplePhaseIntegral.unitBox) :
    kernel χ T Δ Y₁ Y₂ s X R c m (p,u)=0 := by
  have hp : DyadicRescale.profile u=0 := by
    by_contra hn
    exact hu (RescaledMinusJets.profile_support hn)
  simp only [kernel,hp,Complex.ofReal_zero,zero_mul]

/-- Every full four-log/w jet of the original spatial integrand has polynomial loss only
in the explicit original coefficient scale. All conductor/Gaussian parameters remain uniform. -/
theorem exists_bound {K : Set (Space 4)} (hK : IsCompact K) (N : ℕ) :
    ∃C : ℝ,0<C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ s X R c : ℝ) (m : Fin 3→ℝ),
      1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ → s^2=1 → 0<X → 0<R → R≤T → T/(64*Real.pi)≤X →
      ∀j≤N,∀p∈K×ˢIcc (-2:ℝ) 2,∀u : Spatial,
      ‖iteratedFDeriv ℝ j (fun p=>kernel χ T Δ Y₁ Y₂ s X R c m (p,u)) p‖≤
        C*(1+SinhNearPhaseCoefficients.scale R c m)^j := by
  obtain ⟨A,hA,ha⟩ := AdmissibleShortSinhNearJointAmplitude.exists_middle_bound hK N 0 0
  obtain ⟨B,hB,hb⟩ := SinhNearLogPhaseIdentity.exists_bound hK (64*Real.pi) N
  obtain ⟨D,hD,hd⟩ := DyadicRescale.exists_profile_derivative_bound 0
  refine ⟨D*(2^N*B*A),by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ s X R c m hΔ hDT hY₁ hY₂ hs hX hR hRT hTX j hj p hp u
  have hscale := SinhNearPhaseCoefficients.scale_pos hR c m
  by_cases hu : DyadicRescale.profile u=0
  · have he : (fun p=>kernel χ T Δ Y₁ Y₂ s X R c m (p,u))=0 := by funext p;simp [kernel,hu]
    rw [he]
    simp only [iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
    positivity
  · let P := SinhNearPhaseCoefficients.scale R c m
    have hP : 0<P := SinhNearPhaseCoefficients.scale_pos hR c m
    have hRP : R≤P := SinhNearPhaseCoefficients.radius_le_scale hR c m
    have hr : R/X∈Icc 0 (64*Real.pi) := by
      constructor
      · positivity
      · apply (div_le_iff₀ hX).mpr
        have hh := (div_le_iff₀ (by positivity : 0<64*Real.pi)).mp hTX
        nlinarith
    have hw := smooth_wave 1 (R/X) (SinhNearPhaseCoefficients.coefficients s R c m u)
    have hf : ContDiff ℝ ∞ (fun p : Chart=>AdmissibleShortSinhNearJointAmplitude.amplitude χ 0 0 T Δ Y₁ Y₂ X R (p,u)) :=
      (AdmissibleShortSinhNearJointAmplitude.smooth χ 0 0 hΔ hDT hY₁ hY₂ X R).comp
      (contDiff_id.prodMk (contDiff_const (c:=u)))
    have hh := FourierProfileCalculus.mul_jet_bound hw hf hB.le hA.le (by positivity : 0≤1+P) j p
      (fun i hi=>hb P (R/X) hP hr _ (SinhNearPhaseCoefficients.coefficient_bound hs hR c m hu) i (hi.trans hj) p hp)
      (fun i hi=>(ha χ T Δ Y₁ Y₂ X R hΔ hDT hY₁ hY₂ hX hR hTX i (hi.trans hj) p hp u).trans (by gcongr))
    change ‖iteratedFDeriv ℝ j (fun p=>(DyadicRescale.profile u:ℂ) •
      (wave 1 (R/X) (SinhNearPhaseCoefficients.coefficients s R c m u) p*
        AdmissibleShortSinhNearJointAmplitude.amplitude χ 0 0 T Δ Y₁ Y₂ X R (p,u))) p‖≤_
    rw [iteratedFDeriv_const_smul_apply' ((hw.mul hf).contDiffAt.of_le (by simp)),norm_smul,Complex.norm_real]
    have hprof : ‖DyadicRescale.profile u‖≤D := by simpa only [norm_iteratedFDeriv_zero] using hd u
    calc
      _ ≤ D*(2^j*B*A*(1+P)^j) := mul_le_mul hprof hh (norm_nonneg _) hD.le
      _ ≤ D*(2^N*B*A*(1+P)^j) := by gcongr;norm_num
      _ = _ := by ring
end DirichletWeylBound.AdmissibleShortSinhNearLogKernel
