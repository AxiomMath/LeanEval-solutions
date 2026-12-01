module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhHSpectrum
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellPhysicalSpectrum
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactLogSpectrumIntegrable
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalResidueBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalResidueAmbient
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalRightLinearity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.AdmissibleShortSinhPrincipalResidue
open ProductMellin HOctantPoisson DyadicRescale AdmissibleShortHGaussianNormalized
open AdmissibleShortSinhHChart AdmissibleShortSinhHProfile AdmissibleShortSinhHSpectrum

/-- The literal principal functional of the original MINUS retained shell, at unchanged R. -/
def principal {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ R r : ℝ)(M : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs)(k : PhysicalProfileDyadic.Index 4)(σ c : ℝ) : ℂ :=
  AnisotropicPrincipalProfile.error χ (verticalSpectrum (profile χ T Δ R r M v e k σ)
    (fun _=>1+c)) (fun _=>1+c)

/-- Every residue stratum, including the empty and full subsets, is retained exactly. -/
theorem residue_eq {q : ℕ}[NeZero q](hq : q.IsCubeFree')(χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    {T Δ σ r R c : ℝ}(hΔ : 1≤Δ)(hDT : Δ≤T)(hσ : σ^2=1)(hr : 0<r)(hR : 0<R)
    (hc : 0<c)(hc2 : c<1/2)(M : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(k : PhysicalProfileDyadic.Index 4) :
    ((2*Real.pi:ℝ)^4:ℂ)⁻¹*PrincipalResidueBound.residueSum χ
      (profile χ T Δ R r M v e k σ) c=principal χ T Δ R r M v e k σ c := by
  unfold PrincipalResidueBound.residueSum
  rw [←PrincipalResidueAmbient.principal_full_expansion hq χ hχ
    (smooth χ hΔ hDT hσ hr hR M v e k)
    (fun i=>div_pos (PhysicalProfileDyadic.scales_pos k i) (by norm_num))
    (support χ T Δ R r M v e k σ) hc hc2]
  rfl

/-- Original physical one-carrier shell spectra are integrable before principal multiplication. -/
lemma carrier_integrable {q : ℕ}(χ : DirichletCharacter ℂ q){T Δ r b : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hr : 0<r)(hb : |b|≤T)(R : ℝ)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : PhysicalProfileDyadic.Index 4)(σ : ℝ)(ρ : Fin 4→ℝ) :
    Integrable (fun t : Space 4=>MellinScaling.factor (PhysicalProfileDyadic.scales k) (verticalLine ρ t)*
      CompactLogMellin.transform (carrier χ T Δ R r b M v e k σ) (verticalLine ρ t)) :=
  CompactLogSpectrumIntegrable.physical _ (PhysicalProfileDyadic.scales_pos k)
    (carrier_smooth χ hΔ hDT hr hb R M v e k σ) (carrier_compact χ T Δ R r b M v e k σ) ρ

/-- Exact original two-carrier principal decomposition with the entire original
arithmetic/physical amplitude, including Delta*T/pi and sqrt(volumeScale). -/
theorem pair_eq {q : ℕ}[NeZero q](hq : q.IsCubeFree')(χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    {T Δ σ r R c : ℝ}(hΔ : 1≤Δ)(hDT : Δ≤T)(hσ : σ^2=1)(hr : 0<r)(hR : 0<R)(hc : 0<c)
    (M : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(k : PhysicalProfileDyadic.Index 4) :
    principal χ T Δ R r M v e k σ c=
      amplitude χ T Δ v (PhysicalProfileDyadic.scales k)*
        (AnisotropicPrincipalProfile.error χ
          (SinhShellPhysicalSpectrum.spectrum BroadUniformLogProfile.family (AdmissibleShortHFullFamily.cutoffs q T M,k)
            (PhysicalProfileDyadic.scales k) (fun _=>1+c) χ 0 0 0 σ (-1) T Δ T (firstScale q v.2)
            (secondScale q ((v.1+1:ℕ):ℝ) v.2) (Real.log (center q v.2 (PhysicalProfileDyadic.scales k)*r))
            r R (phaseScale q v.2 e (PhysicalProfileDyadic.scales k) σ)
            (shellParameters σ v.2 e (PhysicalProfileDyadic.scales k) r)) (fun _=>1+c)+
         AnisotropicPrincipalProfile.error χ
          (SinhShellPhysicalSpectrum.spectrum BroadUniformLogProfile.family (AdmissibleShortHFullFamily.cutoffs q T M,k)
            (PhysicalProfileDyadic.scales k) (fun _=>1+c) χ 0 0 0 σ (-1) T Δ (-T) (firstScale q v.2)
            (secondScale q ((v.1+1:ℕ):ℝ) v.2) (Real.log (center q v.2 (PhysicalProfileDyadic.scales k)*r))
            r R (phaseScale q v.2 e (PhysicalProfileDyadic.scales k) σ)
            (shellParameters σ v.2 e (PhysicalProfileDyadic.scales k) r)) (fun _=>1+c)) := by
  have hT : 0<T := by linarith only [hΔ,hDT]
  let L := PhysicalProfileDyadic.scales k
  let S := fun b t=>MellinScaling.factor L (verticalLine (fun _=>1+c) t)*
    CompactLogMellin.transform (carrier χ T Δ R r b M v e k σ) (verticalLine (fun _=>1+c) t)
  have hi (b : ℝ)(hb : |b|≤T) : Integrable (fun t : Space 4=>S b t*DualAllPrimes.principal χ (verticalLine (fun _=>1+c) t)) :=
    PrincipalRightLinearity.integrable hq χ hχ hc _ (carrier_integrable χ hΔ hDT hr hb R M v e k σ _)
  have hp := hi T (by rw [abs_of_pos hT])
  have hm := hi (-T) (by rw [abs_neg,abs_of_pos hT])
  have he (t : Space 4) : verticalSpectrum (profile χ T Δ R r M v e k σ) (fun _=>1+c) t*
      DualAllPrimes.principal χ (verticalLine (fun _=>1+c) t)=
      amplitude χ T Δ v L*(S T t*DualAllPrimes.principal χ (verticalLine (fun _=>1+c) t)+
        S (-T) t*DualAllPrimes.principal χ (verticalLine (fun _=>1+c) t)) := by
    rw [spectrum_eq χ hΔ hDT hσ hr hR M v e k]
    dsimp only [S,L]
    ring
  change AnisotropicPrincipalProfile.error χ _ _=amplitude χ T Δ v L*
    (AnisotropicPrincipalProfile.error χ (S T) _+AnisotropicPrincipalProfile.error χ (S (-T)) _)
  unfold AnisotropicPrincipalProfile.error
  simp_rw [he]
  rw [integral_const_mul,integral_add hp hm]
  ring

end DirichletWeylBound.AdmissibleShortSinhPrincipalResidue
