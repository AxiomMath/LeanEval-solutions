module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspCriticalGrowth
public import LeanEval.DirichletWeyl.WeylBoundDraft.StripDecayResidue
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspPacketInteriorTransport

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspCriticalTransport
open Complex MeasureTheory Filter Set Topology VerticalContour AllCuspLogPackets AllCuspComplexLogPackets
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma differentiableOn_patched (i j : SingularCusp χ) (g h : Test) :
    DifferentiableOn ℂ (AllCuspPatchedKernel.patched χ i j g h)
      {z | z.re∈uIcc (1/2:ℝ) (3/4)} := by
  intro z hz
  rw [uIcc_of_le (by norm_num)] at hz
  exact (AllCuspPatchedKernel.analyticAt_patched χ i j g h hz.1 (by
    intro he
    norm_num [he] at hz)).differentiableAt.differentiableWithinAt

lemma exists_majorant (i j : SingularCusp χ) (g h : Test) : ∃ C : ℝ, 0<C ∧
    ∀ σ∈uIcc (1/2:ℝ) (3/4), ∀ t : ℝ,
      ‖AllCuspPatchedKernel.patched χ i j g h ((σ:ℂ)+(t:ℂ)*I)‖≤C/(1+|t|)^2 := by
  obtain ⟨C,hC,hc⟩ := AllCuspCriticalGrowth.exists_decay χ i j g h 2
  refine ⟨C,hC,?_⟩
  intro σ hσ t
  rw [uIcc_of_le (by norm_num)] at hσ
  apply (le_div_iff₀ (by positivity : (0:ℝ)<(1+|t|)^2)).mpr
  simpa only [mul_comm] using hc σ t hσ.1 hσ.2

lemma integrable_line (i j : SingularCusp χ) (g h : Test) {σ : ℝ}
    (hσ : 1/2≤σ) (hσ1 : σ≤3/4) :
    Integrable (fun t : ℝ=>AllCuspMeromorphicPacket.kernel χ i j g h ((σ:ℂ)+I*(t:ℂ))) := by
  obtain ⟨C,hC,hc⟩ := exists_majorant χ i j g h
  have hmem : σ∈uIcc (1/2:ℝ) (3/4) := by rw [uIcc_of_le (by norm_num)]; exact ⟨hσ,hσ1⟩
  have hf : Continuous (fun t : ℝ=>AllCuspPatchedKernel.patched χ i j g h ((σ:ℂ)+I*(t:ℂ))) := by
    apply (differentiableOn_patched χ i j g h).continuousOn.comp_continuous (by fun_prop)
    intro t
    simpa using hmem
  have hp : Integrable (fun t : ℝ=>AllCuspPatchedKernel.patched χ i j g h ((σ:ℂ)+I*(t:ℂ))) :=
    (StripDecayResidue.integrable_majorant C).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall
      (fun t=>by simpa only [mul_comm] using hc σ hmem t))
  exact hp.congr (AllCuspPatchedKernel.line_ae χ i j g h σ)

/-- The actual kernel reaches the critical line; its removable threshold contributes no residue. -/
lemma integral_shift (i j : SingularCusp χ) (g h : Test) :
    (∫ t : ℝ,AllCuspMeromorphicPacket.kernel χ i j g h ((3/4:ℂ)+I*(t:ℂ)))=
      ∫ t : ℝ,AllCuspMeromorphicPacket.kernel χ i j g h ((1/2:ℂ)+I*(t:ℂ)) := by
  obtain ⟨C,hC,hc⟩ := exists_majorant χ i j g h
  have he := vertical_integral_eq_of_majorant (AllCuspPatchedKernel.patched χ i j g h) (1/2) (3/4)
    (differentiableOn_patched χ i j g h) (fun t=>C/(1+|t|)^2)
    (StripDecayResidue.integrable_majorant C) hc
    (StripDecayResidue.tendsto_majorant C tendsto_abs_atTop_atTop)
    (StripDecayResidue.tendsto_majorant C tendsto_abs_atBot_atTop)
  simp only [verticalIntegral,mul_comm _ (I:ℂ)] at he
  rw [AllCuspPatchedKernel.integral_line_eq χ i j g h (1/2),
    AllCuspPatchedKernel.integral_line_eq χ i j g h (3/4)] at he
  simpa only [ofReal_div,ofReal_one,ofReal_ofNat] using he.symm

/-- Full actual transport retains precisely the genuine residue at one. -/
lemma full_integral_shift (i j : SingularCusp χ) (g h : Test) :
    (∫ t : ℝ,AllCuspMeromorphicPacket.kernel χ i j g h ((5/4:ℂ)+I*(t:ℂ)))-
      (∫ t : ℝ,AllCuspMeromorphicPacket.kernel χ i j g h ((1/2:ℂ)+I*(t:ℂ)))=
      (2*Real.pi:ℂ)*AllCuspPacketPrincipalParts.residueCoefficient χ i j g h 1 := by
  rw [←integral_shift χ i j g h]
  exact AllCuspPacketInteriorTransport.integral_shift χ i j g h

end DirichletWeylBound.AllCuspCriticalTransport
