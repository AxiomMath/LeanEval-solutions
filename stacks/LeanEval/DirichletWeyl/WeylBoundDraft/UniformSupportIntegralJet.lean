module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactIntegralJet

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Set MeasureTheory Filter
open scoped ContDiff Topology
namespace DirichletWeylBound.UniformSupportIntegralJet

/-- A fixed compact integration support suffices for exact differentiation of every parameter jet;
no global compactness or global derivative bound in the parameter is required. -/
theorem jet_eq {H A : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H] [HasContDiffBump H]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    (μ : Measure A) [IsFiniteMeasureOnCompacts μ]
    {F : H×A→ℂ} (hF : ContDiff ℝ ∞ F) {L : Set A} (hL : IsCompact L)
    (hzero : ∀y x,x∉L → F (y,x)=0) (N : ℕ) (y : H) :
    iteratedFDeriv ℝ N (fun z=>∫x,F (z,x) ∂μ) y=
      ∫x,iteratedFDeriv ℝ N (fun z=>F (z,x)) y ∂μ := by
  let ψ : ContDiffBump y := ⟨1,2,by norm_num,by norm_num⟩
  let G : H×A→ℂ := fun p=>(ψ p.1:ℂ)*F p
  have hG : ContDiff ℝ ∞ G :=
    (Complex.ofRealCLM.contDiff.comp (ψ.contDiff.comp contDiff_fst)).mul hF
  have hzeroG (p : H×A)(hp : p∉tsupport ψ×ˢL) : G p=0 := by
    by_cases hy : p.1∈tsupport ψ
    · simp only [G,hzero p.1 p.2 (fun hx=>hp ⟨hy,hx⟩),mul_zero]
    · simp only [G,image_eq_zero_of_notMem_tsupport hy,Complex.ofReal_zero,zero_mul]
  have hnear : (fun z=>∫x,G (z,x) ∂μ)=ᶠ[𝓝 y] (fun z=>∫x,F (z,x) ∂μ) := by
    filter_upwards [ψ.eventuallyEq_one] with z hz
    simp only [G,hz,Pi.one_apply,Complex.ofReal_one,one_mul]
  rw [←(hnear.iteratedFDeriv ℝ N).self_of_nhds,CompactIntegralJet.jet_eq μ hG ψ.hasCompactSupport hL hzeroG N y]
  congr 1
  funext x
  have hx : (fun z=>G (z,x))=ᶠ[𝓝 y] (fun z=>F (z,x)) := by
    filter_upwards [ψ.eventuallyEq_one] with z hz
    simp only [G,hz,Pi.one_apply,Complex.ofReal_one,one_mul]
  exact (hx.iteratedFDeriv ℝ N).self_of_nhds

end DirichletWeylBound.UniformSupportIntegralJet
