module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhBroadPacketCount
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhHDyadicDual
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortMinusResonance

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.SinhBroadShellSelection
open ProductMellin PhysicalProfileDyadic HOctantPoisson

def selected (q : ℕ)(T : ℝ)(M K : ℕ)(v : DyadicTailSummation.Index) : Finset (Index 4) :=
  (AdmissibleShortMinusResonance.middle q T K v).filter
    (fun k=>k∈BroadPhysicalPacketCount.relevant (AdmissibleShortHFullFamily.cutoffs q T M) K)

lemma center_eq (q : ℕ)(v : DyadicTailSummation.Index)(k : Index 4) :
    AdmissibleShortHGaussianNormalized.center q v.2 (scales k)=AdmissibleShortPhysicalBranches.physicalX q v k := by
  simp only [AdmissibleShortHGaussianNormalized.center,AdmissibleShortHGaussianGeometry.height,
    AdmissibleShortHGaussianNormalized.base,TriplePhaseStationaryDyadic.heightScale,
    AdmissibleShortPhysicalBranches.physicalX,AdmissibleShortPhysicalBranches.numerator,
    AdmissibleShortPhysicalBranches.modulus,NormalizedMinusEstimate.volumeScale,Fin.prod_univ_three]

lemma profile_zero {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ R r σ : ℝ)(M K : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs){k : Index 4}(hk : k∈packets 4 K)
    (hn : k∉BroadPhysicalPacketCount.relevant (AdmissibleShortHFullFamily.cutoffs q T M) K) :
    AdmissibleShortSinhHProfile.profile χ T Δ R r M v e k σ=0 := by
  funext x
  simp only [AdmissibleShortSinhHProfile.profile,BroadPhysicalPacketCount.weight_zero_of_notMem hk hn,
    Complex.ofReal_zero,mul_zero,zero_mul,Pi.zero_apply]

lemma term_zero {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(w : (ZMod q)ˣ)(T Δ σ R ε : ℝ)(M K : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs){k : Index 4}(hk : k∈packets 4 K)
    (hn : k∉BroadPhysicalPacketCount.relevant (AdmissibleShortHFullFamily.cutoffs q T M) K)(n : ℕ) :
    SinhHDyadicDual.term χ w T Δ σ R ε M v e k n=0 := by
  simp only [SinhHDyadicDual.term,profile_zero χ T Δ R (SinhDyadicMass.radius n) σ M K v e hk hn,
    AnisotropicProfileError.error,verticalSpectrum,ProductMellin.mellin,Pi.zero_apply,mul_zero,integral_zero,zero_mul]

lemma sum_selected {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(w : (ZMod q)ˣ)
    (T Δ σ R ε : ℝ)(M K N : ℕ)(v : DyadicTailSummation.Index)(e : Signs) :
    (∑k∈selected q T M K v,∑n∈Finset.range N,SinhHDyadicDual.term χ w T Δ σ R ε M v e k n)=
      ∑k∈AdmissibleShortMinusResonance.middle q T K v,∑n∈Finset.range N,SinhHDyadicDual.term χ w T Δ σ R ε M v e k n := by
  apply Finset.sum_subset (Finset.filter_subset ..)
  intro k hk hn
  have hnot : k∉BroadPhysicalPacketCount.relevant (AdmissibleShortHFullFamily.cutoffs q T M) K := by
    intro h
    exact hn (Finset.mem_filter.mpr ⟨hk,h⟩)
  exact Finset.sum_eq_zero (fun n _=>term_zero χ w T Δ σ R ε M K v e (Finset.mem_filter.mp hk).1 hnot n)

end DirichletWeylBound.SinhBroadShellSelection
