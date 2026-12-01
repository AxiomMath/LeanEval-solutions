module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedCoreLossBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierRetainedCoreResidues
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortActualBranchDecomposition

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedCoreNonprincipal
open Complex Real PhysicalProfileDyadic AdmissibleShortHGaussianNormalized

/-- The full principal residue contribution of the literal selected original core. -/
def principal {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ : ℝ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : HOctantPoisson.Signs) (k : Index 4) (σ c : ℝ) : ℂ :=
  ((2*Real.pi:ℝ)^4:ℂ)⁻¹*PrincipalResidueBound.residueSum χ
    (AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ
      (AdmissibleShortRetainedHCore.core
        (SelectedCarrierCoreParameters.inner AdmissibleShortRetainedHGeometry.upper)
        (SelectedCarrierCoreParameters.outer AdmissibleShortRetainedHGeometry.lower)
        (AdmissibleShortRetainedHRemainderMatch.radius q T v k))) c

/-- Actual core arithmetic series minus its explicit principal contribution. -/
def term {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ : ℝ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : HOctantPoisson.Signs) (k : Index 4) (σ c : ℝ) : ℂ :=
  AdmissibleShortActualBranchDecomposition.coreSeries χ T Δ M v e k σ-principal χ T Δ M v e k σ c

/-- The actual selected large-U nonprincipal core satisfies the sharp conductor-normalized
packet bound; all principal terms remain explicitly subtracted. -/
theorem exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (η : ℝ) (hη : 0<η) (hη1 : η≤1) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀(T Δ σ θ : ℝ) (M K : ℕ) (v : DyadicTailSummation.Index) (e : HOctantPoisson.Signs) (k : Index 4),
      64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 → 0≤θ →
      v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T) →
      k∈AdmissibleShortLargeURemainderFamily.selected q T θ K v e σ →
      ∀c : ℝ,0<c → c<1/2 →
      ‖term χ T Δ M v e k σ c‖≤
        C*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ^10*T*((q:ℝ)*T)^(21*η) := by
  obtain ⟨hd,_,_,_,_,hdD⟩ := SelectedCarrierCoreParameters.geometry
    AdmissibleShortRetainedHGeometry.lower_pos AdmissibleShortRetainedHGeometry.upper_pos
  obtain ⟨C,hC,hb⟩ := CarrierRetainedCoreResidues.exists_bound hA hprime (1/2+η) η
    (by linarith) hη hη1 (fun _=>1/2+η) (fun _=>le_rfl) hd hdD
  obtain ⟨D,hD,hscalar⟩ := SelectedCoreLossBound.exists_bound η hη.le
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro q _ hq χ hχ T Δ σ θ M K v e k hT hΔ hDT hσ hθ hv hk c hc hc1
  have hk' := (Finset.mem_filter.mp hk).1
  have hU := (Finset.mem_filter.mp hk).2
  have hb' := hb hq χ hχ T Δ σ θ M K v e k hT hΔ hDT hσ hk' hθ hU c hc hc1
  have hs := hscalar q χ T Δ σ K v e k hT (by linarith) hσ hv hk'
  calc
    ‖term χ T Δ M v e k σ c‖≤C*(
      ‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (scales k)‖*Δ^9*
        (center q v.2 (scales k))^(-3/2:ℝ)/T*(∏i,scales k i^(1/2+η))*
        (q:ℝ)^(3/2+η)*(T^2/center q v.2 (scales k))^(1+η)) := by
      simpa only [term,principal,AdmissibleShortActualBranchDecomposition.coreSeries,
        AdmissibleShortRetainedHRemainderMatch.radius,mul_assoc,mul_div_assoc] using hb'
    _ ≤ C*(D*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ^10*T*((q:ℝ)*T)^(21*η)) :=
      mul_le_mul_of_nonneg_left hs hC.le
    _ = _ := by ring

end DirichletWeylBound.SelectedCoreNonprincipal
