module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierRetainedFLeftPrincipal
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedLeftPrincipalLoss
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedCarrierCoreParameters
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortLargeURemainderFamily

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedLeftPrincipalCore
open Complex Real PhysicalProfileDyadic AdmissibleShortHGaussianNormalized

/-- The actual fixed selected-core carrier, integrated on the left line only over |y|<=B U. -/
def carrier {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ : ℝ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : HOctantPoisson.Signs) (k : Index 4) (σ b c B : ℝ) : ℂ :=
  CarrierRetainedFLeftPrincipal.term χ T Δ M v e k σ b
    (SelectedCarrierCoreParameters.inner AdmissibleShortRetainedHGeometry.upper)
    (SelectedCarrierCoreParameters.outer AdmissibleShortRetainedHGeometry.lower) c B

/-- Both original Gaussian carriers have the plus combination dictated by the exact
H-core Mellin identity. This finite-y left term is not the full principal residue. -/
def term {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ : ℝ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : HOctantPoisson.Signs) (k : Index 4) (σ c B : ℝ) : ℂ :=
  carrier χ T Δ M v e k σ T c B+carrier χ T Δ M v e k σ (-T) c B

/-- Actual fixed-core truncated-y left term with exact conductor saving. All original
amplitudes, physical scales, character and carrier signs are retained. -/
theorem exists_bound (η B : ℝ) (hη : 0<η) (hη2 : η<1/2) (hB : 1≤B) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀(T Δ σ θ : ℝ) (M K : ℕ) (v : DyadicTailSummation.Index)
        (e : HOctantPoisson.Signs) (k : Index 4),
      64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 → 0≤θ →
      v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T) →
      k∈AdmissibleShortLargeURemainderFamily.selected q T θ K v e σ →
      ‖term χ T Δ M v e k σ (1/2-η) B‖≤
        C*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ^10*T*((q:ℝ)*T)^(21*η)/(q:ℝ) := by
  obtain ⟨hd,_,_,_,_,hdD⟩ := SelectedCarrierCoreParameters.geometry
    AdmissibleShortRetainedHGeometry.lower_pos AdmissibleShortRetainedHGeometry.upper_pos
  obtain ⟨C,hC,hb⟩ := CarrierRetainedFLeftPrincipal.exists_bound (1/2-η) η B
    (by linarith) (by linarith) hη (by linarith) hB hd hdD
  obtain ⟨D,hD,hs⟩ := SelectedLeftPrincipalLoss.exists_bound η hη.le
  refine ⟨2*C*D,by positivity,?_⟩
  intro q _ hq χ hχ T Δ σ θ M K v e k hT hΔ hDT hσ hθ hv hk
  have hT0 : 0<T := lt_of_lt_of_le (by positivity) hT
  have hk' := (Finset.mem_filter.mp hk).1
  have hU := (Finset.mem_filter.mp hk).2
  have hscalar := hs q χ T Δ σ K v e k hT (by linarith) hσ hv hk'
  have hcarrier (b : ℝ) (hbt : |b|=T) :
      ‖carrier χ T Δ M v e k σ b (1/2-η) B‖≤
        C*D*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ^10*T*((q:ℝ)*T)^(21*η)/(q:ℝ) := by
    have hh := hb hq χ hχ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk' hθ hU
    rw [show 1-(1/2-η)=1/2+η by ring,show (1/2-η)+η=1/2 by ring] at hh
    calc
      _ ≤ C*(‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (scales k)‖*Δ^9*
          (center q v.2 (scales k))^(-3/2:ℝ)/T*(∏i,scales k i^(1/2+η))*
          (q:ℝ)^(1/2:ℝ)*(T^2/center q v.2 (scales k))^(1+η)) := by
        simpa only [carrier,mul_assoc,mul_div_assoc] using hh
      _ ≤ C*(D*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ^10*T*((q:ℝ)*T)^(21*η)/(q:ℝ)) :=
        mul_le_mul_of_nonneg_left hscalar hC.le
      _ = _ := by ring
  unfold term
  exact ((norm_add_le _ _).trans (add_le_add
    (hcarrier T (abs_of_pos hT0))
    (hcarrier (-T) (by rw [abs_neg,abs_of_pos hT0])))).trans_eq (by ring)

end DirichletWeylBound.SelectedLeftPrincipalCore
