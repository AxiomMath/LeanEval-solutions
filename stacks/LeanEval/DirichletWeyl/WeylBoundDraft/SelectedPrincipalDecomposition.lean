module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierCorePrincipalResidue
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierPrincipalContourShift
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedCoreFamily
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedLeftPrincipalFamily
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedPrincipalTailFamily

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedPrincipalDecomposition
open Complex Real PhysicalProfileDyadic HOctantPoisson
open AdmissibleShortHGaussianNormalized

def contourTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ : ℝ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : Signs) (k : Index 4) (σ c R B : ℝ) : ℂ :=
  CarrierPrincipalContourRemainder.term χ T Δ M v e k σ T
    (SelectedCarrierCoreParameters.inner AdmissibleShortRetainedHGeometry.upper)
    (SelectedCarrierCoreParameters.outer AdmissibleShortRetainedHGeometry.lower) c R B+
  CarrierPrincipalContourRemainder.term χ T Δ M v e k σ (-T)
    (SelectedCarrierCoreParameters.inner AdmissibleShortRetainedHGeometry.upper)
    (SelectedCarrierCoreParameters.outer AdmissibleShortRetainedHGeometry.lower) c R B

def contourSigned {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ θ : ℝ)
    (M K : ℕ) (σ c : ℝ) (R : DyadicTailSummation.Index → Index 4 → ℝ) (B : ℝ) : ℂ :=
  ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
    ∑k∈AdmissibleShortLargeURemainderFamily.selected q T θ K v e σ,contourTerm χ T Δ M v e k σ c (R v k) B

def contour {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ θ : ℝ)
    (M K : ℕ) (c : ℝ) (R : DyadicTailSummation.Index → Index 4 → ℝ) (B : ℝ) : ℂ :=
  contourSigned χ T Δ θ M K 1 c R B+contourSigned χ T Δ θ M K (-1) c R B

/-- The literal original full principal residue splits into the actual finite-y
left term, its actual finite-contour remainder, and both original upper-y tails. -/
theorem packet_eq {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (T Δ σ θ c R B : ℝ) (M K : ℕ) (v : DyadicTailSummation.Index) (e : Signs) (k : Index 4)
    (hT : 64*Real.pi≤T) (hΔ : 1≤Δ) (hDT : Δ^2≤T) (hσ : σ^2=1) (hθ : 0≤θ)
    (hk : k∈AdmissibleShortLargeURemainderFamily.selected q T θ K v e σ)
    (hc : 0<c) (hc2 : c<1/2) (hR : 0≤R) (hB : 0≤B) :
    SelectedCoreNonprincipal.principal χ T Δ M v e k σ c=
      SelectedLeftPrincipalCore.term χ T Δ M v e k σ c B+contourTerm χ T Δ M v e k σ c R B+
      (SelectedPrincipalTail.term χ T Δ M v e k σ T
        (SelectedCarrierCoreParameters.inner AdmissibleShortRetainedHGeometry.upper)
        (SelectedCarrierCoreParameters.outer AdmissibleShortRetainedHGeometry.lower) c B+
      SelectedPrincipalTail.term χ T Δ M v e k σ (-T)
        (SelectedCarrierCoreParameters.inner AdmissibleShortRetainedHGeometry.upper)
        (SelectedCarrierCoreParameters.outer AdmissibleShortRetainedHGeometry.lower) c B) := by
  let d := SelectedCarrierCoreParameters.inner AdmissibleShortRetainedHGeometry.upper
  let D := SelectedCarrierCoreParameters.outer AdmissibleShortRetainedHGeometry.lower
  obtain ⟨hd,_,_,_,_,hdD⟩ := SelectedCarrierCoreParameters.geometry
    AdmissibleShortRetainedHGeometry.lower_pos AdmissibleShortRetainedHGeometry.upper_pos
  have hk' := (Finset.mem_filter.mp hk).1
  have hU := (Finset.mem_filter.mp hk).2
  have hT0 : 0<T := lt_of_lt_of_le (by positivity) hT
  have hfin (b : ℝ) (hbt : |b|=T) :
      CarrierCorePrincipalTruncation.finite χ T Δ M v e k σ b d D c (B*(T^2/center q v.2 (scales k)))=
      CarrierRetainedFLeftPrincipal.term χ T Δ M v e k σ b d D c B+
        CarrierPrincipalContourRemainder.term χ T Δ M v e k σ b d D c R B :=
    CarrierPrincipalContourShift.right_eq_left_add hc hc2 hd hdD hq χ hχ T Δ σ b θ M K v e k
      hT hΔ hDT hσ hbt hk' hθ hU R B hR hB
  rw [CarrierCorePrincipalResidue.selected_eq hq χ hχ T Δ σ c M K v e k hT hΔ hDT hσ hk' hc hc2,
    CarrierCorePrincipalPair.split hd hdD hq χ hχ T Δ σ θ c (B*(T^2/center q v.2 (scales k))) M K v e k
      hT hΔ hDT hσ hk' hθ hU hc,
    hfin T (abs_of_pos hT0),hfin (-T) (by rw [abs_neg,abs_of_pos hT0])]
  change _=(CarrierRetainedFLeftPrincipal.term χ T Δ M v e k σ T d D c B+
    CarrierRetainedFLeftPrincipal.term χ T Δ M v e k σ (-T) d D c B)+
    (CarrierPrincipalContourRemainder.term χ T Δ M v e k σ T d D c R B+
      CarrierPrincipalContourRemainder.term χ T Δ M v e k σ (-T) d D c R B)+_
  unfold SelectedPrincipalTail.term
  ring

/-- Exact equality on the original signed finite family, without any norm assumptions. -/
theorem signed_eq {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (T Δ θ σ c : ℝ) (R : DyadicTailSummation.Index → Index 4 → ℝ) (B : ℝ) (M K : ℕ)
    (hT : 64*Real.pi≤T) (hΔ : 1≤Δ) (hDT : Δ^2≤T) (hσ : σ^2=1) (hθ : 0≤θ)
    (hc : 0<c) (hc2 : c<1/2) (hR : ∀v k,0≤R v k) (hB : 0≤B) :
    SelectedCoreFamily.signedPrincipal χ T Δ θ M K σ c=
      SelectedLeftPrincipalFamily.signed χ T Δ θ M K σ c B+contourSigned χ T Δ θ M K σ c R B+
      SelectedPrincipalTailFamily.signed χ T Δ θ M K σ
        (SelectedCarrierCoreParameters.inner AdmissibleShortRetainedHGeometry.upper)
        (SelectedCarrierCoreParameters.outer AdmissibleShortRetainedHGeometry.lower) c B := by
  unfold SelectedCoreFamily.signedPrincipal SelectedLeftPrincipalFamily.signed contourSigned SelectedPrincipalTailFamily.signed
  simp only [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro k hk
  exact packet_eq hq χ hχ T Δ σ θ c (R v k) B M K v e k hT hΔ hDT hσ hθ hk hc hc2 (hR v k) hB

/-- Every original sign and carrier is retained in the full principal decomposition. -/
theorem value_eq {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (T Δ θ c : ℝ) (R : DyadicTailSummation.Index → Index 4 → ℝ) (B : ℝ) (M K : ℕ)
    (hT : 64*Real.pi≤T) (hΔ : 1≤Δ) (hDT : Δ^2≤T) (hθ : 0≤θ)
    (hc : 0<c) (hc2 : c<1/2) (hR : ∀v k,0≤R v k) (hB : 0≤B) :
    SelectedCoreFamily.principal χ T Δ θ M K c=
      SelectedLeftPrincipalFamily.value χ T Δ θ M K c B+contour χ T Δ θ M K c R B+
      SelectedPrincipalTailFamily.value χ T Δ θ M K
        (SelectedCarrierCoreParameters.inner AdmissibleShortRetainedHGeometry.upper)
        (SelectedCarrierCoreParameters.outer AdmissibleShortRetainedHGeometry.lower) c B := by
  unfold SelectedCoreFamily.principal SelectedLeftPrincipalFamily.value contour SelectedPrincipalTailFamily.value
  rw [signed_eq hq χ hχ T Δ θ 1 c R B M K hT hΔ hDT (by norm_num) hθ hc hc2 hR hB,
    signed_eq hq χ hχ T Δ θ (-1) c R B M K hT hΔ hDT (by norm_num) hθ hc hc2 hR hB]
  ring

end DirichletWeylBound.SelectedPrincipalDecomposition
