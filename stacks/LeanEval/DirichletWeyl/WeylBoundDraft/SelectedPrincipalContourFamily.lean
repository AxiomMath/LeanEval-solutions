module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedPrincipalContourNormalization
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedPrincipalDecomposition
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedCorePacketCount
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortOuterMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedPrincipalContourFamily
open Complex Real PhysicalProfileDyadic HOctantPoisson

/-- The actual radius retains both packet indices and is independent of either sign. -/
def radius (q : ℕ) (T τ : ℝ) (v : DyadicTailSummation.Index) (k : Index 4) : ℝ :=
  PrincipalContourRadius.radius τ (T^2/AdmissibleShortHGaussianNormalized.center q v.2 (scales k))

lemma radius_nonneg (q : ℕ) (T τ : ℝ) (v : DyadicTailSummation.Index) (k : Index 4) :
    0≤radius q T τ v k := PrincipalContourRadius.nonneg ..

/-- Arbitrary saving survives the original physical packet count and harmonic
outer sum, uniformly in both free truncation indices M and K. -/
theorem exists_signed_bound (c B θ E : ℝ) (hc : 0<c) (hc2 : c<1/2) (hB : 0≤B) (hθ : 0<θ) :
    ∃τ : ℝ,0<τ ∧ ∃C : ℝ,0<C ∧
    ∀(q : ℕ) [NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀(T Δ σ : ℝ)(M K : ℕ),64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 → Δ≤T^(θ/2) →
    ‖SelectedPrincipalDecomposition.contourSigned χ T Δ θ M K σ c (radius q T τ) B‖≤C*((q:ℝ)*T)^(-E) := by
  let d := SelectedCarrierCoreParameters.inner AdmissibleShortRetainedHGeometry.upper
  let D := SelectedCarrierCoreParameters.outer AdmissibleShortRetainedHGeometry.lower
  obtain ⟨hd,_,_,_,_,hdD⟩ := SelectedCarrierCoreParameters.geometry
    AdmissibleShortRetainedHGeometry.lower_pos AdmissibleShortRetainedHGeometry.upper_pos
  obtain ⟨τ,hτ,C,hC,hp⟩ := SelectedPrincipalContourNormalization.exists_bound hd hdD c B θ (E+2) hc hc2 (by simpa using hB) hθ
  obtain ⟨Dk,hDk,hcount⟩ := SelectedCorePacketCount.exists_bound 1 (by norm_num)
  obtain ⟨J,hJ,houter⟩ := AdmissibleShortOuterMass.exists_weighted_bound 1 (by norm_num)
  refine ⟨τ,hτ,16*C*Dk*J,by positivity,?_⟩
  intro q iq hq χ hχ T Δ σ M K hT hΔ hDT hσ hwidth
  classical
  let Q : ℝ := (q:ℝ)*T
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hQ2 : 2≤Q := by dsimp [Q];nlinarith [Real.pi_gt_three]
  have hQ0 : 0<Q := by linarith
  have hT0 : 0<T := lt_of_lt_of_le (by positivity) hT
  have hcard (v : DyadicTailSummation.Index) (hv : v∈AdmissibleShortDyadicWindow.good Q) (e : Signs) :
      ((AdmissibleShortLargeURemainderFamily.selected q T θ K v e σ).card:ℝ)≤Dk*Q := by
    have hs : (AdmissibleShortLargeURemainderFamily.selected q T θ K v e σ).card≤
      (AdmissibleShortRetainedHSelection.selected q T K v e σ).card := Finset.card_le_card (Finset.filter_subset ..)
    have hh := hcount q T σ K v e hT hσ hv
    rw [Real.rpow_one] at hh
    exact (by exact_mod_cast hs : ((AdmissibleShortLargeURemainderFamily.selected q T θ K v e σ).card:ℝ)≤
      ((AdmissibleShortRetainedHSelection.selected q T K v e σ).card:ℝ)).trans hh
  have hpacket (v : DyadicTailSummation.Index) (hv : v∈AdmissibleShortDyadicWindow.good Q) (e : Signs)
      (k : Index 4) (hk : k∈AdmissibleShortLargeURemainderFamily.selected q T θ K v e σ) :
      ‖CarrierPrincipalContourRemainder.term χ T Δ M v e k σ T d D c (radius q T τ v k) B+
        CarrierPrincipalContourRemainder.term χ T Δ M v e k σ (-T) d D c (radius q T τ v k) B‖≤
      2*C*‖AdmissibleShortHFullFamily.coefficient q v‖*Q^(-(E+2)) := by
    have hk' := (Finset.mem_filter.mp hk).1
    have hU := (Finset.mem_filter.mp hk).2
    exact ((norm_add_le _ _).trans (add_le_add
      (hp q hq χ hχ T Δ σ T M K v e k hT hΔ hDT hσ (abs_of_pos hT0) hwidth hv hk' hU)
      (hp q hq χ hχ T Δ σ (-T) M K v e k hT hΔ hDT hσ (by rw [abs_neg,abs_of_pos hT0]) hwidth hv hk' hU))).trans_eq (by dsimp [Q];ring)
  have houter' := houter q Q hQ2
  rw [Real.rpow_one] at houter'
  have hpowers : Q*Q*Q^(-(E+2))=Q^(-E) := by
    calc
      _ = Q^(2:ℝ)*Q^(-(E+2)) := by rw [Real.rpow_two];ring
      _ = Q^(2+(-(E+2))) := (Real.rpow_add hQ0 _ _).symm
      _ = _ := by congr 1;ring
  unfold SelectedPrincipalDecomposition.contourSigned SelectedPrincipalDecomposition.contourTerm
  calc
    _ ≤ ∑v∈AdmissibleShortDyadicWindow.good Q,∑e : Signs,
        ∑k∈AdmissibleShortLargeURemainderFamily.selected q T θ K v e σ,
          ‖CarrierPrincipalContourRemainder.term χ T Δ M v e k σ T d D c (radius q T τ v k) B+
            CarrierPrincipalContourRemainder.term χ T Δ M v e k σ (-T) d D c (radius q T τ v k) B‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun v _=>(norm_sum_le _ _).trans (Finset.sum_le_sum (fun e _=>norm_sum_le _ _))))
    _ ≤ ∑v∈AdmissibleShortDyadicWindow.good Q,∑_e : Signs,
        (Dk*Q)*(2*C*‖AdmissibleShortHFullFamily.coefficient q v‖*Q^(-(E+2))) := by
      apply Finset.sum_le_sum
      intro v hv
      apply Finset.sum_le_sum
      intro e _
      calc
        _ ≤ ∑_k∈AdmissibleShortLargeURemainderFamily.selected q T θ K v e σ,
            2*C*‖AdmissibleShortHFullFamily.coefficient q v‖*Q^(-(E+2)) := Finset.sum_le_sum (hpacket v hv e)
        _ = ((AdmissibleShortLargeURemainderFamily.selected q T θ K v e σ).card:ℝ)*
            (2*C*‖AdmissibleShortHFullFamily.coefficient q v‖*Q^(-(E+2))) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (hcard v hv e) (by positivity)
    _ = (16*C*Dk*Q*Q^(-(E+2)))*(∑v∈AdmissibleShortDyadicWindow.good Q,‖AdmissibleShortHFullFamily.coefficient q v‖) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      norm_num
      ring
    _ ≤ (16*C*Dk*Q*Q^(-(E+2)))*(J*Q) := mul_le_mul_of_nonneg_left houter' (by positivity)
    _ = (16*C*Dk*J)*(Q*Q*Q^(-(E+2))) := by ring
    _ = _ := by rw [hpowers]

/-- Both original spatial signs and Gaussian carriers are included in the actual tail family. -/
theorem exists_bound (c B θ E : ℝ) (hc : 0<c) (hc2 : c<1/2) (hB : 0≤B) (hθ : 0<θ) :
    ∃τ : ℝ,0<τ ∧ ∃C : ℝ,0<C ∧
    ∀(q : ℕ) [NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀(T Δ : ℝ)(M K : ℕ),64*Real.pi≤T → 1≤Δ → Δ^2≤T → Δ≤T^(θ/2) →
    ‖SelectedPrincipalDecomposition.contour χ T Δ θ M K c (radius q T τ) B‖≤C*((q:ℝ)*T)^(-E) := by
  obtain ⟨τ,hτ,C,hC,hc⟩ := exists_signed_bound c B θ E hc hc2 (by simpa using hB) hθ
  refine ⟨τ,hτ,2*C,by positivity,?_⟩
  intro q iq hq χ hχ T Δ M K hT hΔ hDT hwidth
  unfold SelectedPrincipalDecomposition.contour
  exact ((norm_add_le _ _).trans (add_le_add
    (hc q hq χ hχ T Δ 1 M K hT hΔ hDT (by norm_num) hwidth)
    (hc q hq χ hχ T Δ (-1) M K hT hΔ hDT (by norm_num) hwidth))).trans_eq (by ring)

end DirichletWeylBound.SelectedPrincipalContourFamily
