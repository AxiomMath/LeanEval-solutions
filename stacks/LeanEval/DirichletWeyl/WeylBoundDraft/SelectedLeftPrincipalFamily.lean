module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedLeftPrincipalCore
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedCorePacketCount
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalContourChoice

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedLeftPrincipalFamily
open Complex Real PhysicalProfileDyadic HOctantPoisson

/-- The actual finite-y left-line family, summed over original retained indices and signs. -/
def signed {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ θ : ℝ)
    (M K : ℕ) (σ c B : ℝ) : ℂ :=
  ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
    ∑k∈AdmissibleShortLargeURemainderFamily.selected q T θ K v e σ,
      SelectedLeftPrincipalCore.term χ T Δ M v e k σ c B

def value {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ θ : ℝ)
    (M K : ℕ) (c B : ℝ) : ℂ :=
  signed χ T Δ θ M K 1 c B+signed χ T Δ θ M K (-1) c B

/-- Actual logarithmic selected-packet counting and original harmonic outer summation.
No principal residue, upper-y truncation or contour error is identified with this term. -/
theorem exists_signed_bound (η B : ℝ) (hη : 0<η) (hη2 : η<1/2) (hB : 1≤B) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀(T Δ θ σ : ℝ) (M K : ℕ),64*Real.pi≤T → 1≤Δ → Δ^2≤T → 0≤θ → σ^2=1 →
      ‖signed χ T Δ θ M K σ (1/2-η) B‖≤C*Δ^10*T*((q:ℝ)*T)^(23*η)/(q:ℝ) := by
  obtain ⟨C,hC,hb⟩ := SelectedLeftPrincipalCore.exists_bound η B hη hη2 hB
  obtain ⟨D,hD,hcount⟩ := SelectedCorePacketCount.exists_bound η hη
  obtain ⟨E,hE,houter⟩ := AdmissibleShortOuterMass.exists_weighted_bound η hη
  refine ⟨8*C*D*E,by positivity,?_⟩
  intro q _ hq χ hχ T Δ θ σ M K hT hΔ hDT hθ hσ
  classical
  let Q : ℝ := (q:ℝ)*T
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hq0 : (0:ℝ)<q := lt_of_lt_of_le zero_lt_one hq1
  have hQ : 2≤Q := by dsimp [Q];nlinarith [Real.pi_gt_three]
  have hQ0 : 0<Q := by linarith
  have hT0 : 0<T := lt_of_lt_of_le (by positivity) hT
  have hΔ0 : 0<Δ := by linarith
  have hcard (v : DyadicTailSummation.Index) (hv : v∈AdmissibleShortDyadicWindow.good Q) (e : Signs) :
      ((AdmissibleShortLargeURemainderFamily.selected q T θ K v e σ).card:ℝ)≤D*Q^η := by
    have hh : (AdmissibleShortLargeURemainderFamily.selected q T θ K v e σ).card≤
        (AdmissibleShortRetainedHSelection.selected q T K v e σ).card := Finset.card_le_card (Finset.filter_subset ..)
    exact (by exact_mod_cast hh : ((AdmissibleShortLargeURemainderFamily.selected q T θ K v e σ).card:ℝ)≤
      ((AdmissibleShortRetainedHSelection.selected q T K v e σ).card:ℝ)).trans
      (hcount q T σ K v e hT hσ hv)
  have hp : Q^(21*η)*Q^η*Q^η=Q^(23*η) := by
    rw [←Real.rpow_add hQ0,←Real.rpow_add hQ0]
    congr 1
    ring
  unfold signed
  calc
    _ ≤ ∑v∈AdmissibleShortDyadicWindow.good Q,∑e : Signs,
        ∑k∈AdmissibleShortLargeURemainderFamily.selected q T θ K v e σ,
          ‖SelectedLeftPrincipalCore.term χ T Δ M v e k σ (1/2-η) B‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun v _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun e _=>norm_sum_le _ _))))
    _ ≤ ∑v∈AdmissibleShortDyadicWindow.good Q,∑e : Signs,
        ((AdmissibleShortLargeURemainderFamily.selected q T θ K v e σ).card:ℝ)*
          (C*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ^10*T*Q^(21*η)/(q:ℝ)) := by
      apply Finset.sum_le_sum
      intro v hv
      apply Finset.sum_le_sum
      intro e _
      calc
        _ ≤ ∑_k∈AdmissibleShortLargeURemainderFamily.selected q T θ K v e σ,
            C*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ^10*T*Q^(21*η)/(q:ℝ) :=
          Finset.sum_le_sum (fun k hk=>hb q hq χ hχ T Δ σ θ M K v e k hT hΔ hDT hσ hθ hv hk)
        _ = _ := by simp
    _ ≤ ∑v∈AdmissibleShortDyadicWindow.good Q,∑_e : Signs,
        (D*Q^η)*(C*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ^10*T*Q^(21*η)/(q:ℝ)) := by
      apply Finset.sum_le_sum
      intro v hv
      apply Finset.sum_le_sum
      intro e _
      exact mul_le_mul_of_nonneg_right (hcard v hv e) (by positivity)
    _ = (8*C*D*Δ^10*T/(q:ℝ))*(Q^(21*η)*Q^η)*
        (∑v∈AdmissibleShortDyadicWindow.good Q,‖AdmissibleShortHFullFamily.coefficient q v‖) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      norm_num
      ring
    _ ≤ (8*C*D*Δ^10*T/(q:ℝ))*(Q^(21*η)*Q^η)*(E*Q^η) :=
      mul_le_mul_of_nonneg_left (houter q Q hQ) (by positivity)
    _ = (8*C*D*E)*Δ^10*T*(Q^(21*η)*Q^η*Q^η)/(q:ℝ) := by ring
    _ = _ := by rw [hp]

/-- Both original spatial signs and both carriers obey the principal left-line family
bound on the actual |y|<=B U region. Constants precede q,chi,T,theta,M,K. -/
theorem exists_bound (ε B : ℝ) (hε : 0<ε) (hB : 1≤B) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀(T Δ θ : ℝ) (M K : ℕ),64*Real.pi≤T → 1≤Δ → Δ^2≤T → 0≤θ →
      ‖value χ T Δ θ M K (PrincipalContourChoice.left ε) B‖≤C*Δ^10*T*((q:ℝ)*T)^ε/(q:ℝ) := by
  let η := PrincipalContourChoice.loss ε
  have hη : 0<η := PrincipalContourChoice.loss_pos hε
  have hη2 : η<1/2 := PrincipalContourChoice.loss_lt_half ε
  have he : 23*η≤ε := PrincipalContourChoice.budget ε
  obtain ⟨C,hC,hb⟩ := exists_signed_bound η B hη hη2 hB
  refine ⟨2*C,by positivity,?_⟩
  intro q _ hq χ hχ T Δ θ M K hT hΔ hDT hθ
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hQ : 1≤(q:ℝ)*T := by nlinarith [Real.pi_gt_three]
  have hT0 : 0<T := lt_of_lt_of_le (by positivity) hT
  have hD0 : 0<Δ := by linarith
  have hp := hb q hq χ hχ T Δ θ 1 M K hT hΔ hDT hθ (by norm_num)
  have hm := hb q hq χ hχ T Δ θ (-1) M K hT hΔ hDT hθ (by norm_num)
  unfold value
  calc
    _ ≤ C*Δ^10*T*((q:ℝ)*T)^(23*η)/(q:ℝ)+C*Δ^10*T*((q:ℝ)*T)^(23*η)/(q:ℝ) :=
      (norm_add_le _ _).trans (add_le_add hp hm)
    _ = (2*C)*Δ^10*T*((q:ℝ)*T)^(23*η)/(q:ℝ) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ he) (by positivity)) (by positivity)

end DirichletWeylBound.SelectedLeftPrincipalFamily
