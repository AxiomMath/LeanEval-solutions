module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedCoreNonprincipal
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedCorePacketCount

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedCoreFamily
open Complex Real PhysicalProfileDyadic HOctantPoisson

def signed {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ θ : ℝ) (M K : ℕ) (σ : ℝ) : ℂ :=
  ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
    ∑k∈AdmissibleShortLargeURemainderFamily.selected q T θ K v e σ,
      AdmissibleShortActualBranchDecomposition.coreSeries χ T Δ M v e k σ

def signedPrincipal {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T Δ θ : ℝ) (M K : ℕ) (σ c : ℝ) : ℂ :=
  ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
    ∑k∈AdmissibleShortLargeURemainderFamily.selected q T θ K v e σ,
      SelectedCoreNonprincipal.principal χ T Δ M v e k σ c

def value {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ θ : ℝ) (M K : ℕ) : ℂ :=
  signed χ T Δ θ M K 1+signed χ T Δ θ M K (-1)

def principal {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ θ : ℝ) (M K : ℕ) (c : ℝ) : ℂ :=
  signedPrincipal χ T Δ θ M K 1 c+signedPrincipal χ T Δ θ M K (-1) c

/-- The complementary original small-U/transition family is retained unchanged. -/
def small {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ θ : ℝ) (M K : ℕ) (σ : ℝ) : ℂ :=
  ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
    ∑k∈AdmissibleShortActualBranchDecomposition.small q T θ K v e σ,
      AdmissibleShortRetainedHSeries.series χ T Δ M v e k σ AdmissibleShortRetainedHCompact.cutoff

lemma actual_signed {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T Δ θ : ℝ) (M K : ℕ) (σ : ℝ) :
    AdmissibleShortActualBranchDecomposition.signed χ T Δ θ M K σ=
      signed χ T Δ θ M K σ+small χ T Δ θ M K σ := by
  simp only [AdmissibleShortActualBranchDecomposition.signed,signed,small,Finset.sum_add_distrib]

lemma actual_value {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T Δ θ : ℝ) (M K : ℕ) :
    AdmissibleShortActualBranchDecomposition.value χ T Δ θ M K=
      value χ T Δ θ M K+(small χ T Δ θ M K 1+small χ T Δ θ M K (-1)) := by
  rw [AdmissibleShortActualBranchDecomposition.value,actual_signed,actual_signed]
  unfold value
  ring

/-- Exact identity expressing the finite nonprincipal family with all original coefficients. -/
lemma signed_sub {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T Δ θ : ℝ) (M K : ℕ) (σ c : ℝ) :
    signed χ T Δ θ M K σ-signedPrincipal χ T Δ θ M K σ c=
      ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
        ∑k∈AdmissibleShortLargeURemainderFamily.selected q T θ K v e σ,
          SelectedCoreNonprincipal.term χ T Δ M v e k σ c := by
  simp only [signed,signedPrincipal,SelectedCoreNonprincipal.term,Finset.sum_sub_distrib]

/-- Actual summation over all retained d, original spatial dyadic scales and all frequency
signs costs arbitrarily small powers, while retaining the original harmonic coefficient. -/
theorem exists_signed_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (η : ℝ) (hη : 0<η) (hη1 : η≤1) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀(T Δ θ σ : ℝ) (M K : ℕ),64*Real.pi≤T → 1≤Δ → Δ^2≤T → 0≤θ → σ^2=1 →
      ∀c : ℝ,0<c → c<1/2 →
      ‖signed χ T Δ θ M K σ-signedPrincipal χ T Δ θ M K σ c‖≤C*Δ^10*T*((q:ℝ)*T)^(23*η) := by
  obtain ⟨C,hC,hb⟩ := SelectedCoreNonprincipal.exists_bound hA hprime η hη hη1
  obtain ⟨D,hD,hcount⟩ := SelectedCorePacketCount.exists_bound η hη
  obtain ⟨E,hE,houter⟩ := AdmissibleShortOuterMass.exists_weighted_bound η hη
  refine ⟨8*C*D*E,by positivity,?_⟩
  intro q _ hq χ hχ T Δ θ σ M K hT hΔ hDT hθ hσ c hc hc1
  classical
  let Q : ℝ := (q:ℝ)*T
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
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
  rw [signed_sub]
  calc
    _ ≤ ∑v∈AdmissibleShortDyadicWindow.good Q,∑e : Signs,
        ∑k∈AdmissibleShortLargeURemainderFamily.selected q T θ K v e σ,
          ‖SelectedCoreNonprincipal.term χ T Δ M v e k σ c‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun v _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun e _=>norm_sum_le _ _))))
    _ ≤ ∑v∈AdmissibleShortDyadicWindow.good Q,∑e : Signs,
        ((AdmissibleShortLargeURemainderFamily.selected q T θ K v e σ).card:ℝ)*
          (C*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ^10*T*Q^(21*η)) := by
      apply Finset.sum_le_sum
      intro v hv
      apply Finset.sum_le_sum
      intro e _
      calc
        _ ≤ ∑_k∈AdmissibleShortLargeURemainderFamily.selected q T θ K v e σ,
            C*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ^10*T*Q^(21*η) :=
          Finset.sum_le_sum (fun k hk=>hb q hq χ hχ T Δ σ θ M K v e k hT hΔ hDT hσ hθ hv hk c hc hc1)
        _ = _ := by simp
    _ ≤ ∑v∈AdmissibleShortDyadicWindow.good Q,∑_e : Signs,
        (D*Q^η)*(C*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ^10*T*Q^(21*η)) := by
      apply Finset.sum_le_sum
      intro v hv
      apply Finset.sum_le_sum
      intro e _
      exact mul_le_mul_of_nonneg_right (hcard v hv e) (by positivity)
    _ = (8*C*D*Δ^10*T)*(Q^(21*η)*Q^η)*
        (∑v∈AdmissibleShortDyadicWindow.good Q,‖AdmissibleShortHFullFamily.coefficient q v‖) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      norm_num
      ring
    _ ≤ (8*C*D*Δ^10*T)*(Q^(21*η)*Q^η)*(E*Q^η) :=
      mul_le_mul_of_nonneg_left (houter q Q hQ) (by positivity)
    _ = (8*C*D*E)*Δ^10*T*(Q^(21*η)*Q^η*Q^η) := by ring
    _ = _ := by rw [hp]

/-- Both spatial signs and both original carrier signs, with every selected large-U packet
and original harmonic d-weight, satisfy the sharp main bound with explicit principal family. -/
theorem exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (ε : ℝ) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀(T Δ θ : ℝ) (M K : ℕ),64*Real.pi≤T → 1≤Δ → Δ^2≤T → 0≤θ →
      ∀c : ℝ,0<c → c<1/2 →
      ‖value χ T Δ θ M K-principal χ T Δ θ M K c‖≤C*Δ^10*T*((q:ℝ)*T)^ε := by
  let η : ℝ := min 1 (ε/23)
  have hη : 0<η := lt_min (by norm_num) (by positivity)
  have hη1 : η≤1 := min_le_left _ _
  have he : 23*η≤ε := by have h := min_le_right (1:ℝ) (ε/23);dsimp [η];linarith
  obtain ⟨C,hC,hb⟩ := exists_signed_bound hA hprime η hη hη1
  refine ⟨2*C,by positivity,?_⟩
  intro q _ hq χ hχ T Δ θ M K hT hΔ hDT hθ c hc hc1
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hQ : 1≤(q:ℝ)*T := by nlinarith [Real.pi_gt_three]
  have hT0 : 0<T := lt_of_lt_of_le (by positivity) hT
  have hD0 : 0<Δ := by linarith
  have hp := hb q hq χ hχ T Δ θ 1 M K hT hΔ hDT hθ (by norm_num) c hc hc1
  have hm := hb q hq χ hχ T Δ θ (-1) M K hT hΔ hDT hθ (by norm_num) c hc hc1
  have heq : value χ T Δ θ M K-principal χ T Δ θ M K c=
      (signed χ T Δ θ M K 1-signedPrincipal χ T Δ θ M K 1 c)+
      (signed χ T Δ θ M K (-1)-signedPrincipal χ T Δ θ M K (-1) c) := by unfold value principal;ring
  rw [heq]
  calc
    _ ≤ C*Δ^10*T*((q:ℝ)*T)^(23*η)+C*Δ^10*T*((q:ℝ)*T)^(23*η) :=
      (norm_add_le _ _).trans (add_le_add hp hm)
    _ = (2*C)*Δ^10*T*((q:ℝ)*T)^(23*η) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ he) (by positivity)

end DirichletWeylBound.SelectedCoreFamily
