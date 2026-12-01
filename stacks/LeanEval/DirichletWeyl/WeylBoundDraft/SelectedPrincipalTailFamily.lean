module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedPrincipalTailNormalization
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedCorePacketCount
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortLargeURemainderFamily

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedPrincipalTailFamily
open Complex Real PhysicalProfileDyadic HOctantPoisson

def signed {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ θ : ℝ)
    (M K : ℕ) (σ d D c B : ℝ) : ℂ :=
  ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
    ∑k∈AdmissibleShortLargeURemainderFamily.selected q T θ K v e σ,
      (SelectedPrincipalTail.term χ T Δ M v e k σ T d D c B+
        SelectedPrincipalTail.term χ T Δ M v e k σ (-T) d D c B)

def value {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ θ : ℝ)
    (M K : ℕ) (d D c B : ℝ) : ℂ :=
  signed χ T Δ θ M K 1 d D c B+signed χ T Δ θ M K (-1) d D c B

/-- Arbitrary saving survives the original physical packet count and harmonic
outer sum, uniformly in both free truncation indices M and K. -/
theorem exists_signed_bound {d D : ℝ} (hd : 0<d) (hdD : d≤D) (c : ℝ) (hc : 0<c) (hc1 : c≤1) :
    ∃B : ℝ,1≤B ∧ ∀θ E : ℝ,0<θ → ∃C : ℝ,0<C ∧
    ∀(q : ℕ) [NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀(T Δ σ : ℝ)(M K : ℕ),64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 →
    ‖signed χ T Δ θ M K σ d D c B‖≤C*((q:ℝ)*T)^(-E) := by
  obtain ⟨B,hB,hb⟩ := SelectedPrincipalTailNormalization.exists_bound hd hdD c hc hc1
  obtain ⟨Dk,hDk,hcount⟩ := SelectedCorePacketCount.exists_bound 1 (by norm_num)
  obtain ⟨J,hJ,houter⟩ := AdmissibleShortOuterMass.exists_weighted_bound 1 (by norm_num)
  refine ⟨B,hB,?_⟩
  intro θ E hθ
  obtain ⟨C,hC,hp⟩ := hb θ (E+2) hθ
  refine ⟨16*C*Dk*J,by positivity,?_⟩
  intro q iq hq χ hχ T Δ σ M K hT hΔ hDT hσ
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
      ‖SelectedPrincipalTail.term χ T Δ M v e k σ T d D c B+
        SelectedPrincipalTail.term χ T Δ M v e k σ (-T) d D c B‖≤
      2*C*‖AdmissibleShortHFullFamily.coefficient q v‖*Q^(-(E+2)) := by
    have hk' := (Finset.mem_filter.mp hk).1
    have hU := (Finset.mem_filter.mp hk).2
    exact ((norm_add_le _ _).trans (add_le_add
      (hp q hq χ hχ T Δ σ T M K v e k hT hΔ hDT hσ (abs_of_pos hT0) hv hk' hU)
      (hp q hq χ hχ T Δ σ (-T) M K v e k hT hΔ hDT hσ (by rw [abs_neg,abs_of_pos hT0]) hv hk' hU))).trans_eq (by dsimp [Q];ring)
  have houter' := houter q Q hQ2
  rw [Real.rpow_one] at houter'
  have hpowers : Q*Q*Q^(-(E+2))=Q^(-E) := by
    calc
      _ = Q^(2:ℝ)*Q^(-(E+2)) := by rw [Real.rpow_two];ring
      _ = Q^(2+(-(E+2))) := (Real.rpow_add hQ0 _ _).symm
      _ = _ := by congr 1;ring
  unfold signed
  calc
    _ ≤ ∑v∈AdmissibleShortDyadicWindow.good Q,∑e : Signs,
        ∑k∈AdmissibleShortLargeURemainderFamily.selected q T θ K v e σ,
          ‖SelectedPrincipalTail.term χ T Δ M v e k σ T d D c B+
            SelectedPrincipalTail.term χ T Δ M v e k σ (-T) d D c B‖ :=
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
theorem exists_bound {d D : ℝ} (hd : 0<d) (hdD : d≤D) (c : ℝ) (hc : 0<c) (hc1 : c≤1) :
    ∃B : ℝ,1≤B ∧ ∀θ E : ℝ,0<θ → ∃C : ℝ,0<C ∧
    ∀(q : ℕ) [NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀(T Δ : ℝ)(M K : ℕ),64*Real.pi≤T → 1≤Δ → Δ^2≤T →
    ‖value χ T Δ θ M K d D c B‖≤C*((q:ℝ)*T)^(-E) := by
  obtain ⟨B,hB,hb⟩ := exists_signed_bound hd hdD c hc hc1
  refine ⟨B,hB,?_⟩
  intro θ E hθ
  obtain ⟨C,hC,hc⟩ := hb θ E hθ
  refine ⟨2*C,by positivity,?_⟩
  intro q iq hq χ hχ T Δ M K hT hΔ hDT
  unfold value
  exact ((norm_add_le _ _).trans (add_le_add
    (hc q hq χ hχ T Δ 1 M K hT hΔ hDT (by norm_num))
    (hc q hq χ hχ T Δ (-1) M K hT hΔ hDT (by norm_num)))).trans_eq (by ring)

end DirichletWeylBound.SelectedPrincipalTailFamily
