module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearPrincipalNormalized
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearFamilySplit
public import LeanEval.DirichletWeyl.WeylBoundDraft.BroadRelevantPowerProduct

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearPrincipalFamily
open Complex Real Set MeasureTheory ProductMellin HOctantPoisson PhysicalProfileDyadic
open AdmissibleShortHGaussianNormalized SinhBroadShellSelection
open AdmissibleShortSinhNearFamilySplit

def term {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ R L ε : ℝ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : Signs) (k : Index 4) : ℂ :=
  AnisotropicPrincipalProfile.error χ
    (verticalSpectrum (AdmissibleShortSinhNearHProfile.low χ T Δ R L M v e k) (fun _=>1+ε)) (fun _=>1+ε)

lemma sum_selected {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ R L ε : ℝ)
    (M K : ℕ) (v : DyadicTailSummation.Index) (e : Signs) :
    (∑k∈selected q T M K v,term χ T Δ R L ε M v e k)=
      ∑k∈AdmissibleShortMinusResonance.middle q T K v,term χ T Δ R L ε M v e k := by
  apply Finset.sum_subset (Finset.filter_subset ..)
  intro k hk hn
  have hnot : k∉BroadPhysicalPacketCount.relevant (AdmissibleShortHFullFamily.cutoffs q T M) K := by
    intro h
    exact hn (Finset.mem_filter.mpr ⟨hk,h⟩)
  have he := AdmissibleShortSinhNearNonprincipal.profile_zero χ T Δ R L M K v e (Finset.mem_filter.mp hk).1 hnot
  simp only [term,he,AnisotropicPrincipalProfile.error,verticalSpectrum,ProductMellin.mellin,
    Pi.zero_apply,mul_zero,integral_zero,zero_mul]

/-- Explicit radius loss of the complete original principal contour. -/
def mass (R L : ℝ) : ℝ := R*L^3*(AdmissibleShortSinhNearCubicScale.bound R L)^5

def loss (M : ℕ) : ℝ := 4*SinhBroadPacketCount.order M+3

lemma mass_nonneg {R L : ℝ} (hR : 0<R) (hL : 0<L) : 0≤mass R L := by
  unfold mass
  have := (AdmissibleShortSinhNearCubicScale.bound_pos hR hL).le
  positivity

/-- Full original principal nearzero family over every d, sign and middle physical
packet. Constants are uniform in the arbitrary physical partition depth K. -/
theorem exists_bound (ε : ℝ) (hε : 0<ε) (M : ℕ) : ∃C : ℝ,0<C ∧
    ∀ {q : ℕ} [NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀ (T Δ R L : ℝ) (K : ℕ),
      64*Real.pi≤T → 1≤Δ → Δ^2≤T → 0<R → R≤T → 0<L →
      ‖principalFamily χ T Δ R L M K (fun _=>1+ε)‖≤C*Δ*mass R L*((q:ℝ)*T)^(loss M*ε) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortSinhNearPrincipalNormalized.exists_bound ε hε
  obtain ⟨D,hD,hcount⟩ := SinhBroadPacketCount.exists_bound ε hε M
  obtain ⟨E,hE,houter⟩ := AdmissibleShortOuterMass.exists_weighted_bound ε hε
  let C₀ : ℝ := C*4096^ε
  have hC₀ : 0<C₀ := by dsimp [C₀];positivity
  refine ⟨8*C₀*D*E,by positivity,?_⟩
  intro q _ hq χ hχ T Δ R L K hT hΔ hDT hR hRT hL
  let Q : ℝ := (q:ℝ)*T
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hQ : 2≤Q := by dsimp [Q];nlinarith [Real.pi_gt_three]
  have hQ0 : 0<Q := by linarith
  have hT1 : 1≤T := by nlinarith [Real.pi_gt_three]
  have hT0 : 0<T := by linarith
  have hD0 : 0<Δ := by linarith
  have hmass := mass_nonneg hR hL
  have hphase := (AdmissibleShortSinhNearCubicScale.bound_pos hR hL).le
  let b : ℝ := (4*SinhBroadPacketCount.order M+1)*ε
  have hcard (v : DyadicTailSummation.Index) : ((selected q T M K v).card:ℝ)≤D*Q^ε := by
    have hh : selected q T M K v⊆BroadPhysicalPacketCount.relevant (AdmissibleShortHFullFamily.cutoffs q T M) K :=
      fun k hk=>(Finset.mem_filter.mp hk).2
    exact (by exact_mod_cast Finset.card_le_card hh : ((selected q T M K v).card:ℝ)≤
      ((BroadPhysicalPacketCount.relevant (AdmissibleShortHFullFamily.cutoffs q T M) K).card:ℝ)).trans (hcount q T K hQ)
  have hp : Q^b*Q^ε*Q^ε=Q^(loss M*ε) := by
    rw [←Real.rpow_add hQ0,←Real.rpow_add hQ0]
    congr 1
    dsimp [b,loss]
    ring
  have hkbound (v : DyadicTailSummation.Index) (e : Signs) (k : Index 4)
      (hk : k∈selected q T M K v) :
      ‖term χ T Δ R L ε M v e k‖≤C₀*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*mass R L*Q^b := by
    have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
    have hlo : T/(64*Real.pi)≤center q v.2 (scales k) := by
      rw [center_eq]
      have hl : T/(32*Real.pi)≤AdmissibleShortPhysicalBranches.physicalX q v k := le_of_not_gt hm.2
      exact (div_le_div_of_nonneg_left hT0.le (by positivity : 0<32*Real.pi)
        (by nlinarith [Real.pi_pos] : 32*Real.pi≤64*Real.pi)).trans hl
    have hprod := BroadRelevantPowerProduct.power_product_le hT1 (Finset.mem_filter.mp hk).2 hε.le
    apply (hb hq χ hχ T Δ R L M v e k hΔ hDT hR hRT hL hlo).trans
    calc
      _ ≤ C*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*R*L^3*
        (AdmissibleShortSinhNearCubicScale.bound R L)^5*(4096^ε*Q^b) := by gcongr
      _ = _ := by dsimp [C₀,mass];ring
  change ‖∑v∈AdmissibleShortDyadicWindow.good Q,∑e : Signs,
    ∑k∈AdmissibleShortMinusResonance.middle q T K v,term χ T Δ R L ε M v e k‖≤_
  simp_rw [←sum_selected χ T Δ R L ε M K]
  calc
    _ ≤ ∑v∈AdmissibleShortDyadicWindow.good Q,∑e : Signs,∑k∈selected q T M K v,
        ‖term χ T Δ R L ε M v e k‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun v _=>
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun e _=>norm_sum_le _ _))))
    _ ≤ ∑v∈AdmissibleShortDyadicWindow.good Q,∑_e : Signs,
        ((selected q T M K v).card:ℝ)*(C₀*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*mass R L*Q^b) := by
      apply Finset.sum_le_sum
      intro v _
      apply Finset.sum_le_sum
      intro e _
      calc
        _ ≤ ∑_k∈selected q T M K v,C₀*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*mass R L*Q^b :=
          Finset.sum_le_sum (fun k hk=>hkbound v e k hk)
        _ = _ := by simp
    _ ≤ ∑v∈AdmissibleShortDyadicWindow.good Q,∑_e : Signs,
        (D*Q^ε)*(C₀*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*mass R L*Q^b) := by
      exact Finset.sum_le_sum (fun v _=>Finset.sum_le_sum (fun _ _=>
        mul_le_mul_of_nonneg_right (hcard v) (by positivity)))
    _ = (8*C₀*D*Δ*mass R L)*(Q^b*Q^ε)*
        (∑v∈AdmissibleShortDyadicWindow.good Q,‖AdmissibleShortHFullFamily.coefficient q v‖) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      norm_num
      ring
    _ ≤ (8*C₀*D*Δ*mass R L)*(Q^b*Q^ε)*(E*Q^ε) :=
      mul_le_mul_of_nonneg_left (houter q Q hQ) (by positivity)
    _ = (8*C₀*D*E)*Δ*mass R L*(Q^b*Q^ε*Q^ε) := by ring
    _ = _ := by rw [hp]
end DirichletWeylBound.AdmissibleShortSinhNearPrincipalFamily
