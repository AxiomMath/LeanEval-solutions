module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearLowDualNormalized
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhBroadShellSelection

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearNonprincipal
open Complex Real Set MeasureTheory ProductMellin HOctantPoisson PhysicalProfileDyadic
open AdmissibleShortHGaussianNormalized SinhBroadShellSelection

/-- Literal original nearzero nonprincipal term, including the Mellin normalization. -/
def term {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ R L ε : ℝ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : Signs) (k : Index 4) : ℂ :=
  AnisotropicProfileError.error χ (AdmissibleShortHProfile.twist q true e)
    (verticalSpectrum (AdmissibleShortSinhNearHProfile.low χ T Δ R L M v e k) (fun _=>1/2+ε))
      (fun _=>1/2+ε)

lemma profile_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ R L : ℝ) (M K : ℕ)
    (v : DyadicTailSummation.Index) (e : Signs) {k : Index 4} (hk : k∈packets 4 K)
    (hn : k∉BroadPhysicalPacketCount.relevant (AdmissibleShortHFullFamily.cutoffs q T M) K) :
    AdmissibleShortSinhNearHProfile.low χ T Δ R L M v e k=0 := by
  funext x
  simp only [AdmissibleShortSinhNearHProfile.low,AdmissibleShortSinhNearHProfile.piece,
    BroadPhysicalPacketCount.weight_zero_of_notMem hk hn,Complex.ofReal_zero,mul_zero,zero_mul,Pi.zero_apply]

lemma term_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ R L ε : ℝ) (M K : ℕ)
    (v : DyadicTailSummation.Index) (e : Signs) {k : Index 4} (hk : k∈packets 4 K)
    (hn : k∉BroadPhysicalPacketCount.relevant (AdmissibleShortHFullFamily.cutoffs q T M) K) :
    term χ T Δ R L ε M v e k=0 := by
  simp only [term,profile_zero χ T Δ R L M K v e hk hn,AnisotropicProfileError.error,
    verticalSpectrum,ProductMellin.mellin,Pi.zero_apply,mul_zero,integral_zero,zero_mul]

/-- Only identically zero original broad profiles are removed by this selection. -/
lemma sum_selected {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ R L ε : ℝ)
    (M K : ℕ) (v : DyadicTailSummation.Index) (e : Signs) :
    (∑k∈selected q T M K v,term χ T Δ R L ε M v e k)=
      ∑k∈AdmissibleShortMinusResonance.middle q T K v,term χ T Δ R L ε M v e k := by
  apply Finset.sum_subset (Finset.filter_subset ..)
  intro k hk hn
  have hnot : k∉BroadPhysicalPacketCount.relevant (AdmissibleShortHFullFamily.cutoffs q T M) K := by
    intro h
    exact hn (Finset.mem_filter.mpr ⟨hk,h⟩)
  exact term_zero χ T Δ R L ε M K v e (Finset.mem_filter.mp hk).1 hnot

/-- All original nearzero nonprincipal terms in the full broad middle family. -/
def family {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ R L ε : ℝ) (M K : ℕ) : ℂ :=
  ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
    ∑k∈AdmissibleShortMinusResonance.middle q T K v,term χ T Δ R L ε M v e k

/-- Exact per-block arithmetic consumer, with the original physical and Mellin factors. -/
theorem exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (ε : ℝ) (hε : 0<ε) (hε1 : ε≤1) : ∃C : ℝ,0<C ∧
    ∀ {q : ℕ} [NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀ (T Δ R L : ℝ) (M : ℕ) (v : DyadicTailSummation.Index) (e : Signs) (k : Index 4),
      1≤Δ → Δ≤T → 0<R → R≤T → 0<L → T/(64*Real.pi)≤center q v.2 (scales k) →
      ‖term χ T Δ R L ε M v e k‖≤
        C*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*T*R*Real.sqrt ((8*L)^3)*
          (AdmissibleShortSinhNearCubicScale.bound R L)^10*((∏i,scales k i)*(q:ℝ))^ε := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortSinhNearLowDualNormalized.exists_bound hA hprime ε hε hε1
  let P : ℝ := ‖((2*Real.pi:ℝ)^4:ℂ)⁻¹‖
  have hP : 0<P := norm_pos_iff.mpr (inv_ne_zero (by exact_mod_cast (pow_pos (by positivity : (0:ℝ)<2*Real.pi) 4).ne'))
  refine ⟨P*C,mul_pos hP hC,?_⟩
  intro q _ hq χ hχ T Δ R L M v e k hΔ hDT hR hRT hL hTX
  unfold term AnisotropicProfileError.error
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (hb hq χ hχ T Δ R L M v e k hΔ hDT hR hRT hL hTX) hP.le).trans_eq (by ring)
end DirichletWeylBound.AdmissibleShortSinhNearNonprincipal
