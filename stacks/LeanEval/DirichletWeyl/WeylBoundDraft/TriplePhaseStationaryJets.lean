module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseStationaryAmplitude
public import LeanEval.DirichletWeyl.WeylBoundDraft.JointSmoothIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseStationaryMoment

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set
open scoped ContDiff
namespace DirichletWeylBound.TriplePhaseStationaryJets
open ProductMellin TriplePhaseGeometry TriplePhaseStationaryMap TriplePhaseStationaryCalculus
open TriplePhaseStationaryAmplitude

/-- A fixed compact set containing every transformed support in the allowed parameter box. -/
def chartExtended (p : Config) : Vector := chart (safe p.1) p.2
def commonSupport : Set Vector := chartExtended '' (parameterBox ×ˢ sourceBox)

lemma continuous_chartExtended : Continuous chartExtended := by
  have h0 := contDiff_safe0.continuous
  have hb := h0.sqrt
  have hz (i : Fin 3) : Continuous (fun p : Config => p.2 i) := by fun_prop
  have ha (i : Fin 3) : Continuous (fun p : Config => p.1 i) := by fun_prop
  unfold chartExtended chart
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact (hb.mul (hz 0).sqrt).sub (((hz 1).mul (hz 2)).sqrt.div hb
      (fun p => (Real.sqrt_pos.mpr (safe_zero_pos p.1)).ne'))
  · exact (((hz 1).sub (h0.mul (ha 2))).add ((hz 2).sub (h0.mul (ha 1)))).div
      (continuous_const.mul hb) (fun p => mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (safe_zero_pos p.1)).ne')
  · exact (((hz 1).sub (h0.mul (ha 2))).sub ((hz 2).sub (h0.mul (ha 1)))).div
      (continuous_const.mul hb) (fun p => mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (safe_zero_pos p.1)).ne')

lemma compact_parameterBox : IsCompact parameterBox := isCompact_Icc
lemma compact_sourceBox : IsCompact sourceBox := isCompact_box _ _
lemma compact_commonSupport : IsCompact commonSupport :=
  (compact_parameterBox.prod compact_sourceBox).image continuous_chartExtended

lemma support_transformed_subset {a : Param} (ha : a ∈ parameterBox) {f : Vector → ℂ}
    (hf : Function.support f ⊆ sourceBox) : Function.support (transformed a f) ⊆ commonSupport := by
  intro z hz
  obtain ⟨u,hu,hz⟩ := support_transformed_image (parameter_lower ha) hf hz
  refine ⟨(a,u),⟨ha,hu⟩,?_⟩
  simpa only [chartExtended,safe_eq (parameter_lower ha)] using hz

lemma exists_slice_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Config → E} (hF : ContDiff ℝ ∞ F) (n : ℕ) :
    ∃ D : ℝ, 1≤D ∧ ∀ j≤n, ∀ a ∈ parameterBox, ∀ z ∈ commonSupport,
      ‖iteratedFDeriv ℝ j (fun v => F (a,v)) z‖≤D := by
  have hd := hF.comp (contDiff_snd.prodMk contDiff_fst)
  have hc : Continuous (fun p : Vector × Param => ∑ j ∈ Finset.range (n+1),
      ‖iteratedFDeriv ℝ j (fun v => F (p.2,v)) p.1‖) :=
    continuous_finsetSum _ (fun j _ => (JointSmoothIntegral.contDiff_partial_jets hd j).continuous.norm)
  obtain ⟨C,hC⟩ := (compact_commonSupport.prod compact_parameterBox).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro j hj a ha z hz
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), ‖iteratedFDeriv ℝ i (fun v => F (a,v)) z‖ :=
      Finset.single_le_sum (fun i _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
    _ ≤ |∑ i ∈ Finset.range (n+1), ‖iteratedFDeriv ℝ i (fun v => F (a,v)) z‖| := le_abs_self _
    _ ≤ C := hC (z,a) ⟨hz,ha⟩
    _ ≤ _ := le_max_right _ _

/-- Compactness bounds only fixed chart coefficients; the genuine input amplitude jets remain explicit. -/
theorem exists_transformed_jet_bound (n : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ a ∈ parameterBox, ∀ f : Vector → ℂ, ContDiff ℝ ∞ f →
      ∀ B : ℝ, 0≤B → (∀ j≤n, ∀ u, ‖iteratedFDeriv ℝ j f u‖≤B) →
      ∀ z ∈ commonSupport, ‖iteratedFDeriv ℝ n (transformed a f) z‖≤C*B := by
  obtain ⟨D,hD,hDb⟩ := exists_slice_bound contDiff_smoothInverse n
  obtain ⟨E,hE,hEb⟩ := exists_slice_bound contDiff_multiplier n
  let C : ℝ := ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*E*(n-i).factorial*D^(n-i)
  have hC : 0≤C := Finset.sum_nonneg (fun _ _ => by positivity)
  refine ⟨C+1,by positivity,?_⟩
  intro a ha f hf B hB hb z hz
  have hp : ContDiff ℝ ∞ (fun v : Vector => (a,v)) := contDiff_const.prodMk contDiff_id
  have hi := contDiff_smoothInverse.comp hp
  have hm := contDiff_multiplier.comp hp
  have hcomp (j : ℕ) (hj : j≤n) :
      ‖iteratedFDeriv ℝ j (fun v => f (smoothInverse (a,v))) z‖≤j.factorial*B*D^j := by
    apply norm_iteratedFDeriv_comp_le hf hi (by simp) z
    · intro i hij
      exact hb i (hij.trans hj) _
    · intro i hi0 hij
      exact (hDb i (hij.trans hj) a ha z hz).trans (le_self_pow₀ hD (by omega))
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*
        ‖iteratedFDeriv ℝ i (fun v => multiplier (a,v)) z‖*
        ‖iteratedFDeriv ℝ (n-i) (fun v => f (smoothInverse (a,v))) z‖ :=
      norm_iteratedFDeriv_mul_le hm (hf.comp hi) z (by simp)
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*E*((n-i).factorial*B*D^(n-i)) := by
      apply Finset.sum_le_sum
      intro i hi
      gcongr
      · exact hEb i (by have := Finset.mem_range.mp hi;omega) a ha z hz
      · exact hcomp (n-i) (Nat.sub_le _ _)
    _ = C*B := by unfold C;rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro i _;ring
    _ ≤ (C+1)*B := by nlinarith

/-- Uniform L1 masses of genuine transformed jets; only finitely many true input jets are used. -/
theorem exists_transformed_mass_bound (n : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ a ∈ parameterBox, ∀ f : Vector → ℂ, ContDiff ℝ ∞ f → Function.support f ⊆ sourceBox →
      ∀ B : ℝ, 0≤B → (∀ j≤n, ∀ u, ‖iteratedFDeriv ℝ j f u‖≤B) →
      (∫ z : Vector, ‖iteratedFDeriv ℝ n (transformed a f) z‖)≤C*B := by
  obtain ⟨D,hD,hDb⟩ := exists_transformed_jet_bound n
  refine ⟨(volume commonSupport).toReal*D+1,by positivity,?_⟩
  intro a ha f hf hs B hB hb
  let H : SchwartzMap Vector ℂ := (compact_transformed (parameter_lower ha) hs).toSchwartzMap (contDiff_transformed a hf)
  have hi : Integrable (fun z : Vector => ‖iteratedFDeriv ℝ n (transformed a f) z‖) := by
    change Integrable (fun z => ‖iteratedFDeriv ℝ n (H : Vector → ℂ) z‖)
    simpa only [pow_zero,one_mul] using H.integrable_pow_mul_iteratedFDeriv (μ := volume) 0 n
  have ht : tsupport (transformed a f) ⊆ commonSupport :=
    closure_minimal (support_transformed_subset ha hs) compact_commonSupport.isClosed
  have hzero (z : Vector) (hz : z ∉ commonSupport) : iteratedFDeriv ℝ n (transformed a f) z=0 := by
    by_contra hn
    exact hz (ht (support_iteratedFDeriv_subset n hn))
  calc
    _ = ∫ z in commonSupport, ‖iteratedFDeriv ℝ n (transformed a f) z‖ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by rw [hzero z hz,norm_zero])).symm
    _ ≤ ∫ _z : Vector in commonSupport, D*B := by
      apply setIntegral_mono_on hi.integrableOn (integrableOn_const compact_commonSupport.measure_lt_top.ne)
        compact_commonSupport.measurableSet
      exact fun z hz => hDb a ha f hf B hB hb z hz
    _ = (volume commonSupport).toReal*(D*B) := by rw [setIntegral_const,smul_eq_mul];rfl
    _ ≤ ((volume commonSupport).toReal*D+1)*B := by nlinarith

end DirichletWeylBound.TriplePhaseStationaryJets
