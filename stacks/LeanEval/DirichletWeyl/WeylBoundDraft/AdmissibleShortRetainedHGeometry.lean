module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortRetainedHSelection

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortRetainedHGeometry
open Complex Real Set MeasureTheory ProductMellin PhysicalProfileDyadic HOctantPoisson
open AdmissibleShortHGaussianNormalized StationaryCompactFrequency AdmissibleShortRetainedHCompact

lemma coordinates {z : Space 4}(hz : z∈BroadLogCutoffFamily.box)(i : Fin 4) :
    1/2≤expPoint z i ∧ expPoint z i≤2 := by
  have h := hz i
  change 1/2≤Real.exp (-z i) ∧ Real.exp (-z i)≤2
  constructor
  · calc
      (1/2:ℝ)=Real.exp (-Real.log 2) := by rw [Real.exp_neg,Real.exp_log (by norm_num)];norm_num
      _ ≤ Real.exp (-z i) := Real.exp_le_exp.mpr (by linarith [h.2])
  · calc
      Real.exp (-z i)≤Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by linarith [h.1])
      _ = 2 := Real.exp_log (by norm_num)

lemma ratio_bounds {z : Space 4}(hz : z∈BroadLogCutoffFamily.box) :
    1/16≤CubicPhaseMellin.ratio (expPoint z) ∧ CubicPhaseMellin.ratio (expPoint z)≤16 := by
  have hp (i : Fin 4) : 0<expPoint z i := Real.exp_pos _
  have hp0 := hp 0
  have hp1 := hp 1
  have hp2 := hp 2
  have hp3 := hp 3
  constructor
  · change (1/16:ℝ)≤expPoint z 0*expPoint z 1*expPoint z 2/expPoint z 3
    calc
      (1/16:ℝ)=(1/2)*(1/2)*(1/2)/2 := by norm_num
      _ ≤ _ := by gcongr <;> first | positivity | exact (coordinates hz _).1 | exact (coordinates hz _).2
  · change expPoint z 0*expPoint z 1*expPoint z 2/expPoint z 3≤16
    calc
      _ ≤ 2*2*2/(1/2:ℝ) := by gcongr <;> first | positivity | exact (coordinates hz _).1 | exact (coordinates hz _).2
      _ = 16 := by norm_num

def lower : ℝ := 1/65536

def upper : ℝ := 65536*(Real.cosh (1/4))^3

lemma lower_pos : 0<lower := by norm_num [lower]
lemma upper_pos : 0<upper := by unfold upper;positivity

lemma product_bounds {a : Fin 3→ℝ}(ha : a∈baseBox 2 (1/4)) :
    (1/16:ℝ)^3≤a 0*a 1*a 2 ∧ a 0*a 1*a 2≤(16*Real.cosh (1/4))^3 := by
  have hb (i : Fin 3) : 1/16≤a i ∧ a i≤16*Real.cosh (1/4) := by
    simpa only [baseBox,Set.mem_Icc,Pi.le_def,show (8:ℝ)*2=16 by norm_num] using And.intro (ha.1 i) (ha.2 i)
  have hp (i : Fin 3) : 0≤a i := (by norm_num : (0:ℝ)≤1/16).trans (hb i).1
  have hp0 := hp 0
  have hp1 := hp 1
  have hp2 := hp 2
  constructor
  · calc
      (1/16:ℝ)^3=(1/16)*(1/16)*(1/16) := by ring
      _ ≤ a 0*a 1*a 2 := by gcongr <;> first | positivity | exact (hb _).1
  · calc
      a 0*a 1*a 2≤(16*Real.cosh (1/4))*(16*Real.cosh (1/4))*(16*Real.cosh (1/4)) := by gcongr <;> first | positivity | exact (hb _).2
      _ = (16*Real.cosh (1/4))^3 := by ring

/-- The actual residual phase scale is uniformly comparable to the Gaussian AdmissibleShortHGaussianNormalized.center. -/
lemma residual_bounds {a : Fin 3→ℝ}(ha : a∈baseBox 2 (1/4)){z : Space 4}
    (hz : z∈BroadLogCutoffFamily.box){X : ℝ}(hX : 0<X) :
    lower*X≤(X*(a 0*a 1*a 2))*CubicPhaseMellin.ratio (expPoint z) ∧
      (X*(a 0*a 1*a 2))*CubicPhaseMellin.ratio (expPoint z)≤upper*X := by
  have hp := product_bounds ha
  have hr := ratio_bounds hz
  have hpr : 0≤a 0*a 1*a 2 := (by norm_num : (0:ℝ)≤(1/16)^3).trans hp.1
  constructor
  · calc
      lower*X=X*((1/16)^3)*(1/16) := by unfold lower;ring
      _ ≤ (X*(a 0*a 1*a 2))*CubicPhaseMellin.ratio (expPoint z) := by gcongr <;> linarith [hp.1,hp.2,hr.1,hr.2]
  · calc
      (X*(a 0*a 1*a 2))*CubicPhaseMellin.ratio (expPoint z)≤X*((16*Real.cosh (1/4))^3)*16 := by gcongr <;> linarith [hp.1,hp.2,hr.1,hr.2]
      _ = upper*X := by unfold upper;ring

lemma center_eq (q : ℕ)(v : DyadicTailSummation.Index)(k : Index 4) :
    AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k)=AdmissibleShortPhysicalBranches.physicalX q v k := by
  unfold AdmissibleShortHGaussianNormalized.center AdmissibleShortHGaussianGeometry.height base
    AdmissibleShortPhysicalBranches.physicalX AdmissibleShortPhysicalBranches.numerator
    AdmissibleShortPhysicalBranches.modulus TriplePhaseStationaryDyadic.heightScale
  simp only [Fin.prod_univ_succ]
  simp [NormalizedMinusEstimate.volumeScale,mul_assoc]

lemma center_lower {q K : ℕ}{T σ : ℝ}{v : DyadicTailSummation.Index}{e : Signs}{k : Index 4}
    (hk : k∈AdmissibleShortRetainedHSelection.selected q T K v e σ) :
    T/(32*Real.pi)≤AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k) := by
  rw [center_eq]
  exact le_of_not_gt (Finset.mem_filter.mp (AdmissibleShortRetainedHSelection.mem_selected.mp hk).1).2

/-- All actual support points have a nonnegative logarithmic Gaussian height on the selected branch. -/
lemma nonnegative_height {q : ℕ}[NeZero q]{K : ℕ}{T σ : ℝ}{v : DyadicTailSummation.Index}{e : Signs}{k : Index 4}
    (hT : 64*Real.pi≤T)(hk : k∈AdmissibleShortRetainedHSelection.selected q T K v e σ)
    {z : Space 4}(hz : z∈BroadLogCutoffFamily.box) :
    0≤Real.log (AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k))+z 3 := by
  have hX : 2≤AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k) :=
    (show (2:ℝ)≤T/(32*Real.pi) from (le_div_iff₀ (by positivity)).mpr (by nlinarith)).trans (center_lower hk)
  have hl : Real.log 2≤Real.log (AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k)) := Real.log_le_log (by norm_num) hX
  linarith [(hz 3).1]

/-- Exact physical inputs for the common Gaussian compact set and fixed residual-ratio constants. -/
lemma all_parameters {q : ℕ}[NeZero q]{K : ℕ}{T σ : ℝ}{v : DyadicTailSummation.Index}{e : Signs}{k : Index 4}
    (hT : 64*Real.pi≤T)(hk : k∈AdmissibleShortRetainedHSelection.selected q T K v e σ)
    (N : Fin 4→ℕ){z : Space 4}(hz : z∈tsupport (BroadUniformLogProfile.family.value (N,k))) :
    0≤Real.log (AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k))+z 3 ∧
      lower*AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k)≤AdmissibleShortRetainedHProfile.phaseScale q v e k σ*CubicPhaseMellin.ratio (expPoint z) ∧
      AdmissibleShortRetainedHProfile.phaseScale q v e k σ*CubicPhaseMellin.ratio (expPoint z)≤upper*AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k) ∧
      GaussianTransverseChart.scaled (stationary σ v.2 e (PhysicalProfileDyadic.scales k)) z∈parameterSet := by
  have hbox : z∈BroadLogCutoffFamily.box := BroadUniformLogProfile.family.support (N,k) hz
  have ha := (AdmissibleShortRetainedHSelection.mem_selected.mp hk).2
  obtain ⟨hl,hu⟩ := residual_bounds ha hbox (center_pos q v.2 _ (PhysicalProfileDyadic.scales_pos k))
  exact ⟨nonnegative_height hT hk hbox,hl,hu,parameters_mem ha hbox⟩

end DirichletWeylBound.AdmissibleShortRetainedHGeometry
