module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellDensitySupport
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellScalarCutoff

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SinhShellScaleSupport
open ProductMellin CubicPhaseMellin GaussianTransverseChart

/-- The two genuine positive logarithmic scaling factors are uniformly bounded on compact H support. -/
theorem exists_compact_bounds {K : Set (Space 4)}(hK : IsCompact K) : ∃C : ℝ,1≤C ∧
    ∀z∈K,Real.exp (z 3)≤C ∧ ratio (expPoint z)≤C := by
  have hr : ContDiff ℝ ∞ (fun z : Space 4=>ratio (expPoint z)) := by
    simp_rw [ratio_expPoint]
    exact (((contDiff_coordinate 0).add (contDiff_coordinate 1)).add (contDiff_coordinate 2)).sub
      (contDiff_coordinate 3) |>.neg.exp
  obtain ⟨C,hC,hb⟩ := CompactJetBounds.exists_jet_bound
    (((contDiff_coordinate 3).exp).prodMk hr) hK 0
  refine ⟨C,hC,?_⟩
  intro z hz
  have h := hb 0 le_rfl z hz
  simp only [norm_iteratedFDeriv_zero,Prod.norm_def,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),abs_of_pos (ratio_pos (expPoint_pos z))] at h
  exact ⟨(le_max_left _ _).trans h,(le_max_right _ _).trans h⟩

lemma parameter_product_lower {a : Fin 3→ℝ}(ha : a∈AdmissibleShortSinhShellSupport.parameterBox) :
    (1/4096:ℝ)≤a 0*a 1*a 2 := by
  have ha0 : 0≤a 0 := by linarith only [ha.1 0]
  have ha1 : 0≤a 1 := by linarith only [ha.1 1]
  have ha2 : 0≤a 2 := by linarith only [ha.1 2]
  calc
    (1/4096:ℝ)=(1/16)*(1/16)*(1/16) := by norm_num
    _ ≤ _ := by
      gcongr
      · exact ha.1 0
      · exact ha.1 1
      · exact ha.1 2

/-- Exact original arithmetic product under the moving logarithmic H coordinates. -/
lemma product_identity (u : ℝ)(a : Fin 3→ℝ)(z : Space 4) :
    (Real.exp u*(a 0*a 1*a 2))*ratio (expPoint z)=
      Real.exp (u+z 3)*(scaled a z 0*scaled a z 1*scaled a z 2) := by
  change (Real.exp u*(a 0*a 1*a 2))*ratio (expPoint z)=Real.exp (u+z 3)*
    ((a 0*Real.exp (-z 0))*(a 1*Real.exp (-z 1))*(a 2*Real.exp (-z 2)))
  rw [ratio_expPoint]
  simp only [linearRatio,neg_sub,Real.exp_sub,Real.exp_add,Real.exp_neg]
  ring

/-- Original retained support and X<=16T force both spectral shell scales to be at least one
once the original nearzero cutoff is chosen uniformly large on the compact broad H support. -/
theorem scales_of_support {C T X r R u U : ℝ}{a : Fin 3→ℝ}{z : Space 4}
    (hC : 1≤C)(hR : 8192*C≤R)(hX : 0<X)(hr : 0<r)(hXT : X≤16*T)
    (he : Real.exp u=X*r)(hU : U=Real.exp u*(a 0*a 1*a 2))
    (hz : Real.exp (z 3)≤C ∧ ratio (expPoint z)≤C)
    (ha : scaled a z∈AdmissibleShortSinhShellSupport.parameterBox)
    (hheight : R/2≤Real.exp (u+z 3)) : 1≤T*r ∧ 1≤U := by
  have hC0 : 0<C := lt_of_lt_of_le zero_lt_one hC
  have hT : 0<T := by linarith only [hX,hXT]
  have hh : Real.exp (u+z 3)≤16*C*(T*r) := by
    rw [Real.exp_add,he]
    calc
      _ ≤ (16*T)*r*C := by gcongr;exact hz.1
      _ = _ := by ring
  have hTr : 1≤T*r := by
    by_contra h
    have hlt := mul_lt_mul_of_pos_left (lt_of_not_ge h) (show 0<16*C by positivity)
    nlinarith only [hR,hheight,hh,hlt,hC0]
  have hp := parameter_product_lower ha
  have hid : U*ratio (expPoint z)=Real.exp (u+z 3)*(scaled a z 0*scaled a z 1*scaled a z 2) := by
    rw [hU,product_identity]
  have hU0 : 0<U := by
    have hm : 0<U*ratio (expPoint z) := by rw [hid];positivity
    exact pos_of_mul_pos_left hm (ratio_pos (expPoint_pos z)).le
  have hlow : Real.exp (u+z 3)/4096≤U*ratio (expPoint z) := by
    rw [hid]
    calc
      _ = Real.exp (u+z 3)*(1/4096) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le
  have hupp : U*ratio (expPoint z)≤U*C := mul_le_mul_of_nonneg_left hz.2 hU0.le
  refine ⟨hTr,?_⟩
  by_contra h
  have hlt := mul_lt_mul_of_pos_right (lt_of_not_ge h) hC0
  nlinarith only [hR,hheight,hlow,hupp,hlt]

end DirichletWeylBound.SinhShellScaleSupport
