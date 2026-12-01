module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellScaleSupport
public import LeanEval.DirichletWeyl.WeylBoundDraft.CubicShellScale

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.SinhShellArithmeticScale
open ProductMellin GaussianTransverseChart AdmissibleShortSinhShellSupport

/-- Original stationary parameters have a uniformly positive and finite product whenever their
actual moving parameters meet theta support in a fixed compact broad logarithmic H set. -/
theorem exists_product_bounds {K : Set (Space 4)}(hK : IsCompact K) : ∃B : ℝ,1≤B ∧
    ∀z∈K,∀a : Fin 3→ℝ,scaled a z∈parameterBox → 1/B≤a 0*a 1*a 2 ∧ a 0*a 1*a 2≤B := by
  let f : (Fin 3→ℝ)×Space 4→ℝ := fun p=>(p.1 0*p.1 1*p.1 2)*Real.exp (p.2 0+p.2 1+p.2 2)
  have hcoords (i : Fin 4) := (contDiff_coordinate i).continuous.comp (continuous_snd : Continuous (fun p : (Fin 3→ℝ)×Space 4=>p.2))
  have hf : Continuous f := by
    exact (((continuous_apply 0).comp continuous_fst |>.mul ((continuous_apply 1).comp continuous_fst)).mul
      ((continuous_apply 2).comp continuous_fst)).mul (Real.continuous_exp.comp (((hcoords 0).add (hcoords 1)).add (hcoords 2)))
  have hpos (p : (Fin 3→ℝ)×Space 4)(hp : p∈parameterBox×ˢ K) : 0<f p := by
    have hh := SinhShellScaleSupport.parameter_product_lower hp.1
    exact mul_pos (by linarith only [hh]) (Real.exp_pos _)
  have hh : ContinuousOn (fun p : (Fin 3→ℝ)×Space 4=>(f p,(f p)⁻¹)) (parameterBox×ˢ K) :=
    hf.continuousOn.prodMk (hf.continuousOn.inv₀ (fun p hp=>(hpos p hp).ne'))
  obtain ⟨C,hC⟩ := (compact_parameterBox.prod hK).exists_bound_of_continuousOn hh
  let B := |C|+1
  have hB : 1≤B := by dsimp [B];linarith only [abs_nonneg C]
  have hCB : C≤B := by dsimp [B];linarith only [le_abs_self C]
  refine ⟨B,hB,?_⟩
  intro z hz a ha
  have he : f (scaled a z,z)=a 0*a 1*a 2 := by
    change ((a 0*Real.exp (-z 0))*(a 1*Real.exp (-z 1))*(a 2*Real.exp (-z 2)))*Real.exp (z 0+z 1+z 2)=_
    simp only [Real.exp_add,Real.exp_neg]
    field_simp
  have h := (hC (scaled a z,z) ⟨ha,hz⟩).trans hCB
  have hp := hpos (scaled a z,z) ⟨ha,hz⟩
  have hp' : 0<a 0*a 1*a 2 := by rwa [he] at hp
  simp only [Prod.norm_def,Real.norm_eq_abs,he,abs_of_pos hp',abs_of_pos (inv_pos.mpr hp')] at h
  refine ⟨?_,(le_max_left _ _).trans h⟩
  have hi := (le_max_right _ _).trans h
  have hl : 1≤B*(a 0*a 1*a 2) := (div_le_iff₀ hp').mp (by simpa only [one_div] using hi)
  exact (div_le_iff₀ (by linarith only [hB] : 0<B)).mpr (by nlinarith only [hl])

/-- Both actual scales are uniformly comparable to Tr on original theta/broad support and the
literal MINUS resonance range. U_phase=x/r² remains distinct from U_arith=x^(1/3)T^(2/3). -/
theorem exists_comparison {K : Set (Space 4)}(hK : IsCompact K) : ∃L : ℝ,1≤L ∧
    ∀z∈K,∀a : Fin 3→ℝ,scaled a z∈parameterBox → ∀T X r x : ℝ,
      0<T → 0<r → T/(64*Real.pi)≤X → X≤16*T → 0<x → x=X*r^3*(a 0*a 1*a 2) →
      (T*r/L≤x/r^2 ∧ x/r^2≤L*(T*r)) ∧
      (T*r/L≤x^(1/3:ℝ)*T^(2/3:ℝ) ∧ x^(1/3:ℝ)*T^(2/3:ℝ)≤L*(T*r)) := by
  obtain ⟨B,hB,hb⟩ := exists_product_bounds hK
  let L := 64*Real.pi*B
  have hB0 : 0<B := lt_of_lt_of_le zero_lt_one hB
  have hL : 1≤L := by dsimp [L];nlinarith [Real.pi_gt_three]
  refine ⟨L,hL,?_⟩
  intro z hz a ha T X r x hT hr hXlo hXhi hx hscale
  have hp := hb z hz a ha
  have hX : 0<X := (by positivity : 0<T/(64*Real.pi)).trans_le hXlo
  have hprod : 0<a 0*a 1*a 2 := (by positivity : 0<1/B).trans_le hp.1
  have he : x/r^2=X*r*(a 0*a 1*a 2) := by rw [hscale];field_simp
  have hlo : T*r/L≤x/r^2 := by
    rw [he]
    calc
      _ = (T/(64*Real.pi))*r*(1/B) := by dsimp [L];ring
      _ ≤ _ := by gcongr;exact hp.1
  have hhi : x/r^2≤L*(T*r) := by
    rw [he]
    calc
      _ ≤ (16*T)*r*B := by gcongr;exact hp.2
      _ ≤ _ := by dsimp [L];nlinarith [Real.pi_gt_three,mul_pos (mul_pos hT hr) hB0]
  exact ⟨⟨hlo,hhi⟩,CubicShellScale.compare hx hT hr hL hlo hhi⟩

end DirichletWeylBound.SinhShellArithmeticScale
