module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaMajorant
public import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaCoercivity
open Matrix UpperHalfPlane TernaryTraceZero TernaryThetaMajorant Set
open scoped MatrixGroups

lemma continuous_majorant : Continuous (fun p : ℍ × (Fin 3→ℝ) => majorant p.1 p.2) := by
  have hg : Continuous (fun p : ℍ × (Fin 3→ℝ) => p.1.toSL2R⁻¹) :=
    (continuous_toSL2R.comp continuous_fst).inv
  have he (i j : Fin 2) : Continuous (fun p : ℍ × (Fin 3→ℝ) => p.1.toSL2R⁻¹ i j) :=
    (_root_.continuous_apply j).comp (Matrix.SpecialLinearGroup.continuous_apply _ hg i)
  have h00 := he 0 0
  have h01 := he 0 1
  have h10 := he 1 0
  have h11 := he 1 1
  change Continuous (fun p : ℍ × (Fin 3→ℝ) =>
    ((p.1.toSL2R⁻¹ 0 0*p.1.toSL2R⁻¹ 1 1+p.1.toSL2R⁻¹ 0 1*p.1.toSL2R⁻¹ 1 0)*p.2 0+
      p.1.toSL2R⁻¹ 0 1*p.1.toSL2R⁻¹ 1 1*p.2 2-p.1.toSL2R⁻¹ 0 0*p.1.toSL2R⁻¹ 1 0*p.2 1)^2+
    ((p.1.toSL2R⁻¹ 0 0^2*p.2 1-2*p.1.toSL2R⁻¹ 0 0*p.1.toSL2R⁻¹ 0 1*p.2 0-p.1.toSL2R⁻¹ 0 1^2*p.2 2)^2+
    (p.1.toSL2R⁻¹ 1 1^2*p.2 2+2*p.1.toSL2R⁻¹ 1 0*p.1.toSL2R⁻¹ 1 1*p.2 0-p.1.toSL2R⁻¹ 1 0^2*p.2 1)^2)/2)
  have hv (i : Fin 3) : Continuous (fun p : ℍ × (Fin 3→ℝ) => p.2 i) :=
    (continuous_apply i).comp continuous_snd
  have hA := (((h00.mul h11).add (h01.mul h10)).mul (hv 0)).add ((h01.mul h11).mul (hv 2))
  have hB := ((h00.pow 2).mul (hv 1)).sub (((((continuous_const (y:=(2:ℝ))).mul h00).mul h01).mul (hv 0)))
  have hC := ((h11.pow 2).mul (hv 2)).add (((((continuous_const (y:=(2:ℝ))).mul h10).mul h11).mul (hv 0)))
  exact ((hA.sub ((h00.mul h10).mul (hv 1))).pow 2).add
    ((((hB.sub ((h01.pow 2).mul (hv 2))).pow 2).add
      ((hC.sub ((h10.pow 2).mul (hv 1))).pow 2)).div_const 2)

lemma homogeneous (z : ℍ) (r : ℝ) (v : Fin 3→ℝ) : majorant z (r • v)=r^2*majorant z v := by
  simp [majorant,base,conjugate]
  ring

lemma normalized_mem_sphere {v : Fin 3→ℝ} (hv : v≠0) :
    ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Fin 3→ℝ) 1 := by
  rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Positive definiteness gives an actual uniform coercivity constant on every compact z-set. -/
lemma compact_lower {K : Set ℍ} (hK : IsCompact K) :
    ∃c : ℝ,0<c ∧ ∀z∈K,∀v : Fin 3→ℝ,c*‖v‖^2≤majorant z v := by
  let S : Set (ℍ × (Fin 3→ℝ)) := K ×ˢ Metric.sphere 0 1
  have hS : IsCompact S := hK.prod (isCompact_sphere 0 1)
  by_cases hne : S.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hS.exists_isMinOn hne continuous_majorant.continuousOn
    have hpv : p.2≠0 := by
      intro hz
      have hs := hp.2
      simp only [hz,Metric.mem_sphere,dist_self] at hs
      norm_num at hs
    refine ⟨majorant p.1 p.2,positive p.1 hpv,?_⟩
    intro z hz v
    by_cases hv : v=0
    · subst v
      simpa only [norm_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero] using nonneg z 0
    have hm : majorant p.1 p.2≤majorant z (‖v‖⁻¹ • v) :=
      @hmin (z,‖v‖⁻¹ • v) (show (z,‖v‖⁻¹ • v)∈S from ⟨hz,normalized_mem_sphere hv⟩)
    rw [homogeneous] at hm
    have hn : 0<‖v‖ := norm_pos_iff.mpr hv
    have hh := mul_le_mul_of_nonneg_right hm (sq_nonneg ‖v‖)
    have he : ‖v‖⁻¹^2*majorant z v*‖v‖^2=majorant z v := by field_simp
    rwa [he] at hh
  · refine ⟨1,zero_lt_one,?_⟩
    intro z hz v
    by_cases hv : v=0
    · subst v
      simpa only [norm_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero] using nonneg z 0
    exact False.elim (hne ⟨(z,‖v‖⁻¹ • v),hz,normalized_mem_sphere hv⟩)

/-- The same actual majorant also has a compact-uniform quadratic upper bound. -/
lemma compact_upper {K : Set ℍ} (hK : IsCompact K) :
    ∃C : ℝ,0<C ∧ ∀z∈K,∀v : Fin 3→ℝ,majorant z v≤C*‖v‖^2 := by
  let S : Set (ℍ × (Fin 3→ℝ)) := K ×ˢ Metric.sphere 0 1
  have hS : IsCompact S := hK.prod (isCompact_sphere 0 1)
  obtain ⟨C,hC⟩ := (hS.image continuous_majorant).bddAbove
  refine ⟨max C 0+1,by positivity,?_⟩
  intro z hz v
  by_cases hv : v=0
  · subst v
    rw [(zero_iff z 0).mpr rfl]
    positivity
  have hm : majorant z (‖v‖⁻¹ • v)≤max C 0+1 :=
    (hC ⟨(z,‖v‖⁻¹ • v),⟨hz,normalized_mem_sphere hv⟩,rfl⟩).trans (by linarith [le_max_left C 0])
  rw [homogeneous] at hm
  have hn : ‖v‖≠0 := norm_ne_zero_iff.mpr hv
  have hh := mul_le_mul_of_nonneg_right hm (sq_nonneg ‖v‖)
  have he : ‖v‖⁻¹^2*majorant z v*‖v‖^2=majorant z v := by field_simp
  rwa [he] at hh

end DirichletWeylBound.TernaryThetaCoercivity
