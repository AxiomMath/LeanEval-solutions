module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaIsotropicNormalForm
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaEffectiveOrbits
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspStabilizer

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaNilpotentCusp
open Matrix UpperHalfPlane TernaryTraceZero TernaryThetaInvariant
open TernaryThetaIsotropicNormalForm TernaryThetaDiscriminant TernaryThetaCosetKernel
open TernaryThetaCosetArithmetic TernaryThetaDual
open scoped MatrixGroups

lemma real_conjugate (σ : SL(2,ℤ)) (v : Fin 3 → ℚ) :
    (fun i => ((conjugate (σ.map (Int.castRingHom ℚ)) v i:ℚ):ℝ)) =
      conjugate (realMatrix σ) (fun i => (v i:ℝ)) := by
  ext i
  fin_cases i <;> simp [conjugate,realMatrix,Matrix.SpecialLinearGroup.map_apply_coe,
    RingHom.mapMatrix_apply,Matrix.map_apply]

/-- Integral-cusp normal form for the actual rational coset point, including every shifted coset. -/
lemma point_normal_form (N : ℕ) [NeZero N] (r : Residues N) (w : Fin 3 → ℤ)
    (hq : quadratic (point N r w)=0) :
    ∃ σ : SL(2,ℤ), ∃ t : ℚ, point N r w=conjugate (realMatrix σ) ![0,(t:ℝ),0] := by
  let v := parameter N (representative N r+scale N w)
  have hq' : quadratic v=0 := by
    have hh : ((quadratic v:ℚ):ℝ)=0 := by
      simpa only [v,point,quadratic_realParameter] using hq
    exact_mod_cast hh
  obtain ⟨σ,t,ht⟩ := rational_normal_form v hq'
  refine ⟨σ,t,?_⟩
  have hh := congrArg (fun a : Fin 3 → ℚ => fun i => (a i:ℝ)) ht
  rw [real_conjugate] at hh
  have hc : (fun i => ((![0,t,0] i:ℚ):ℝ)) = ![0,(t:ℝ),0] := by
    ext i
    fin_cases i <;> simp
  rw [hc] at hh
  exact hh

lemma point_nonzero_normal_form (N : ℕ) [NeZero N] (r : Residues N) (w : Fin 3 → ℤ)
    (hq : quadratic (point N r w)=0) (hw : point N r w≠0) :
    ∃ σ : SL(2,ℤ), ∃ t : ℚ, t≠0 ∧ point N r w=conjugate (realMatrix σ) ![0,(t:ℝ),0] := by
  obtain ⟨σ,t,ht⟩ := point_normal_form N r w hq
  refine ⟨σ,t,?_,ht⟩
  intro h
  apply hw
  rw [ht,h]
  ext i
  fin_cases i <;> simp [conjugate]

/-- A nonzero nilpotent line is fixed by exactly the integral infinity stabilizer. -/
lemma fixes_upper_iff (g : SL(2,ℤ)) {t : ℝ} (ht : t≠0) :
    conjugate (realMatrix g) ![0,t,0] = ![0,t,0] ↔ g 1 0=0 := by
  constructor
  · intro h
    have hh := congrFun h 2
    rw [conjugate_upper] at hh
    have hc : -((g 1 0:ℤ):ℝ)^2*t=0 := by
      simpa [realMatrix,Matrix.SpecialLinearGroup.map_apply_coe,RingHom.mapMatrix_apply,Matrix.map_apply] using hh
    have hc' : ((g 1 0:ℤ):ℝ)^2=0 := neg_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right ht)
    exact_mod_cast (sq_eq_zero_iff.mp hc')
  · intro hg
    have hd : g 0 0*g 1 1=1 := by
      simpa only [Matrix.det_fin_two,hg,mul_zero,sub_zero] using g.property
    have hC : realMatrix g 1 0=0 := by
      change ((g 1 0:ℤ):ℝ)=0
      exact_mod_cast hg
    have hA : realMatrix g 0 0^2=1 := by
      change ((g 0 0:ℤ):ℝ)^2=1
      obtain ⟨ha,_⟩|⟨ha,_⟩ := Int.eq_one_or_neg_one_of_mul_eq_one' hd
      all_goals simp [ha]
    rw [conjugate_upper]
    ext i
    fin_cases i <;> simp [hC,hA]

lemma conjugate_injective (g : SL(2,ℝ)) : Function.Injective (conjugate g) := by
  intro v w h
  have hh := congrArg (conjugate g⁻¹) h
  simpa only [←conjugate_mul,inv_mul_cancel,conjugate_one] using hh

lemma fixes_conjugate_iff (σ g : SL(2,ℤ)) {t : ℝ} (ht : t≠0) :
    conjugate (realMatrix g) (conjugate (realMatrix σ) ![0,t,0]) =
      conjugate (realMatrix σ) ![0,t,0] ↔ (σ⁻¹*g*σ) 1 0=0 := by
  rw [←fixes_upper_iff (σ⁻¹*g*σ) ht]
  have he : realMatrix (σ⁻¹*g*σ) = (realMatrix σ)⁻¹*realMatrix g*realMatrix σ := by
    simp only [realMatrix,map_mul,map_inv]
  rw [he,conjugate_mul,conjugate_mul]
  constructor
  · intro h
    rw [h,←conjugate_mul,inv_mul_cancel,conjugate_one]
  · intro h
    apply conjugate_injective (realMatrix σ)⁻¹
    simpa only [←conjugate_mul,inv_mul_cancel,conjugate_one] using h

lemma fixes_cusp_iff (σ g : SL(2,ℤ)) {t : ℝ} (ht : t≠0) :
    conjugate (realMatrix g) (conjugate (realMatrix σ) ![0,t,0]) =
      conjugate (realMatrix σ) ![0,t,0] ↔
      Matrix.SpecialLinearGroup.mapGL ℝ g • CuspStabilizer.cusp σ = CuspStabilizer.cusp σ := by
  rw [fixes_conjugate_iff σ g ht,←CuspStabilizer.infinity_iff,
    CuspStabilizer.fixes_conjugate_iff]

end DirichletWeylBound.TernaryThetaNilpotentCusp
