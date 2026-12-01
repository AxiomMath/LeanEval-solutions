module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryTraceZero
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaIsotropicNormalForm
open Matrix TernaryTraceZero
open scoped MatrixGroups

lemma conjugate_upper {R : Type*} [CommRing R] (g : SL(2,R)) (t : R) :
    conjugate g ![0,t,0] = ![-g 0 0*g 1 0*t,g 0 0^2*t,-g 1 0^2*t] := by
  ext i
  fin_cases i <;> simp [conjugate]

/-- Every rational isotropic trace-zero vector lies on an integral cusp's nilpotent line. -/
lemma rational_normal_form (v : Fin 3 → ℚ) (hv : quadratic v=0) :
    ∃ σ : SL(2,ℤ), ∃ t : ℚ, v=conjugate (σ.map (Int.castRingHom ℚ)) ![0,t,0] := by
  by_cases hc : v 2=0
  · have ha : v 0=0 := by simpa [quadratic,hc] using hv
    refine ⟨1,v 1,?_⟩
    ext i
    fin_cases i <;> simp [conjugate,ha,hc]
  · let x : ℚ := v 0/v 2
    obtain ⟨σ,hσ0,hσ1⟩ := x.isCoprime_num_den.exists_SL2_col 0
    have hd : (x.den:ℚ)≠0 := Nat.cast_ne_zero.mpr x.den_nz
    have hx : (x.num:ℚ)/(x.den:ℚ)=v 0/v 2 := x.num_div_den
    have hrel : (x.num:ℚ)*v 2=(x.den:ℚ)*v 0 := by
      have h := (div_eq_div_iff hd hc).mp hx
      simpa only [mul_comm] using h
    have ha : v 0=(x.num:ℚ)*v 2/(x.den:ℚ) := (eq_div_iff hd).mpr (by nlinarith only [hrel])
    have hb : v 1=-(v 0)^2/v 2 := (eq_div_iff hc).mpr (by dsimp [quadratic] at hv;linarith only [hv])
    refine ⟨σ,-v 2/(x.den:ℚ)^2,?_⟩
    rw [conjugate_upper]
    ext i
    fin_cases i
    · simp [Matrix.SpecialLinearGroup.map_apply_coe,hσ0,hσ1]
      rw [ha]
      field_simp
    · simp [Matrix.SpecialLinearGroup.map_apply_coe,hσ0]
      rw [hb,ha]
      field_simp
    · simp [Matrix.SpecialLinearGroup.map_apply_coe,hσ1]
      field_simp

lemma rational_nonzero_normal_form (v : Fin 3 → ℚ) (hv : quadratic v=0) (hne : v≠0) :
    ∃ σ : SL(2,ℤ), ∃ t : ℚ, t≠0 ∧ v=conjugate (σ.map (Int.castRingHom ℚ)) ![0,t,0] := by
  obtain ⟨σ,t,ht⟩ := rational_normal_form v hv
  refine ⟨σ,t,?_,ht⟩
  intro h
  apply hne
  rw [ht,h]
  ext i
  fin_cases i <;> simp [conjugate]

end DirichletWeylBound.TernaryThetaIsotropicNormalForm
