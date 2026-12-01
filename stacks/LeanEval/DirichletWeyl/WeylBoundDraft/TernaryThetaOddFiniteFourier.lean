module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddPoisson
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetTranslation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaOddFiniteFourier
open TernaryThetaOddPoisson TernaryThetaOddFinite TernaryThetaCosetTranslation

lemma val_zero : (0:ZMod 3).val=0 := by decide
lemma val_one : (1:ZMod 3).val=1 := by decide
lemma val_two : (2:ZMod 3).val=2 := by decide
lemma sign_zero : sign (0:ZMod 3)=0 := by
  simp only [sign,ite_eq_right (by decide : (0:ZMod 3)≠1),ite_eq_right (by decide : (0:ZMod 3)≠ -1)]
lemma sign_one : sign (1:ZMod 3)=1 := by simp [sign]
lemma sign_two : sign (2:ZMod 3)= -1 := by
  simp only [sign,ite_eq_right (by decide : (2:ZMod 3)≠1),ite_eq_left (by decide : (2:ZMod 3)= -1)]

lemma sum_three (f : ZMod 3 → ℂ) : ∑r,f r=f 0+f 1+f 2 := by
  have hu : (Finset.univ : Finset (ZMod 3))={0,1,2} := by decide
  have h0 : (0:ZMod 3)∉({1,2}:Finset (ZMod 3)) := by decide
  have h1 : (1:ZMod 3)∉({2}:Finset (ZMod 3)) := by decide
  rw [hu,Finset.sum_insert h0,Finset.sum_insert h1,Finset.sum_singleton]
  ring

lemma finiteFactor_difference (N : ℕ) (m : Fin 3 → ℤ) :
    finiteFactor N m=e ((m 0:ℝ)/3)-e (-(m 0:ℝ)/3) := by
  rw [finiteFactor_formula]
  have he (r : ZMod 3) : Complex.exp (2*Real.pi*Complex.I*((r.val:ℝ)*(m 0:ℝ)/3))=
      e ((r.val:ℝ)*(m 0:ℝ)/3) := by
    unfold e
    congr 1
    push_cast
    ring
  simp_rw [he]
  rw [sum_three]
  rw [sign_zero,sign_one,sign_two,val_zero,val_one,val_two]
  norm_num
  have hphase : e (2*(m 0:ℝ)/3)=e (-(m 0:ℝ)/3) :=
    e_eq_of_integral_sub ⟨m 0,by ring⟩
  rw [hphase]
  ring

lemma phase_reduce (n : ℤ) : e ((n:ℝ)/3)=e (((n:ZMod 3).val:ℝ)/3) := by
  apply e_eq_of_integral_sub
  refine ⟨n/3,?_⟩
  have h := Int.emod_add_mul_ediv n 3
  have hv := ZMod.val_intCast (n:=3) n
  norm_num only [Nat.cast_ofNat] at hv
  rw [←hv] at h
  have hh : (((n:ZMod 3).val:ℝ)+3*(n/3:ℤ))=(n:ℝ) := by exact_mod_cast h
  linarith

lemma negative_phase_reduce (n : ℤ) : e (-(n:ℝ)/3)=e (-((n:ZMod 3).val:ℝ)/3) := by
  apply e_eq_of_integral_sub
  refine ⟨-(n/3),?_⟩
  have h := Int.emod_add_mul_ediv n 3
  have hv := ZMod.val_intCast (n:=3) n
  norm_num only [Nat.cast_ofNat] at hv
  rw [←hv] at h
  have hh : (((n:ZMod 3).val:ℝ)+3*(n/3:ℤ))=(n:ℝ) := by exact_mod_cast h
  push_cast
  linarith

lemma cubic_factor (r : ZMod 3) :
    e ((r.val:ℝ)/3)-e (-(r.val:ℝ)/3)=(e (1/3)-e (-1/3))*(sign r:ℂ) := by
  have hp : e (2/3)=e (-(1/3)) := e_eq_of_integral_sub ⟨1,by norm_num⟩
  have hm : e (-(2/3))=e (1/3) := e_eq_of_integral_sub ⟨-1,by norm_num⟩
  have hr : r=0 ∨ r=1 ∨ r=2 := by
    have h : ∀r : ZMod 3,r=0 ∨ r=1 ∨ r=2 := by decide
    exact h r
  rcases hr with rfl|rfl|rfl
  · rw [val_zero,sign_zero];norm_num
  · rw [val_one,sign_one];norm_num
  · rw [val_two,sign_two]
    norm_num
    rw [hp,hm]

lemma phase_euler (x : ℝ) : e x=(Real.cos (2*Real.pi*x):ℂ)+(Real.sin (2*Real.pi*x):ℂ)*Complex.I := by
  unfold e
  rw [Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]

lemma cubic_constant : e (1/3)-e (-1/3)=Complex.I*(Real.sqrt 3:ℂ) := by
  have hs : Real.sin (2*Real.pi/3)=Real.sqrt 3/2 := by
    rw [show 2*Real.pi/3=Real.pi-Real.pi/3 by ring,Real.sin_pi_sub,Real.sin_pi_div_three]
  simp only [phase_euler]
  simp_rw [show 2*Real.pi*(1/3:ℝ)=2*Real.pi/3 by ring,
    show 2*Real.pi*(-1/3:ℝ)= -(2*Real.pi/3) by ring]
  simp only [Real.cos_neg,Real.sin_neg,hs,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_ofNat]
  ring

/-- Exact auxiliary-prime finite Fourier multiplier of the actual odd finite test. -/
lemma finiteFactor_evaluation (N : ℕ) (m : Fin 3 → ℤ) :
    finiteFactor N m=Complex.I*(Real.sqrt 3:ℂ)*(sign (m 0:ZMod 3):ℂ) := by
  rw [finiteFactor_difference,phase_reduce,negative_phase_reduce,cubic_factor,cubic_constant]

end DirichletWeylBound.TernaryThetaOddFiniteFourier
