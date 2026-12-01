module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineSourceLattice
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineIndex
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularVectorSourceAction

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineSourceDual
open Matrix CongruenceSubgroup TernaryTraceZero TernaryThetaInvariant
open TernaryThetaAffineCoordinates TernaryThetaRectangularDiscriminant
open TernaryThetaRectangularVectorKernel TernaryThetaSelectedDilation
open TernaryThetaAffineSourceLattice (lower lower_mul integralAction)

/-- Physical dual coordinates of the SAME affine lattice. -/
def parameter (N : ℕ) (v : Fin 3→ℤ) : Fin 3→ℝ :=
  dilateVector (realParameter (width N) (period N) v)

lemma parameter_formula (N : ℕ) (v : Fin 3→ℤ) :
    parameter N v=![(v 0:ℝ)/(4*(N:ℝ)),(v 1:ℝ)/(2*(N:ℝ)),(v 2:ℝ)/2] := by
  rw [parameter,realParameter_formula]
  funext i
  fin_cases i <;> simp [dilateVector,width,period] <;> ring

lemma parameter_injective (N : ℕ) [NeZero N] : Function.Injective (parameter N) := by
  intro v w h
  have hN : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
  rw [parameter_formula,parameter_formula] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at h0 h1 h2
  funext i
  fin_cases i
  · exact_mod_cast (div_left_inj' (mul_ne_zero (by norm_num : (4:ℝ)≠0) hN)).mp h0
  · exact_mod_cast (div_left_inj' (mul_ne_zero (by norm_num : (2:ℝ)≠0) hN)).mp h1
  · exact_mod_cast (div_left_inj' (by norm_num : (2:ℝ)≠0)).mp h2

/-- Actual original Gamma0 conjugation in the physical dual's integral coordinates. -/
def action {N : ℕ} (g : Gamma0 N) (v : Fin 3→ℤ) : Fin 3→ℤ :=
  ![(g.val 0 0*g.val 1 1+g.val 0 1*g.val 1 0)*v 0+
      2*(N:ℤ)*g.val 0 1*g.val 1 1*v 2-2*g.val 0 0*g.val 1 0*v 1,
    g.val 0 0^2*v 1-g.val 0 0*g.val 0 1*v 0-(N:ℤ)*g.val 0 1^2*v 2,
    g.val 1 1^2*v 2+lower g*g.val 1 1*v 0-(N:ℤ)*lower g^2*v 1]

lemma action_add {N : ℕ} (g : Gamma0 N) (v w : Fin 3→ℤ) :
    action g (v+w)=action g v+action g w := by
  funext i
  fin_cases i <;> simp [action] <;> ring

lemma parameter_action {N : ℕ} [NeZero N] (g : Gamma0 N) (v : Fin 3→ℤ) :
    parameter N (action g v)=conjugate (realMatrix g.val) (parameter N v) := by
  have hN : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
  have hc : (g.val 1 0:ℝ)=(N:ℝ)*(lower g:ℝ) := by exact_mod_cast (lower_mul g).symm
  rw [parameter_formula,parameter_formula]
  funext i
  fin_cases i <;> simp [action,conjugate,realMatrix,SpecialLinearGroup.map_apply_coe,hc] <;>
    field_simp [hN]
  all_goals ring

lemma action_one (N : ℕ) [NeZero N] (v : Fin 3→ℤ) : action (1:Gamma0 N) v=v := by
  apply parameter_injective N
  rw [parameter_action]
  have h : realMatrix (1:Gamma0 N).val=1 := map_one _
  rw [h,conjugate_one]

lemma action_mul {N : ℕ} [NeZero N] (g h : Gamma0 N) (v : Fin 3→ℤ) :
    action (g*h) v=action g (action h v) := by
  apply parameter_injective N
  rw [parameter_action,parameter_action,parameter_action]
  have hm : realMatrix (g*h).val=realMatrix g.val*realMatrix h.val := map_mul _ _ _
  rw [hm,conjugate_mul]

/-- The actual physical integral lattice is preserved inside its polar dual. -/
lemma action_scale {N : ℕ} (g : Gamma0 N) (v : Fin 3→ℤ) :
    action g (scale (width N) (period N) v)=
      scale (width N) (period N) (integralAction g v) := by
  have hc := (lower_mul g).symm
  funext i
  fin_cases i <;> simp [action,scale,width,period,integralAction,hc] <;> ring

/-- Bijective action on actual dual coordinates; no quotient action is assumed. -/
def actionEquiv {N : ℕ} [NeZero N] (g : Gamma0 N) : (Fin 3→ℤ) ≃ (Fin 3→ℤ) where
  toFun := action g
  invFun := action g⁻¹
  left_inv v := by rw [←action_mul,inv_mul_cancel,action_one]
  right_inv v := by rw [←action_mul,mul_inv_cancel,action_one]

end DirichletWeylBound.TernaryThetaAffineSourceDual
