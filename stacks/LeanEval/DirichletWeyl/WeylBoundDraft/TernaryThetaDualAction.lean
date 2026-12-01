module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaInvariant

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaDualAction
open Matrix UpperHalfPlane CongruenceSubgroup TernaryTraceZero
open TernaryThetaDual TernaryThetaDiscriminant TernaryThetaCosetKernel TernaryThetaInvariant
open scoped MatrixGroups

/-- The integral lower-left quotient of the actual congruence matrix. -/
def lower {N : ℕ} (g : Gamma0 N) : ℤ := g.val 1 0 / (N:ℤ)

lemma lower_mul {N : ℕ} (g : Gamma0 N) : (N:ℤ)*lower g=g.val 1 0 := by
  exact Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp g.property)

/-- Actual dual coordinates under literal matrix conjugation. -/
def action {N : ℕ} (g : Gamma0 N) (v : Fin 3→ℤ) : Fin 3→ℤ :=
  ![(g.val 0 0*g.val 1 1+g.val 0 1*g.val 1 0)*v 0+
      2*g.val 0 1*g.val 1 1*v 2-2*g.val 0 0*lower g*v 1,
    g.val 0 0^2*v 1-(N:ℤ)*g.val 0 0*g.val 0 1*v 0-(N:ℤ)*g.val 0 1^2*v 2,
    g.val 1 1^2*v 2+g.val 1 0*g.val 1 1*v 0-(N:ℤ)*lower g^2*v 1]

lemma realParameter_action {N : ℕ} [NeZero N] (g : Gamma0 N) (v : Fin 3→ℤ) :
    realParameter N (action g v)=conjugate (realMatrix g.val) (realParameter N v) := by
  have hN : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
  have hc : (g.val 1 0:ℝ)=(N:ℝ)*(lower g:ℝ) := by exact_mod_cast (lower_mul g).symm
  rw [realParameter_formula,realParameter_formula]
  funext i
  fin_cases i <;> simp [action,conjugate,realMatrix,SpecialLinearGroup.map_apply_coe,hc] <;>
    field_simp [hN]

lemma realParameter_injective (N : ℕ) [NeZero N] : Function.Injective (realParameter N) := by
  intro v w h
  apply parameter_injective N
  funext i
  have hi : (parameter N v i:ℝ)=(parameter N w i:ℝ) := congrFun h i
  exact_mod_cast hi

lemma action_one (N : ℕ) [NeZero N] (v : Fin 3→ℤ) : action (1:Gamma0 N) v=v := by
  apply realParameter_injective N
  rw [realParameter_action]
  have h : realMatrix (1:Gamma0 N).val=1 := map_one _
  rw [h,conjugate_one]

lemma action_mul {N : ℕ} [NeZero N] (g h : Gamma0 N) (v : Fin 3→ℤ) :
    action (g*h) v=action g (action h v) := by
  apply realParameter_injective N
  rw [realParameter_action,realParameter_action,realParameter_action]
  have hm : realMatrix (g*h).val=realMatrix g.val * realMatrix h.val := map_mul _ _ _
  rw [hm]
  exact conjugate_mul (realMatrix g.val) (realMatrix h.val) (realParameter N v)

lemma residue_action {N : ℕ} (g : Gamma0 N) (v : Fin 3→ℤ) :
    residue N (action g v)=((v 0:ZMod 2),
      (g.val 0 0:ZMod N)^2*(v 1:ZMod N),(g.val 1 1:ZMod N)^2*(v 2:ZMod N)) := by
  have hd : g.val 0 0*g.val 1 1-g.val 0 1*g.val 1 0=1 := by simpa only [Matrix.det_fin_two] using g.val.det_coe
  have hd' : g.val 0 0*g.val 1 1+g.val 0 1*g.val 1 0=1+2*(g.val 0 1*g.val 1 0) := by omega
  have hc : (g.val 1 0:ZMod N)=0 := g.property
  apply Prod.ext
  · change ((action g v 0:ℤ):ZMod 2)=(v 0:ZMod 2)
    simp only [action,Matrix.cons_val_zero]
    rw [hd']
    push_cast
    rw [show (2:ZMod 2)=0 by decide]
    simp
  · apply Prod.ext <;> simp [residue,action,hc]

/-- Principal congruence matrices are actual level-N matrices. -/
def principal {N : ℕ} (g : Gamma N) : Gamma0 N :=
  ⟨g.val,(Gamma_mem.mp g.property).2.2.1⟩

lemma residue_principal {N : ℕ} (g : Gamma N) (v : Fin 3→ℤ) :
    residue N (action (principal g) v)=residue N v := by
  rw [residue_action]
  have hg := Gamma_mem.mp g.property
  simp [principal,residue,hg.1,hg.2.2.2]

end DirichletWeylBound.TernaryThetaDualAction
