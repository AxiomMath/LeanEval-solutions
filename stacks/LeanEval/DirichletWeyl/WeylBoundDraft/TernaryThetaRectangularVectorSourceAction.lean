module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularVectorDecomposition
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddSourceLevel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRectangularVectorSourceAction
open Matrix UpperHalfPlane CongruenceSubgroup TernaryTraceZero TernaryThetaInvariant
open TernaryThetaRectangularDiscriminant TernaryThetaRectangularCosetArithmetic
open TernaryThetaRectangularVectorKernel TernaryThetaRectangularVectorDecomposition
open TernaryThetaOddSourceLevel

/-- A principal source group preserving every actual rectangular discriminant component. -/
abbrev SourceGroup (A N : ℕ) := Gamma (2*A^2*N)

def upper {A N : ℕ} (g : SourceGroup A N) : ℤ := g.val 0 1/(2*(A:ℤ)^2*(N:ℤ))
def lower {A N : ℕ} (g : SourceGroup A N) : ℤ := g.val 1 0/(2*(A:ℤ)^2*(N:ℤ))

lemma upper_mul {A N : ℕ} (g : SourceGroup A N) : 2*(A:ℤ)^2*(N:ℤ)*upper g=g.val 0 1 := by
  have h := (Gamma_mem.mp g.property).2.1
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (g.val 0 1) (2*A^2*N)).mp h
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,upper] using Int.mul_ediv_cancel' hd

lemma lower_mul {A N : ℕ} (g : SourceGroup A N) : 2*(A:ℤ)^2*(N:ℤ)*lower g=g.val 1 0 := by
  have h := (Gamma_mem.mp g.property).2.2.1
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (g.val 1 0) (2*A^2*N)).mp h
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,lower] using Int.mul_ediv_cancel' hd

/-- Literal matrix conjugation in the actual polar-dual integer coordinates. -/
def action {A N : ℕ} (g : SourceGroup A N) (v : Fin 3→ℤ) : Fin 3→ℤ :=
  ![(g.val 0 0*g.val 1 1+g.val 0 1*g.val 1 0)*v 0+
      2*(A:ℤ)*g.val 0 1*g.val 1 1*v 2-(2*(A:ℤ)^2)*(2*(A:ℤ))*g.val 0 0*lower g*v 1,
    g.val 0 0^2*v 1-2*(A:ℤ)*(N:ℤ)^2*g.val 0 0*upper g*v 0-(N:ℤ)*g.val 0 1^2*v 2,
    g.val 1 1^2*v 2+2*(A:ℤ)*(N:ℤ)*lower g*g.val 1 1*v 0-4*(A:ℤ)^4*(N:ℤ)*lower g^2*v 1]

lemma realParameter_action {A N : ℕ} [NeZero A] [NeZero N] (g : SourceGroup A N) (v : Fin 3→ℤ) :
    realParameter A N (action g v)=conjugate (realMatrix g.val) (realParameter A N v) := by
  have hN : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
  have hA : (A:ℝ)≠0 := by exact_mod_cast NeZero.ne A
  have hb : (g.val 0 1:ℝ)=2*(A:ℝ)^2*(N:ℝ)*(upper g:ℝ) := by exact_mod_cast (upper_mul g).symm
  have hc : (g.val 1 0:ℝ)=2*(A:ℝ)^2*(N:ℝ)*(lower g:ℝ) := by exact_mod_cast (lower_mul g).symm
  rw [realParameter_formula,realParameter_formula]
  funext i
  fin_cases i <;> simp [action,conjugate,realMatrix,SpecialLinearGroup.map_apply_coe,hb,hc] <;>
    field_simp [hN,hA]
  all_goals ring

lemma realParameter_injective (A N : ℕ) [NeZero A] [NeZero N] : Function.Injective (realParameter A N) := by
  intro v w h
  apply TernaryThetaRectangularDual.parameter_injective A N
  funext i
  have hi : (TernaryThetaRectangularDual.parameter A N v i:ℝ)=
      (TernaryThetaRectangularDual.parameter A N w i:ℝ) := congrFun h i
  exact_mod_cast hi

lemma action_one (A N : ℕ) [NeZero A] [NeZero N] (v : Fin 3→ℤ) : action (1:SourceGroup A N) v=v := by
  apply realParameter_injective A N
  rw [realParameter_action]
  have h : realMatrix (1:SourceGroup A N).val=1 := map_one _
  rw [h,conjugate_one]

lemma action_mul {A N : ℕ} [NeZero A] [NeZero N] (g h : SourceGroup A N) (v : Fin 3→ℤ) :
    action (g*h) v=action g (action h v) := by
  apply realParameter_injective A N
  rw [realParameter_action,realParameter_action,realParameter_action]
  have hm : realMatrix (g*h).val=realMatrix g.val * realMatrix h.val := map_mul _ _ _
  rw [hm]
  exact conjugate_mul (realMatrix g.val) (realMatrix h.val) (realParameter A N v)

lemma residue_action {A N : ℕ} (g : SourceGroup A N) (v : Fin 3→ℤ) :
    residue A N (action g v)=residue A N v := by
  have hAA := Gamma_mem.mp (gamma_reduce (dvd_mul_right (2*A^2) N) g.property)
  have hN := Gamma_mem.mp (gamma_reduce (dvd_mul_left N (2*A^2)) g.property)
  apply Prod.ext
  · change ((action g v 0:ℤ):ZMod (2*A^2))=(v 0:ZMod (2*A^2))
    simp only [action,Matrix.cons_val_zero]
    push_cast
    rw [hAA.1,hAA.2.1,hAA.2.2.1,hAA.2.2.2]
    have hz : (2:ZMod (2*A^2))*(A:ZMod (2*A^2))^2=0 := by
      exact_mod_cast ZMod.natCast_self (2*A^2)
    simp [hz]
  · apply Prod.ext <;> simp [residue,action,hN.1,hN.2.2.2]

end DirichletWeylBound.TernaryThetaRectangularVectorSourceAction
