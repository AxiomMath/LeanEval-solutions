module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddVectorDecomposition
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddSourceLevel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaOddVectorSourceAction
open Matrix UpperHalfPlane CongruenceSubgroup TernaryTraceZero TernaryThetaInvariant
open TernaryThetaOddDiscriminant TernaryThetaOddCosetArithmetic TernaryThetaOddVectorKernel
open TernaryThetaOddVectorDecomposition TernaryThetaOddSourceLevel

/-- A fixed explicit principal source cover preserving each genuine discriminant class. -/
abbrev SourceGroup (N : ℕ) := Gamma (18*N)

def upper {N : ℕ} (g : SourceGroup N) : ℤ := g.val 0 1/(18*(N:ℤ))
def lower {N : ℕ} (g : SourceGroup N) : ℤ := g.val 1 0/(18*(N:ℤ))

lemma upper_mul {N : ℕ} (g : SourceGroup N) : 18*(N:ℤ)*upper g=g.val 0 1 := by
  have h := (Gamma_mem.mp g.property).2.1
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (g.val 0 1) (18*N)).mp h
  simpa only [Nat.cast_mul,Nat.cast_ofNat,upper,lower] using Int.mul_ediv_cancel' hd

lemma lower_mul {N : ℕ} (g : SourceGroup N) : 18*(N:ℤ)*lower g=g.val 1 0 := by
  have h := (Gamma_mem.mp g.property).2.2.1
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (g.val 1 0) (18*N)).mp h
  simpa only [Nat.cast_mul,Nat.cast_ofNat,upper,lower] using Int.mul_ediv_cancel' hd

/-- Literal matrix conjugation in actual auxiliary polar-dual integer coordinates. -/
def action {N : ℕ} (g : SourceGroup N) (v : Fin 3→ℤ) : Fin 3→ℤ :=
  ![(g.val 0 0*g.val 1 1+g.val 0 1*g.val 1 0)*v 0+
      6*g.val 0 1*g.val 1 1*v 2-108*g.val 0 0*lower g*v 1,
    g.val 0 0^2*v 1-6*(N:ℤ)^2*g.val 0 0*upper g*v 0-(N:ℤ)*g.val 0 1^2*v 2,
    g.val 1 1^2*v 2+6*(N:ℤ)*lower g*g.val 1 1*v 0-324*(N:ℤ)*lower g^2*v 1]

lemma realParameter_action {N : ℕ} [NeZero N] (g : SourceGroup N) (v : Fin 3→ℤ) :
    realParameter N (action g v)=conjugate (realMatrix g.val) (realParameter N v) := by
  have hN : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
  have hb : (g.val 0 1:ℝ)=18*(N:ℝ)*(upper g:ℝ) := by exact_mod_cast (upper_mul g).symm
  have hc : (g.val 1 0:ℝ)=18*(N:ℝ)*(lower g:ℝ) := by exact_mod_cast (lower_mul g).symm
  rw [realParameter_formula,realParameter_formula]
  funext i
  fin_cases i <;> simp [action,conjugate,realMatrix,SpecialLinearGroup.map_apply_coe,hb,hc] <;>
    field_simp [hN] <;> ring

lemma realParameter_injective (N : ℕ) [NeZero N] : Function.Injective (realParameter N) := by
  intro v w h
  apply TernaryThetaOddDual.parameter_injective N
  funext i
  have hi : (TernaryThetaOddDual.parameter N v i:ℝ)=(TernaryThetaOddDual.parameter N w i:ℝ) := congrFun h i
  exact_mod_cast hi

lemma action_one (N : ℕ) [NeZero N] (v : Fin 3→ℤ) : action (1:SourceGroup N) v=v := by
  apply realParameter_injective N
  rw [realParameter_action]
  have h : realMatrix (1:SourceGroup N).val=1 := map_one _
  rw [h,conjugate_one]

lemma action_mul {N : ℕ} [NeZero N] (g h : SourceGroup N) (v : Fin 3→ℤ) :
    action (g*h) v=action g (action h v) := by
  apply realParameter_injective N
  rw [realParameter_action,realParameter_action,realParameter_action]
  have hm : realMatrix (g*h).val=realMatrix g.val * realMatrix h.val := map_mul _ _ _
  rw [hm]
  exact conjugate_mul (realMatrix g.val) (realMatrix h.val) (realParameter N v)

lemma residue_action {N : ℕ} (g : SourceGroup N) (v : Fin 3→ℤ) :
    residue N (action g v)=residue N v := by
  have h18 := Gamma_mem.mp (gamma_reduce (dvd_mul_right 18 N) g.property)
  have hN := Gamma_mem.mp (gamma_reduce (dvd_mul_left N 18) g.property)
  apply Prod.ext
  · change ((action g v 0:ℤ):ZMod 18)=(v 0:ZMod 18)
    simp only [action,Matrix.cons_val_zero]
    push_cast
    rw [h18.1,h18.2.1,h18.2.2.1,h18.2.2.2]
    have h108 : (108:ZMod 18)=0 := by decide
    simp [h108]
  · apply Prod.ext <;> simp [residue,action,hN.1,hN.2.2.2]

end DirichletWeylBound.TernaryThetaOddVectorSourceAction
