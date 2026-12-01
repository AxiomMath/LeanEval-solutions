module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryTraceZero
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaLattice
open Matrix CongruenceSubgroup TernaryTraceZero
open scoped MatrixGroups

/-- Actual integral tracezero matrices whose lower-left entry is divisible by N. -/
def Lattice (N : ℕ) := {v : Fin 3→ℤ // (N:ℤ) ∣ v 2}

/-- The requested integral matrix [[a,b],[Nc,-a]]. -/
def parameter (N : ℕ) (v : Fin 3→ℤ) : Lattice N :=
  ⟨![v 0,v 1,(N:ℤ)*v 2],⟨v 2,rfl⟩⟩

lemma matrix_parameter (N : ℕ) (v : Fin 3→ℤ) :
    matrix (parameter N v).val=!![v 0,v 1;(N:ℤ)*v 2,-v 0] := rfl

lemma parameter_surjective (N : ℕ) : Function.Surjective (parameter N) := by
  intro v
  obtain ⟨c,hc⟩ := v.property
  refine ⟨![v.val 0,v.val 1,c],?_⟩
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [parameter,hc]

lemma parameter_injective (N : ℕ) [NeZero N] : Function.Injective (parameter N) := by
  intro v w h
  have hh := congrArg Subtype.val h
  have hN : (N:ℤ)≠0 := by exact_mod_cast NeZero.ne N
  funext i
  fin_cases i
  · exact congrFun hh 0
  · exact congrFun hh 1
  · apply mul_left_cancel₀ hN
    exact congrFun hh 2

/-- A genuine bijection with the integer triples, without identifying different level lattices. -/
def tripleEquiv (N : ℕ) [NeZero N] : (Fin 3→ℤ) ≃ Lattice N :=
  Equiv.ofBijective (parameter N) ⟨parameter_injective N,parameter_surjective N⟩

lemma lower_dvd {N : ℕ} (g : Gamma0 N) : (N:ℤ)∣g.val 1 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd (g.val 1 0) N).mp (Gamma0_mem.mp g.property)

lemma preserves {N : ℕ} (g : Gamma0 N) (v : Lattice N) :
    (N:ℤ) ∣ conjugate g.val v.val 2 := by
  obtain ⟨k,hk⟩ := lower_dvd g
  obtain ⟨c,hc⟩ := v.property
  refine ⟨g.val 1 1^2*c+2*k*g.val 1 1*v.val 0-(N:ℤ)*k^2*v.val 1,?_⟩
  change g.val 1 1^2*v.val 2+2*g.val 1 0*g.val 1 1*v.val 0-g.val 1 0^2*v.val 1=_
  rw [hk,hc]
  ring

def action {N : ℕ} (g : Gamma0 N) (v : Lattice N) : Lattice N :=
  ⟨conjugate g.val v.val,preserves g v⟩

lemma action_one {N : ℕ} (v : Lattice N) : action 1 v=v := by
  apply Subtype.ext
  exact conjugate_one v.val

lemma action_mul {N : ℕ} (g h : Gamma0 N) (v : Lattice N) :
    action (g*h) v=action g (action h v) := by
  apply Subtype.ext
  exact conjugate_mul g.val h.val v.val

/-- Actual bijective reindexing by arithmetic matrix conjugation. -/
def reindex {N : ℕ} (g : Gamma0 N) : Lattice N ≃ Lattice N where
  toFun := action g
  invFun := action g⁻¹
  left_inv v := by rw [←action_mul,inv_mul_cancel,action_one]
  right_inv v := by rw [←action_mul,mul_inv_cancel,action_one]

lemma matrix_action {N : ℕ} (g : Gamma0 N) (v : Lattice N) :
    matrix (action g v).val=(g.val : Matrix (Fin 2) (Fin 2) ℤ)*matrix v.val*(g.val⁻¹ : SL(2,ℤ)) :=
  matrix_conjugate g.val v.val

lemma quadratic_action {N : ℕ} (g : Gamma0 N) (v : Lattice N) :
    quadratic (action g v).val=quadratic v.val := quadratic_conjugate g.val v.val

end DirichletWeylBound.TernaryThetaLattice
