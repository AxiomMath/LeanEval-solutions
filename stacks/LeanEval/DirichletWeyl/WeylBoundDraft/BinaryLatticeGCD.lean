module

public import Mathlib.Data.Int.GCD
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Fintype.Fin

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryLatticeGCD

abbrev Nonzero := {n : Fin 2→ℤ // n≠0}
abbrev Primitive := {n : Fin 2→ℤ // Int.gcd (n 0) (n 1)=1}

lemma primitive_ne_zero (n : Primitive) : n.val≠0 := by
  intro h
  have := n.property
  simp only [h,Pi.zero_apply,Int.gcd_zero_left,Int.natAbs_zero] at this
  contradiction

/-- Multiply an actual primitive integer vector by a positive common divisor, retaining both signs. -/
def multiply (v : ℕ+ × Primitive) : Nonzero :=
  ⟨fun i=>(v.1:ℤ)*v.2.val i,by
    intro h
    apply primitive_ne_zero v.2
    funext i
    have hi := congrFun h i
    change (v.1:ℤ)*v.2.val i=0 at hi
    exact (mul_eq_zero.mp hi).resolve_left (by exact_mod_cast v.1.ne_zero)⟩

lemma gcd_multiply (v : ℕ+ × Primitive) :
    Int.gcd ((multiply v).val 0) ((multiply v).val 1)=(v.1:ℕ) := by
  simp only [multiply,Int.gcd_mul_left,v.2.property,mul_one,Int.natAbs_natCast]

lemma multiply_injective : Function.Injective multiply := by
  rintro ⟨k,n⟩ ⟨l,m⟩ h
  have hkl : k=l := by
    have h' := congrArg (fun v : Nonzero=>Int.gcd (v.val 0) (v.val 1)) h
    exact PNat.coe_injective ((gcd_multiply (k,n)).symm.trans (h'.trans (gcd_multiply (l,m))))
  subst l
  congr 1
  apply Subtype.ext
  funext i
  have hi := congrArg (fun v : Nonzero=>v.val i) h
  exact mul_left_cancel₀ (by exact_mod_cast k.ne_zero : (k:ℤ)≠0) hi

lemma multiply_surjective : Function.Surjective multiply := by
  intro n
  have hg : 0<Int.gcd (n.val 0) (n.val 1) := by
    apply Int.gcd_pos_iff.mpr
    by_contra h
    push Not at h
    apply n.property
    funext i
    fin_cases i
    · exact h.1
    · exact h.2
  obtain ⟨a,b,hab,ha,hb⟩ := Int.exists_gcd_one hg
  refine ⟨(⟨Int.gcd (n.val 0) (n.val 1),hg⟩,⟨![a,b],hab⟩),?_⟩
  apply Subtype.ext
  funext i
  fin_cases i
  · exact (mul_comm _ _).trans ha.symm
  · exact (mul_comm _ _).trans hb.symm

/-- Actual full nonzero lattice decomposition; no orientation or sign is discarded. -/
def equivalence : ℕ+ × Primitive ≃ Nonzero :=
  Equiv.ofBijective multiply ⟨multiply_injective,multiply_surjective⟩

end DirichletWeylBound.BinaryLatticeGCD
