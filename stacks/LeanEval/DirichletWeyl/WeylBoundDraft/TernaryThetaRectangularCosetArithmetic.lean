module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularDiscriminant

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaRectangularCosetArithmetic
open TernaryTraceZero TernaryThetaPolar TernaryThetaRectangularDual TernaryThetaRectangularDiscriminant

lemma quadratic_shift (A N : ℕ) [NeZero A] [NeZero N] (v w : Fin 3→ℤ) :
    quadratic (parameter A N (v+scale A N w))-quadratic (parameter A N v)=
      ((v 0*w 0+(A:ℤ)^2*w 0^2+v 1*w 2+v 2*w 1+(N:ℤ)*w 1*w 2:ℤ):ℚ) := by
  have hN : (N:ℚ)≠0 := by exact_mod_cast NeZero.ne N
  have hA : (A:ℚ)≠0 := by exact_mod_cast NeZero.ne A
  rw [quadratic_parameter,quadratic_parameter]
  change (((v 0+(2*(A:ℤ)^2)*w 0:ℤ):ℚ)^2/(4*(A:ℚ)^2)+
    ((v 1+(N:ℤ)*w 1:ℤ):ℚ)*((v 2+(N:ℤ)*w 2:ℤ):ℚ)/(N:ℚ))-
    ((v 0:ℚ)^2/(4*(A:ℚ)^2)+(v 1:ℚ)*(v 2:ℚ)/(N:ℚ))=_
  push_cast
  field_simp
  ring

lemma polar_shift (A N : ℕ) [NeZero A] [NeZero N] (v w u : Fin 3→ℤ) :
    polar (parameter A N (v+scale A N u)) (parameter A N w)-polar (parameter A N v) (parameter A N w)=
      ((u 0*w 0+u 1*w 2+u 2*w 1:ℤ):ℚ) := by
  rw [parameter_add,polar_add_left,add_sub_cancel_left,parameter_scale,polar_symm]
  rw [pairing_parameter]
  push_cast
  ring

lemma residue_eq_exists_shift (A N : ℕ) (v w : Fin 3→ℤ) (h : residue A N v=residue A N w) :
    ∃u : Fin 3→ℤ,v=w+scale A N u := by
  have hs : residue A N (v-w)=0 := by rw [map_sub,h,sub_self]
  obtain ⟨u,hu⟩ := (residue_zero_iff A N (v-w)).mp hs
  exact ⟨u,by rw [hu];abel⟩

lemma quadratic_residue_integral (A N : ℕ) [NeZero A] [NeZero N] (v w : Fin 3→ℤ)
    (h : residue A N v=residue A N w) :
    ∃m : ℤ,quadratic (parameter A N v)-quadratic (parameter A N w)=(m:ℚ) := by
  obtain ⟨u,rfl⟩ := residue_eq_exists_shift A N v w h
  exact ⟨_,quadratic_shift A N w u⟩

lemma polar_residue_integral (A N : ℕ) [NeZero A] [NeZero N] (v v' w w' : Fin 3→ℤ)
    (hv : residue A N v=residue A N v') (hw : residue A N w=residue A N w') :
    ∃m : ℤ,polar (parameter A N v) (parameter A N w)-polar (parameter A N v') (parameter A N w')=(m:ℚ) := by
  obtain ⟨a,rfl⟩ := residue_eq_exists_shift A N v v' hv
  obtain ⟨b,rfl⟩ := residue_eq_exists_shift A N w w' hw
  have h1 := polar_shift A N v' (w'+scale A N b) a
  have h2 := polar_shift A N w' v' b
  rw [polar_symm (parameter A N (w'+scale A N b)),polar_symm (parameter A N w')] at h2
  refine ⟨(a 0*(w'+scale A N b) 0+a 1*(w'+scale A N b) 2+a 2*(w'+scale A N b) 1)+
    (b 0*v' 0+b 1*v' 2+b 2*v' 1),?_⟩
  push_cast at h1 h2 ⊢
  linarith

abbrev ModOne := ℚ ⧸ AddSubgroup.zmultiples (1:ℚ)

def modOne (x : ℚ) : ModOne := QuotientAddGroup.mk x

lemma modOne_eq_of_integral_sub {x y : ℚ} (h : ∃m : ℤ,x-y=(m:ℚ)) : modOne x=modOne y := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  obtain ⟨m,hm⟩ := h
  rw [hm]
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨m,by simp⟩

/-- Concrete representatives of every actual discriminant coset. -/
def representative (A N : ℕ) (r : Residues A N) : Fin 3→ℤ :=
  ![(ZMod.cast r.1:ℤ),(ZMod.cast r.2.1:ℤ),(ZMod.cast r.2.2:ℤ)]

lemma residue_representative (A N : ℕ) (r : Residues A N) : residue A N (representative A N r)=r := by
  rcases r with ⟨a,b,c⟩
  simp [residue,representative]

/-- Quadratic form on the actual finite discriminant group, valued modulo integers. -/
def quadraticClass (A N : ℕ) (r : Residues A N) : ModOne :=
  modOne (quadratic (parameter A N (representative A N r)))

def pairingClass (A N : ℕ) (r s : Residues A N) : ModOne :=
  modOne (polar (parameter A N (representative A N r)) (parameter A N (representative A N s)))

lemma quadraticClass_residue (A N : ℕ) [NeZero A] [NeZero N] (v : Fin 3→ℤ) :
    quadraticClass A N (residue A N v)=modOne (quadratic (parameter A N v)) := by
  apply modOne_eq_of_integral_sub
  apply quadratic_residue_integral
  exact residue_representative A N (residue A N v)

lemma pairingClass_residue (A N : ℕ) [NeZero A] [NeZero N] (v w : Fin 3→ℤ) :
    pairingClass A N (residue A N v) (residue A N w)=modOne (polar (parameter A N v) (parameter A N w)) := by
  apply modOne_eq_of_integral_sub
  apply polar_residue_integral
  · exact residue_representative A N (residue A N v)
  · exact residue_representative A N (residue A N w)

lemma quadraticClass_formula (A N : ℕ) (r : Residues A N) :
    quadraticClass A N r=modOne ((representative A N r 0:ℚ)^2/(4*(A:ℚ)^2)+
      (representative A N r 1:ℚ)*(representative A N r 2:ℚ)/(N:ℚ)) := by
  rw [quadraticClass,quadratic_parameter]

lemma pairingClass_formula (A N : ℕ) (r s : Residues A N) :
    pairingClass A N r s=modOne ((representative A N r 0:ℚ)*(representative A N s 0:ℚ)/(2*(A:ℚ)^2)+
      ((representative A N r 1:ℚ)*(representative A N s 2:ℚ)+
        (representative A N r 2:ℚ)*(representative A N s 1:ℚ))/(N:ℚ)) := by
  rw [pairingClass,polar_parameter]

end DirichletWeylBound.TernaryThetaRectangularCosetArithmetic
