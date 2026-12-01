module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddDiscriminant

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaOddCosetArithmetic
open TernaryTraceZero TernaryThetaPolar TernaryThetaOddDual TernaryThetaOddDiscriminant

lemma quadratic_shift (N : ℕ) [NeZero N] (v w : Fin 3→ℤ) :
    quadratic (parameter N (v+scale N w))-quadratic (parameter N v)=
      ((v 0*w 0+9*w 0^2+v 1*w 2+v 2*w 1+(N:ℤ)*w 1*w 2:ℤ):ℚ) := by
  have hN : (N:ℚ)≠0 := by exact_mod_cast NeZero.ne N
  rw [quadratic_parameter,quadratic_parameter]
  change (((v 0+18*w 0:ℤ):ℚ)^2/36+
    ((v 1+(N:ℤ)*w 1:ℤ):ℚ)*((v 2+(N:ℤ)*w 2:ℤ):ℚ)/(N:ℚ))-
    ((v 0:ℚ)^2/36+(v 1:ℚ)*(v 2:ℚ)/(N:ℚ))=_
  push_cast
  field_simp
  ring

lemma polar_shift (N : ℕ) [NeZero N] (v w u : Fin 3→ℤ) :
    polar (parameter N (v+scale N u)) (parameter N w)-polar (parameter N v) (parameter N w)=
      ((u 0*w 0+u 1*w 2+u 2*w 1:ℤ):ℚ) := by
  rw [parameter_add,polar_add_left,add_sub_cancel_left,parameter_scale,polar_symm]
  rw [pairing_parameter]
  push_cast
  ring

lemma residue_eq_exists_shift (N : ℕ) (v w : Fin 3→ℤ) (h : residue N v=residue N w) :
    ∃u : Fin 3→ℤ,v=w+scale N u := by
  have hs : residue N (v-w)=0 := by rw [map_sub,h,sub_self]
  obtain ⟨u,hu⟩ := (residue_zero_iff N (v-w)).mp hs
  exact ⟨u,by rw [hu];abel⟩

lemma quadratic_residue_integral (N : ℕ) [NeZero N] (v w : Fin 3→ℤ)
    (h : residue N v=residue N w) :
    ∃m : ℤ,quadratic (parameter N v)-quadratic (parameter N w)=(m:ℚ) := by
  obtain ⟨u,rfl⟩ := residue_eq_exists_shift N v w h
  exact ⟨_,quadratic_shift N w u⟩

lemma polar_residue_integral (N : ℕ) [NeZero N] (v v' w w' : Fin 3→ℤ)
    (hv : residue N v=residue N v') (hw : residue N w=residue N w') :
    ∃m : ℤ,polar (parameter N v) (parameter N w)-polar (parameter N v') (parameter N w')=(m:ℚ) := by
  obtain ⟨a,rfl⟩ := residue_eq_exists_shift N v v' hv
  obtain ⟨b,rfl⟩ := residue_eq_exists_shift N w w' hw
  have h1 := polar_shift N v' (w'+scale N b) a
  have h2 := polar_shift N w' v' b
  rw [polar_symm (parameter N (w'+scale N b)),polar_symm (parameter N w')] at h2
  refine ⟨(a 0*(w'+scale N b) 0+a 1*(w'+scale N b) 2+a 2*(w'+scale N b) 1)+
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
def representative (N : ℕ) (r : Residues N) : Fin 3→ℤ :=
  ![(ZMod.cast r.1:ℤ),(ZMod.cast r.2.1:ℤ),(ZMod.cast r.2.2:ℤ)]

lemma residue_representative (N : ℕ) (r : Residues N) : residue N (representative N r)=r := by
  rcases r with ⟨a,b,c⟩
  simp [residue,representative]

/-- Quadratic form on the actual finite discriminant group, valued modulo integers. -/
def quadraticClass (N : ℕ) (r : Residues N) : ModOne :=
  modOne (quadratic (parameter N (representative N r)))

def pairingClass (N : ℕ) (r s : Residues N) : ModOne :=
  modOne (polar (parameter N (representative N r)) (parameter N (representative N s)))

lemma quadraticClass_residue (N : ℕ) [NeZero N] (v : Fin 3→ℤ) :
    quadraticClass N (residue N v)=modOne (quadratic (parameter N v)) := by
  apply modOne_eq_of_integral_sub
  apply quadratic_residue_integral
  exact residue_representative N (residue N v)

lemma pairingClass_residue (N : ℕ) [NeZero N] (v w : Fin 3→ℤ) :
    pairingClass N (residue N v) (residue N w)=modOne (polar (parameter N v) (parameter N w)) := by
  apply modOne_eq_of_integral_sub
  apply polar_residue_integral
  · exact residue_representative N (residue N v)
  · exact residue_representative N (residue N w)

lemma quadraticClass_formula (N : ℕ) (r : Residues N) :
    quadraticClass N r=modOne ((representative N r 0:ℚ)^2/36+
      (representative N r 1:ℚ)*(representative N r 2:ℚ)/(N:ℚ)) := by
  rw [quadraticClass,quadratic_parameter]

lemma pairingClass_formula (N : ℕ) (r s : Residues N) :
    pairingClass N r s=modOne ((representative N r 0:ℚ)*(representative N s 0:ℚ)/18+
      ((representative N r 1:ℚ)*(representative N s 2:ℚ)+
        (representative N r 2:ℚ)*(representative N s 1:ℚ))/(N:ℚ)) := by
  rw [pairingClass,polar_parameter]

end DirichletWeylBound.TernaryThetaOddCosetArithmetic
