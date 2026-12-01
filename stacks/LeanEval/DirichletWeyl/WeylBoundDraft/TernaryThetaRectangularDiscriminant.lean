module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularDual

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaRectangularDiscriminant
open TernaryThetaPolar TernaryThetaRectangularDual

abbrev Residues (A N : ℕ) := ZMod (2*A^2) × ZMod N × ZMod N

def residue (A N : ℕ) : (Fin 3→ℤ) →+ Residues A N where
  toFun v := ((v 0:ZMod (2*A^2)),(v 1:ZMod N),(v 2:ZMod N))
  map_zero' := by simp
  map_add' v w := by simp

lemma residue_surjective (A N : ℕ) : Function.Surjective (residue A N) := by
  rintro ⟨r,s,t⟩
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective r
  obtain ⟨b,hb⟩ := ZMod.intCast_surjective s
  obtain ⟨c,hc⟩ := ZMod.intCast_surjective t
  exact ⟨![a,b,c],by simp [residue,ha,hb,hc]⟩

/-- Coordinate inclusion of the integral lattice into its genuine polar dual. -/
def scale (A N : ℕ) : (Fin 3→ℤ) →+ (Fin 3→ℤ) where
  toFun v := ![(2*(A:ℤ)^2)*v 0,(N:ℤ)*v 1,(N:ℤ)*v 2]
  map_zero' := by ext i;fin_cases i <;> simp
  map_add' v w := by ext i;fin_cases i <;> simp [mul_add]

lemma residue_zero_iff (A N : ℕ) (v : Fin 3→ℤ) :
    residue A N v=0 ↔ ∃w : Fin 3→ℤ,scale A N w=v := by
  constructor
  · intro h
    have h0 : (v 0:ZMod (2*A^2))=0 := congrArg Prod.fst h
    have h1 : (v 1:ZMod N)=0 := congrArg (fun p : Residues A N => p.2.1) h
    have h2 : (v 2:ZMod N)=0 := congrArg (fun p : Residues A N => p.2.2) h
    obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (v 0) (2*A^2)).mp h0
    obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (v 1) N).mp h1
    obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (v 2) N).mp h2
    refine ⟨![a,b,c],?_⟩
    funext i
    fin_cases i <;> simp [scale,ha,hb,hc]
  · rintro ⟨w,rfl⟩
    simp [residue,scale]
    rw [show (2*(A:ZMod (2*A^2))^2)=0 by
      have h : (((2*A^2:ℕ):ZMod (2*A^2)))=0 := by simp
      simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using h,zero_mul]

lemma parameter_scale (A N : ℕ) [NeZero A] [NeZero N] (v : Fin 3→ℤ) :
    parameter A N (scale A N v)=TernaryThetaRectangularDual.embed A N (fun i => (v i:ℚ)) := by
  have hN : (N:ℚ)≠0 := by exact_mod_cast NeZero.ne N
  have hA : (A:ℚ)≠0 := by exact_mod_cast NeZero.ne A
  funext i
  fin_cases i <;> simp [parameter,scale,TernaryThetaRectangularDual.embed,hN]
  field_simp

/-- Residues computed from an actual dual matrix through its proven integral coordinates. -/
def dualResidue (A N : ℕ) [NeZero A] [NeZero N] : dual A N →+ Residues A N :=
  (residue A N).comp (dualEquiv A N).symm.toAddMonoidHom

lemma dualResidue_parameter (A N : ℕ) [NeZero A] [NeZero N] (v : Fin 3→ℤ) :
    dualResidue A N (dualEquiv A N v)=residue A N v := by simp [dualResidue]

lemma dualResidue_surjective (A N : ℕ) [NeZero A] [NeZero N] : Function.Surjective (dualResidue A N) := by
  intro r
  obtain ⟨v,hv⟩ := residue_surjective A N r
  exact ⟨dualEquiv A N v,by rw [dualResidue_parameter,hv]⟩

/-- The actual integral sublattice inside the dual, characterized below by literal matrix entries. -/
def integralInDual (A N : ℕ) [NeZero A] [NeZero N] : AddSubgroup (dual A N) := (dualResidue A N).ker

lemma mem_integral_iff (A N : ℕ) [NeZero A] [NeZero N] (d : dual A N) :
    d∈integralInDual A N ↔ ∃v : Fin 3→ℤ,TernaryThetaRectangularDual.embed A N (fun i => (v i:ℚ))=d.val := by
  obtain ⟨w,rfl⟩ := (dualEquiv A N).surjective d
  change dualResidue A N (dualEquiv A N w)=0 ↔ _
  rw [dualResidue_parameter,residue_zero_iff]
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨v,by rw [dualEquiv_coe,←hv,parameter_scale]⟩
  · rintro ⟨v,hv⟩
    refine ⟨v,parameter_injective A N ?_⟩
    simpa only [parameter_scale,dualEquiv_coe] using hv

/-- Actual quotient of the polar dual by the actual rectangular integral lattice. -/
abbrev Quotient (A N : ℕ) [NeZero A] [NeZero N] := dual A N ⧸ integralInDual A N

/-- Exact finite discriminant group, including both independent N factors. -/
def quotientEquiv (A N : ℕ) [NeZero A] [NeZero N] : Quotient A N ≃+ Residues A N :=
  QuotientAddGroup.quotientKerEquivOfSurjective (dualResidue A N) (dualResidue_surjective A N)

lemma quotient_card (A N : ℕ) [NeZero A] [NeZero N] : Nat.card (Quotient A N)=2*A^2*N^2 := by
  rw [Nat.card_congr (quotientEquiv A N).toEquiv,Nat.card_eq_fintype_card]
  simp [Residues,Fintype.card_prod,ZMod.card,pow_two]

end DirichletWeylBound.TernaryThetaRectangularDiscriminant
