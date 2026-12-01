module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddDual

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaOddDiscriminant
open TernaryThetaPolar TernaryThetaOddDual

abbrev Residues (N : ℕ) := ZMod 18 × ZMod N × ZMod N

def residue (N : ℕ) : (Fin 3→ℤ) →+ Residues N where
  toFun v := ((v 0:ZMod 18),(v 1:ZMod N),(v 2:ZMod N))
  map_zero' := by simp
  map_add' v w := by simp

lemma residue_surjective (N : ℕ) : Function.Surjective (residue N) := by
  rintro ⟨r,s,t⟩
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective r
  obtain ⟨b,hb⟩ := ZMod.intCast_surjective s
  obtain ⟨c,hc⟩ := ZMod.intCast_surjective t
  exact ⟨![a,b,c],by simp [residue,ha,hb,hc]⟩

/-- Coordinate inclusion of the integral lattice into its genuine polar dual. -/
def scale (N : ℕ) : (Fin 3→ℤ) →+ (Fin 3→ℤ) where
  toFun v := ![18*v 0,(N:ℤ)*v 1,(N:ℤ)*v 2]
  map_zero' := by ext i;fin_cases i <;> simp
  map_add' v w := by ext i;fin_cases i <;> simp [mul_add]

lemma residue_zero_iff (N : ℕ) (v : Fin 3→ℤ) :
    residue N v=0 ↔ ∃w : Fin 3→ℤ,scale N w=v := by
  constructor
  · intro h
    have h0 : (v 0:ZMod 18)=0 := congrArg Prod.fst h
    have h1 : (v 1:ZMod N)=0 := congrArg (fun p : Residues N => p.2.1) h
    have h2 : (v 2:ZMod N)=0 := congrArg (fun p : Residues N => p.2.2) h
    obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (v 0) 18).mp h0
    obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (v 1) N).mp h1
    obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (v 2) N).mp h2
    refine ⟨![a,b,c],?_⟩
    funext i
    fin_cases i <;> simp [scale,ha,hb,hc]
  · rintro ⟨w,rfl⟩
    simp [residue,scale]
    rw [show (18:ZMod 18)=0 by decide,zero_mul]

lemma parameter_scale (N : ℕ) [NeZero N] (v : Fin 3→ℤ) :
    parameter N (scale N v)=TernaryThetaOddDual.embed N (fun i => (v i:ℚ)) := by
  have hN : (N:ℚ)≠0 := by exact_mod_cast NeZero.ne N
  funext i
  fin_cases i <;> simp [parameter,scale,TernaryThetaOddDual.embed,hN]
  ring

/-- Residues computed from an actual dual matrix through its proven integral coordinates. -/
def dualResidue (N : ℕ) [NeZero N] : dual N →+ Residues N :=
  (residue N).comp (dualEquiv N).symm.toAddMonoidHom

lemma dualResidue_parameter (N : ℕ) [NeZero N] (v : Fin 3→ℤ) :
    dualResidue N (dualEquiv N v)=residue N v := by simp [dualResidue]

lemma dualResidue_surjective (N : ℕ) [NeZero N] : Function.Surjective (dualResidue N) := by
  intro r
  obtain ⟨v,hv⟩ := residue_surjective N r
  exact ⟨dualEquiv N v,by rw [dualResidue_parameter,hv]⟩

/-- The actual integral sublattice inside the dual, characterized below by literal matrix entries. -/
def integralInDual (N : ℕ) [NeZero N] : AddSubgroup (dual N) := (dualResidue N).ker

lemma mem_integral_iff (N : ℕ) [NeZero N] (d : dual N) :
    d∈integralInDual N ↔ ∃v : Fin 3→ℤ,TernaryThetaOddDual.embed N (fun i => (v i:ℚ))=d.val := by
  obtain ⟨w,rfl⟩ := (dualEquiv N).surjective d
  change dualResidue N (dualEquiv N w)=0 ↔ _
  rw [dualResidue_parameter,residue_zero_iff]
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨v,by rw [dualEquiv_coe,←hv,parameter_scale]⟩
  · rintro ⟨v,hv⟩
    refine ⟨v,parameter_injective N ?_⟩
    simpa only [parameter_scale,dualEquiv_coe] using hv

/-- Actual quotient of the polar dual by the actual auxiliary index-three integral lattice. -/
abbrev Quotient (N : ℕ) [NeZero N] := dual N ⧸ integralInDual N

/-- Exact finite discriminant group, including both independent N factors. -/
def quotientEquiv (N : ℕ) [NeZero N] : Quotient N ≃+ Residues N :=
  QuotientAddGroup.quotientKerEquivOfSurjective (dualResidue N) (dualResidue_surjective N)

lemma quotient_card (N : ℕ) [NeZero N] : Nat.card (Quotient N)=18*N^2 := by
  rw [Nat.card_congr (quotientEquiv N).toEquiv,Nat.card_eq_fintype_card]
  simp [Residues,Fintype.card_prod,ZMod.card,pow_two]

end DirichletWeylBound.TernaryThetaOddDiscriminant
