module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FullThetaPrimeBranch
public import LeanEval.DirichletWeyl.WeylBoundDraft.FullThetaPrimeScalar

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FullThetaPrimeResidue
open OnePoint PrimeHeckeRepresentatives TernaryThetaAffineCoordinates
open TernaryThetaRectangularDiscriminant TernaryThetaRectangularCosetArithmetic
open FullThetaPrimeBranch FullThetaPrimeScalar
variable (p N : ℕ)

lemma backward_scale (v : Fin 3→ℤ) (i : Index p) :
    ∃w,backward p N (scale (width N) (period N) v) i=scale (width N) (period N) w := by
  induction i using OnePoint.rec with
  | infty =>
    refine ⟨![(p:ℤ)*v 0,v 1,(p:ℤ)^2*v 2],?_⟩
    ext j
    fin_cases j <;> simp [backward,scale,width,period] <;> ring
  | coe b =>
    refine ⟨![(p:ℤ)*v 0-(b.val:ℤ)*v 2,
      (p:ℤ)^2*v 1+2*(p:ℤ)*(N:ℤ)*(b.val:ℤ)*v 0-(N:ℤ)*(b.val:ℤ)^2*v 2,v 2],?_⟩
    ext j
    fin_cases j <;> simp [backward,scale,width,period] <;> ring

lemma forward_add (v w : Fin 3→ℤ) (i : Index p) :
    forward p N (v+w) i=forward p N v i+forward p N w i := by
  induction i using OnePoint.rec <;> ext j <;> fin_cases j <;> simp [forward] <;> ring

lemma forward_scale (v : Fin 3→ℤ) (i : Index p) :
    ∃w,forward p N (scale (width N) (period N) v) i=scale (width N) (period N) w := by
  induction i using OnePoint.rec with
  | infty =>
    refine ⟨![(p:ℤ)*v 0,(p:ℤ)^2*v 1,v 2],?_⟩
    ext j
    fin_cases j <;> simp [forward,scale,width,period] <;> ring
  | coe b =>
    refine ⟨![(p:ℤ)*(v 0+(b.val:ℤ)*v 2),
      v 1-2*(N:ℤ)*(b.val:ℤ)*v 0-(N:ℤ)*(b.val:ℤ)^2*v 2,(p:ℤ)^2*v 2],?_⟩
    ext j
    fin_cases j <;> simp [forward,scale,width,period] <;> ring

lemma backward_congr (v w : Fin 3→ℤ) (i : Index p)
    (h : residue (width N) (period N) v=residue (width N) (period N) w) :
    residue (width N) (period N) (backward p N v i)=residue (width N) (period N) (backward p N w i) := by
  obtain ⟨u,rfl⟩ := residue_eq_exists_shift _ _ v w h
  obtain ⟨t,ht⟩ := backward_scale p N u i
  rw [backward_add,ht,map_add,(residue_zero_iff _ _ _).mpr ⟨t,rfl⟩,add_zero]

lemma forward_congr (v w : Fin 3→ℤ) (i : Index p)
    (h : residue (width N) (period N) v=residue (width N) (period N) w) :
    residue (width N) (period N) (forward p N v i)=residue (width N) (period N) (forward p N w i) := by
  obtain ⟨u,rfl⟩ := residue_eq_exists_shift _ _ v w h
  obtain ⟨t,ht⟩ := forward_scale p N u i
  rw [forward_add,ht,map_add,(residue_zero_iff _ _ _).mpr ⟨t,rfl⟩,add_zero]

/-- Actual branch action on every rectangular discriminant residue. -/
def beta (i : Index p) (r : Residues (width N) (period N)) : Residues (width N) (period N) :=
  residue (width N) (period N) (backward p N (representative (width N) (period N) r) i)

def alpha (i : Index p) (r : Residues (width N) (period N)) : Residues (width N) (period N) :=
  residue (width N) (period N) (forward p N (representative (width N) (period N) r) i)

lemma beta_residue (i : Index p) (v : Fin 3→ℤ) :
    beta p N i (residue (width N) (period N) v)=residue (width N) (period N) (backward p N v i) :=
  backward_congr p N _ _ i (residue_representative _ _ _)

lemma alpha_residue (i : Index p) (v : Fin 3→ℤ) :
    alpha p N i (residue (width N) (period N) v)=residue (width N) (period N) (forward p N v i) :=
  forward_congr p N _ _ i (residue_representative _ _ _)

variable (h : p.Coprime (2*N))

lemma alpha_beta (i : Index p) (r : Residues (width N) (period N)) :
    alpha p N i (beta p N i r)=scalar p N h (scalar p N h r) := by
  obtain ⟨v,rfl⟩ := residue_surjective (width N) (period N) r
  rw [beta_residue,alpha_residue,forward_backward,scalar_residue,scalar_residue]
  congr 1
  rw [smul_smul,pow_two]

lemma beta_alpha (i : Index p) (r : Residues (width N) (period N)) :
    beta p N i (alpha p N i r)=scalar p N h (scalar p N h r) := by
  obtain ⟨v,rfl⟩ := residue_surjective (width N) (period N) r
  rw [alpha_residue,beta_residue,backward_forward,scalar_residue,scalar_residue]
  congr 1
  rw [smul_smul,pow_two]

include h in
lemma beta_injective (i : Index p) : Function.Injective (beta p N i) := by
  intro r s he
  have hh:=congrArg (alpha p N i) he
  rw [alpha_beta p N h,alpha_beta p N h] at hh
  exact (scalar p N h).injective ((scalar p N h).injective hh)

/-- Actual branch residue automorphism; no component action is postulated. -/
def betaPerm [NeZero N] (i : Index p) : Equiv.Perm (Residues (width N) (period N)) :=
  Equiv.ofBijective (beta p N i) ⟨beta_injective p N h i,Finite.surjective_of_injective (beta_injective p N h i)⟩

lemma betaPerm_apply [NeZero N] (i : Index p) (r : Residues (width N) (period N)) : betaPerm p N h i r=beta p N i r := rfl

/-- The nontrivial determinant-p conjugation action on the full discriminant. -/
def delta : Equiv.Perm (Residues (width N) (period N)) :=
  Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr (unitMul p (period N) (good_second p N h)).symm
      (unitMul p (period N) (good_second p N h)))

lemma beta_infty (r : Residues (width N) (period N)) :
    beta p N ∞ r=scalar p N h (delta p N h r) := by
  rcases r with ⟨a,b,c⟩
  simp [beta,backward,representative,residue,scalar,delta,unitMul,ZMod.unitOfCoprime,
    ←mul_assoc,pow_two,ZMod.coe_mul_inv_eq_one p (good_second p N h)]

end DirichletWeylBound.FullThetaPrimeResidue
