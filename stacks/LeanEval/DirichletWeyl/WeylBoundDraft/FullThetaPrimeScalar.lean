module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FullThetaPrimeDual
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineSourceSpace

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FullThetaPrimeScalar
open TernaryThetaAffineCoordinates TernaryThetaRectangularDiscriminant
open TernaryThetaAffineSourceDual TernaryThetaAffineSourceAction TernaryThetaAffineSourceSpace
variable (p N : ℕ) (h : p.Coprime (2*N))

include h in
lemma good_first : p.Coprime (2*(width N)^2) := by
  have h2 := h.of_dvd_right (dvd_mul_right 2 N)
  exact h2.mul_right (h.pow_right 2)

include h in
lemma good_second : p.Coprime (period N) := FullThetaPrimeDual.good_denominator h

/-- Multiplication by a literal modular unit, keeping its exact inverse. -/
def unitMul (M : ℕ) (hc : p.Coprime M) : Equiv.Perm (ZMod M) where
  toFun x := (ZMod.unitOfCoprime p hc : ZMod M)*x
  invFun x := ((ZMod.unitOfCoprime p hc)⁻¹ : (ZMod M)ˣ)*x
  left_inv x := by simp only [←mul_assoc,Units.inv_mul,one_mul]
  right_inv x := by simp only [←mul_assoc,Units.mul_inv,one_mul]

/-- Scalar multiplication on ALL three actual discriminant factors. -/
def scalar : Equiv.Perm (Residues (width N) (period N)) :=
  Equiv.prodCongr (unitMul p (2*(width N)^2) (good_first p N h))
    (Equiv.prodCongr (unitMul p (period N) (good_second p N h))
      (unitMul p (period N) (good_second p N h)))

lemma scalar_formula (r : Residues (width N) (period N)) :
    scalar p N h r=((p:ZMod (2*(width N)^2))*r.1,(p:ZMod (period N))*r.2.1,(p:ZMod (period N))*r.2.2) := rfl

lemma scalar_residue (v : Fin 3→ℤ) :
    scalar p N h (residue (width N) (period N) v)=residue (width N) (period N) ((p:ℤ) • v) := by
  simp [scalar_formula,residue]

lemma action_smul (g : CongruenceSubgroup.Gamma0 N) (s : ℤ) (v : Fin 3→ℤ) :
    action g (s • v)=s • action g v := by
  ext i
  fin_cases i <;> simp [action] <;> ring

lemma scalar_act (g : CongruenceSubgroup.Gamma0 N) (r : Residues (width N) (period N)) :
    scalar p N h (act g r)=act g (scalar p N h r) := by
  obtain ⟨v,rfl⟩ := residue_surjective (width N) (period N) r
  rw [act_residue,scalar_residue,scalar_residue,act_residue,action_smul]

lemma scalar_symm_act (g : CongruenceSubgroup.Gamma0 N) (r : Residues (width N) (period N)) :
    (scalar p N h).symm (act g r)=act g ((scalar p N h).symm r) := by
  apply (scalar p N h).injective
  rw [Equiv.apply_symm_apply,scalar_act,Equiv.apply_symm_apply]

variable [NeZero N]

lemma scalar_image (g : image N) (r : Residues (width N) (period N)) :
    scalar p N h (g.val r)=g.val (scalar p N h r) := by
  obtain ⟨γ,hγ⟩ := g.property
  rw [←hγ]
  exact scalar_act p N h γ r

lemma scalar_symm_image (g : image N) (r : Residues (width N) (period N)) :
    (scalar p N h).symm (g.val r)=g.val ((scalar p N h).symm r) := by
  obtain ⟨γ,hγ⟩ := g.property
  rw [←hγ]
  exact scalar_symm_act p N h γ r

/-- Scalar residue action commutes with the actual finite source projector. -/
lemma scalar_project (U : Residues (width N) (period N)→ℂ) (r : Residues (width N) (period N)) :
    project N (fun s=>U (scalar p N h s)) r=project N U (scalar p N h r) := by
  change FinitePermutationProjector.project (image N) (fun s=>U (scalar p N h s)) r=
    FinitePermutationProjector.project (image N) U (scalar p N h r)
  simp only [FinitePermutationProjector.project,scalar_image]

lemma scalar_symm_project (U : Residues (width N) (period N)→ℂ) (r : Residues (width N) (period N)) :
    project N (fun s=>U ((scalar p N h).symm s)) r=project N U ((scalar p N h).symm r) := by
  change FinitePermutationProjector.project (image N) (fun s=>U ((scalar p N h).symm s)) r=
    FinitePermutationProjector.project (image N) U ((scalar p N h).symm r)
  simp only [FinitePermutationProjector.project,scalar_symm_image]

end DirichletWeylBound.FullThetaPrimeScalar
