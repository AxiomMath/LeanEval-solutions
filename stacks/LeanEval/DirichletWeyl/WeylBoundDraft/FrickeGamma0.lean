module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeMatrix
public import LeanEval.DirichletWeyl.WeylBoundDraft.ReflectionGamma0

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FrickeGamma0
open Matrix UpperHalfPlane HyperbolicQuotient EffectiveNebentypus CongruenceSubgroup
open KloostermanCosets
open scoped MatrixGroups
variable {q : ℕ}

lemma lower_dvd (g : Gamma0 q) : (q:ℤ) ∣ g.val 1 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp (Gamma0_mem.mp g.property)

lemma lower_mul (g : Gamma0 q) : (g.val 1 0 / (q:ℤ)) * (q:ℤ) = g.val 1 0 :=
  Int.ediv_mul_cancel (lower_dvd g)

/-- The genuine integral Fricke conjugate uses q | c from the original Gamma0 condition. -/
def sl (g : Gamma0 q) : SL(2,ℤ) :=
  ⟨!![g.val 1 1,-(g.val 1 0/(q:ℤ));-((q:ℤ)*g.val 0 1),g.val 0 0],by
    rw [Matrix.det_fin_two]
    change g.val 1 1*g.val 0 0-(-(g.val 1 0/(q:ℤ)))*(-((q:ℤ)*g.val 0 1))=1
    rw [neg_mul_neg,←mul_assoc,lower_mul]
    have h := (Matrix.det_fin_two g.val.val).symm.trans g.val.property
    nlinarith⟩

def gamma (g : Gamma0 q) : Gamma0 q := ⟨sl g,by
  apply Gamma0_mem.mpr
  change ((-((q:ℤ)*g.val 0 1):ℤ):ZMod q)=0
  simp⟩

variable [NeZero q]

lemma gamma_involutive (g : Gamma0 q) : gamma (gamma g)=g := by
  apply Subtype.ext
  apply Subtype.ext
  have hq : (q:ℤ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gamma,sl,Int.neg_ediv]
  · rw [Int.mul_ediv_cancel_left _ hq]
  · nlinarith [lower_mul g]

lemma matrix_intertwine (g : Gamma0 q) :
    FrickeMatrix.W q * (g.val : GL (Fin 2) ℝ) =
      ((gamma g).val : GL (Fin 2) ℝ) * FrickeMatrix.W q := by
  apply Units.ext
  change !![0,-1;(q:ℝ),0] * g.val.val.map (fun z => (z:ℝ)) =
    (sl g).val.map (fun z => (z:ℝ)) * !![0,-1;(q:ℝ),0]
  have hdiv : ((g.val 1 0/(q:ℤ):ℤ):ℝ)*(q:ℝ)=(g.val 1 0:ℝ) := by exact_mod_cast lower_mul g
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sl,Matrix.mul_apply,Fin.sum_univ_two] <;> nlinarith [hdiv]

lemma gamma_smul (g : Gamma0 q) (z : ℍ) :
    FrickeMatrix.W q • (g • z)=gamma g • (FrickeMatrix.W q • z) := by
  change FrickeMatrix.W q • ((g.val:GL (Fin 2) ℝ) • z)=
    ((gamma g).val:GL (Fin 2) ℝ) • (FrickeMatrix.W q • z)
  rw [←mul_smul,←mul_smul,matrix_intertwine]

omit [NeZero q] in
lemma nebentypus_inv (χ : DirichletCharacter ℂ q) (g : Gamma0 q) :
    nebentypus (χ⁻¹) g = (nebentypus χ g)⁻¹ := by
  simp only [nebentypus_apply,inv_inv,MulChar.inv_apply_eq_inv',inv_pow]

omit [NeZero q] in
lemma nebentypus_gamma (χ : DirichletCharacter ℂ q) (g : Gamma0 q) :
    nebentypus χ (gamma g)=nebentypus (χ⁻¹) g := by
  rw [nebentypus_inv,←map_inv]
  simp [nebentypus_apply,gamma,sl,Matrix.SpecialLinearGroup.SL2_inv_expl]

/-- Actual effective conjugation; its action formula makes the chosen lift irrelevant. -/
def effective (g : effectiveGamma0 q) : effectiveGamma0 q :=
  gamma0Projection q (gamma (Classical.choose (gamma0Projection_surjective q g)))

lemma effective_smul (g : effectiveGamma0 q) (z : ℍ) :
    FrickeMatrix.W q • (g • z)=effective g • (FrickeMatrix.W q • z) := by
  have h := gamma_smul (Classical.choose (gamma0Projection_surjective q g)) z
  simpa only [effective,←gamma0Projection_smul,
    Classical.choose_spec (gamma0Projection_surjective q g)] using h

lemma effective_involutive (g : effectiveGamma0 q) : effective (effective g)=g := by
  apply ReflectionGamma0.ext
  intro z
  have h := effective_smul (effective g) (FrickeMatrix.W q • z)
  rw [FrickeMatrix.involutive,←effective_smul,FrickeMatrix.involutive] at h
  exact h.symm

def equiv : effectiveGamma0 q ≃ effectiveGamma0 q :=
  {toFun:=effective, invFun:=effective,left_inv:=effective_involutive,right_inv:=effective_involutive}

omit [NeZero q] in
lemma character_effective (χ : DirichletCharacter ℂ q) (g : effectiveGamma0 q) :
    character χ (effective g)=character (χ⁻¹) g := by
  rw [effective,character_projection,nebentypus_gamma]
  have h := congrArg (character (χ⁻¹)) (Classical.choose_spec (gamma0Projection_surjective q g))
  simpa only [character_projection] using h

lemma automorphic (χ : DirichletCharacter ℂ q) {F : ℍ→ℂ}
    (hF : ∀ g : effectiveGamma0 q, ∀ z, F (g • z)=character χ g*F z)
    (g : effectiveGamma0 q) (z : ℍ) :
    F (FrickeMatrix.W q • (g • z))=character (χ⁻¹) g*F (FrickeMatrix.W q • z) := by
  rw [effective_smul,hF,character_effective]

end DirichletWeylBound.FrickeGamma0
