module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspInverseClasses
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspMellinSeries

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspInverseCoefficient
open Complex Matrix.SpecialLinearGroup AllCuspLogPackets AllCuspDoubleCosets
open AllCuspDoubleCosetKernel AllCuspNormalizedMatrix AllCuspInverseClasses AllCuspPositiveClass
open AllCuspStabilizer AllCuspDoubleTransport HyperbolicQuotient CuspStabilizer
open scoped MatrixGroups ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma integralMatrix_inv (i j : SingularCusp χ) (b : CongruenceSubgroup.Gamma0 q) :
    integralMatrix χ j i b⁻¹=(integralMatrix χ i j b)⁻¹ := by
  simp only [integralMatrix,Subgroup.coe_inv]
  group

lemma integralLower_inv (i j : SingularCusp χ) (b : CongruenceSubgroup.Gamma0 q) :
    integralMatrix χ j i b⁻¹ 1 0= -(integralMatrix χ i j b 1 0) := by
  rw [integralMatrix_inv]
  rw [coe_inv,Matrix.adjugate_fin_two]
  rfl

lemma integralLower_abs_projection (i j : SingularCusp χ) (a b : CongruenceSubgroup.Gamma0 q)
    (h : gamma0Projection q a=gamma0Projection q b) :
    |integralMatrix χ i j a 1 0|=|integralMatrix χ i j b 1 0| := by
  rcases (projection_eq_iff a b).mp h with he|he
  · exact congrArg (fun a : CongruenceSubgroup.Gamma0 q=>|integralMatrix χ i j a 1 0|) (Subtype.ext he)
  · rw [integralMatrix_neg χ i j a b he]
    simp

/-- Both actual cusp-width factors survive inversion, in exchanged order. -/
lemma lowerLeft_abs_inverse (i j : SingularCusp χ) (d : Classes χ i j) :
    |lowerLeft χ j i (inverse χ i j d)|=|lowerLeft χ i j d| := by
  obtain ⟨p,hp⟩ := representative_relation χ i j d
  let a := (generator q (RationalCuspAtlas.matrix i.val))^p.2*lift χ j i (inverse χ i j d)*
    (generator q (RationalCuspAtlas.matrix j.val))^p.1
  have ha : gamma0Projection q a=gamma0Projection q (lift χ i j d)⁻¹ := by
    have he := congrArg Subtype.val hp
    simpa only [a,map_mul,map_inv,lift_projection,act,translated,translation,offInv] using he
  have hab := integralLower_abs_projection χ j i a (lift χ i j d)⁻¹ ha
  dsimp only [a] at hab
  rw [integralLower_translate,integralLower_inv,abs_neg] at hab
  have hr : |(integralMatrix χ j i (lift χ j i (inverse χ i j d)) 1 0:ℝ)|=
      |(integralMatrix χ i j (lift χ i j d) 1 0:ℝ)| := by exact_mod_cast hab
  simp only [lowerLeft,lowerLeft_width,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [hr]
  ring

lemma coefficient_inverse (i j : SingularCusp χ) (s : ℂ) (d : Classes χ i j) :
    AllCuspMellinSeries.coefficient χ j i (conj s) (inverse χ i j d)=
      conj (AllCuspMellinSeries.coefficient χ i j s d) := by
  unfold AllCuspMellinSeries.coefficient
  rw [character_inverse,lowerLeft_abs_inverse,map_mul]
  congr 1
  have ha : (((|lowerLeft χ i j d|:ℝ):ℂ)).arg≠Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (abs_nonneg _)]
    exact Real.pi_ne_zero.symm
  have he := Complex.cpow_conj (((|lowerLeft χ i j d|:ℝ):ℂ)) (-(2*s)) ha
  simpa only [map_neg,map_mul,map_ofNat,Complex.conj_ofReal] using he

end DirichletWeylBound.AllCuspInverseCoefficient
