module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspPositiveLift
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspCellResidues

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspCellCode
open Matrix.SpecialLinearGroup AllCuspLogPackets AllCuspDoubleCosets AllCuspDoubleCosetKernel
open AllCuspNormalizedMatrix AllCuspPositiveLift HyperbolicQuotient CuspStabilizer
open scoped MatrixGroups
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The exact positive width of the chosen normalized cusp. -/
def width (i : SingularCusp χ) : ℕ+ :=
  ⟨CuspWidthArithmetic.width q (RationalCuspAtlas.matrix i.val),
    CuspWidthArithmetic.width_pos q (RationalCuspAtlas.matrix i.val)⟩

lemma integralMatrix_translate (i j : SingularCusp χ) (b : CongruenceSubgroup.Gamma0 q) (n m : ℤ) :
    integralMatrix χ i j ((generator q (RationalCuspAtlas.matrix j.val))^n*b*
      (generator q (RationalCuspAtlas.matrix i.val))^m) =
    KloostermanCosets.translation ((width χ j:ℤ)*n)*integralMatrix χ i j b*
      KloostermanCosets.translation ((width χ i:ℤ)*m) := by
  change (RationalCuspAtlas.matrix j.val)⁻¹ *
    (((generator q (RationalCuspAtlas.matrix j.val))^n).val*b.val*
      ((generator q (RationalCuspAtlas.matrix i.val))^m).val) * RationalCuspAtlas.matrix i.val =
    KloostermanCosets.translation ((CuspWidthArithmetic.width q (RationalCuspAtlas.matrix j.val):ℤ)*n)*
      ((RationalCuspAtlas.matrix j.val)⁻¹*b.val*RationalCuspAtlas.matrix i.val)*
      KloostermanCosets.translation ((CuspWidthArithmetic.width q (RationalCuspAtlas.matrix i.val):ℤ)*m)
  rw [generator_zpow,generator_zpow]
  simp only [CuspWidthArithmetic.conjugateTranslation]
  group

lemma class_eq_of_integral_relation (i j : SingularCusp χ) (d e : Classes χ i j) (n m : ℤ)
    (h : KloostermanCosets.translation ((width χ j:ℤ)*n)*
      integralMatrix χ i j (positiveLift χ i j d)*KloostermanCosets.translation ((width χ i:ℤ)*m)=
        integralMatrix χ i j (positiveLift χ i j e)) : d=e := by
  have hb : (generator q (RationalCuspAtlas.matrix j.val))^n*positiveLift χ i j d*
      (generator q (RationalCuspAtlas.matrix i.val))^m=positiveLift χ i j e := by
    apply Subtype.ext
    have hi := (integralMatrix_translate χ i j (positiveLift χ i j d) n m).trans h
    unfold integralMatrix at hi
    exact mul_left_cancel (mul_right_cancel hi)
  have hp := congrArg (gamma0Projection q) hb
  simp only [map_mul,positiveLift_projection] at hp
  have hc : Quotient.mk (relation χ i j) (representative χ i j d)=
      Quotient.mk (relation χ i j) (representative χ i j e) := by
    apply Quotient.sound
    refine ⟨(m,n),Subtype.ext ?_⟩
    exact hp
  exact (Quotient.out_eq d).symm.trans (hc.trans (Quotient.out_eq e))

/-- Primitive c-cell label with the two actual width residue classes. -/
def Code (i j : SingularCusp χ) :=
  Σ c : ℕ+, (ZMod c)ˣ × ZMod (width χ j) × ZMod (width χ i)

def code (i j : SingularCusp χ) (d : Classes χ i j) : Code χ i j :=
  ⟨modulus χ i j d,CuspCellResidues.code (width χ j) (width χ i) (cell χ i j d)⟩

lemma code_injective (i j : SingularCusp χ) : Function.Injective (code χ i j) := by
  intro d e h
  obtain ⟨n,m,hn⟩ := CuspCellResidues.sigma_eq_of_code_eq (width χ j) (width χ i)
    (cell χ i j d) (cell χ i j e) h
  exact class_eq_of_integral_relation χ i j d e n m hn

end DirichletWeylBound.AllCuspCellCode
