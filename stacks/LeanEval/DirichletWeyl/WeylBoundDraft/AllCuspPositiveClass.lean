module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspFiniteCells
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspCellCanonical

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspPositiveClass
open Matrix.SpecialLinearGroup AllCuspLogPackets AllCuspDoubleCosets AllCuspDoubleCosetKernel
open AllCuspNormalizedMatrix AllCuspPositiveLift AllCuspCellCode AllCuspFiniteCells
open AllCuspOrbitTransport HyperbolicQuotient CuspStabilizer
open scoped MatrixGroups
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

omit [NeZero q] in
lemma projection_eq_iff (a b : CongruenceSubgroup.Gamma0 q) :
    gamma0Projection q a=gamma0Projection q b ↔ a.val=b.val ∨ a.val= -b.val := by
  constructor
  · intro h
    have ht : gamma0Projection q (a*b⁻¹)=1 := by rw [map_mul,map_inv,h,mul_inv_cancel]
    rcases (gamma0Projection_eq_one_iff (a*b⁻¹)).mp ht with he | he
    · left
      change a.val*b.val⁻¹=1 at he
      exact mul_inv_eq_one.mp he
    · right
      change a.val*b.val⁻¹= -1 at he
      have hh := congrArg (fun x : SL(2,ℤ)=>x*b.val) he
      simpa using hh
  · rintro (h | h)
    · exact congrArg (gamma0Projection q) (Subtype.ext h)
    · have he : a=KloostermanCosets.minusIdentity q*b := by apply Subtype.ext; simpa [KloostermanCosets.minusIdentity] using h
      rw [he,map_mul,(gamma0Projection_eq_one_iff (KloostermanCosets.minusIdentity q)).mpr (Or.inr rfl),one_mul]

lemma integralMatrix_neg (i j : SingularCusp χ) (a b : CongruenceSubgroup.Gamma0 q)
    (h : a.val= -b.val) : integralMatrix χ i j a= -(integralMatrix χ i j b) := by
  simp [integralMatrix,h]

lemma integralLower_zero_iff (i j : SingularCusp χ) (b : CongruenceSubgroup.Gamma0 q) :
    integralMatrix χ i j b 1 0=0 ↔
      mapGL ℝ b.val • cusp (RationalCuspAtlas.matrix i.val)=cusp (RationalCuspAtlas.matrix j.val) := by
  rw [←lowerLeft_zero_iff,lowerLeft_width]
  change integralMatrix χ i j b 1 0=0 ↔ scale χ i j*(integralMatrix χ i j b 1 0:ℝ)=0
  rw [mul_eq_zero]
  simp only [(scale_pos χ i j).ne',false_or,Int.cast_eq_zero]

lemma linked_projection_iff (i j : SingularCusp χ) (b : CongruenceSubgroup.Gamma0 q) :
    Linked χ i j (gamma0Projection q b) ↔ integralMatrix χ i j b 1 0=0 := by
  constructor
  · rintro ⟨a,ha,hc⟩
    have hz := (integralLower_zero_iff χ i j a).mpr hc
    rcases (projection_eq_iff a b).mp ha with h | h
    · have he : a=b := Subtype.ext h
      simpa only [he] using hz
    · rw [integralMatrix_neg χ i j a b h] at hz
      simpa using hz
  · intro h
    exact ⟨b,rfl,(integralLower_zero_iff χ i j b).mp h⟩

/-- The genuine off class of any actual Gamma0 matrix with positive integral c. -/
def ofPositive (i j : SingularCusp χ) (b : CongruenceSubgroup.Gamma0 q)
    (hb : 0 < integralMatrix χ i j b 1 0) : Classes χ i j :=
  Quotient.mk (relation χ i j) ⟨gamma0Projection q b,
    fun h=>hb.ne' ((linked_projection_iff χ i j b).mp h)⟩

/-- Equality in the effective group between two positive c lifts removes the central sign. -/
lemma positive_projection_eq (i j : SingularCusp χ) (a b : CongruenceSubgroup.Gamma0 q)
    (ha : 0 < integralMatrix χ i j a 1 0) (hb : 0 < integralMatrix χ i j b 1 0)
    (h : gamma0Projection q a=gamma0Projection q b) : a=b := by
  rcases (projection_eq_iff a b).mp h with he | he
  · exact Subtype.ext he
  · have hn := congrArg (fun x : SL(2,ℤ)=>x 1 0) (integralMatrix_neg χ i j a b he)
    change integralMatrix χ i j a 1 0= -(integralMatrix χ i j b 1 0) at hn
    omega

lemma integralLower_translate (i j : SingularCusp χ) (b : CongruenceSubgroup.Gamma0 q) (n m : ℤ) :
    integralMatrix χ i j ((generator q (RationalCuspAtlas.matrix j.val))^n*b*
      (generator q (RationalCuspAtlas.matrix i.val))^m) 1 0=integralMatrix χ i j b 1 0 := by
  rw [integralMatrix_translate]
  rw [KloostermanCosets.translation_matrix]
  rfl

/-- A positive matrix and the chosen positive lift of its actual class differ by true width translations. -/
lemma chosen_relation (i j : SingularCusp χ) (b : CongruenceSubgroup.Gamma0 q)
    (hb : 0 < integralMatrix χ i j b 1 0) :
    ∃ n m : ℤ, KloostermanCosets.translation ((width χ j:ℤ)*n)*
      integralMatrix χ i j (positiveLift χ i j (ofPositive χ i j b hb))*
      KloostermanCosets.translation ((width χ i:ℤ)*m)=integralMatrix χ i j b := by
  let d := ofPositive χ i j b hb
  have h : relation χ i j (representative χ i j d)
      ⟨gamma0Projection q b,fun h=>hb.ne' ((linked_projection_iff χ i j b).mp h)⟩ :=
    Quotient.exact (Quotient.out_eq d)
  obtain ⟨p,hp⟩ := h
  let a := (generator q (RationalCuspAtlas.matrix j.val))^p.2*positiveLift χ i j d*
    (generator q (RationalCuspAtlas.matrix i.val))^p.1
  have ha : 0 < integralMatrix χ i j a 1 0 := by
    dsimp only [a]
    rw [integralLower_translate]
    exact positiveLift_lower_pos χ i j d
  have he : gamma0Projection q a=gamma0Projection q b := by
    have H := congrArg Subtype.val hp
    simpa only [a,map_mul,positiveLift_projection,AllCuspDoubleCosets.act,
      AllCuspDoubleTransport.translated,AllCuspStabilizer.translation] using H
  have hab : a=b := positive_projection_eq χ i j a b ha hb he
  refine ⟨p.2,p.1,?_⟩
  exact (integralMatrix_translate χ i j (positiveLift χ i j d) p.2 p.1).symm.trans
    (congrArg (integralMatrix χ i j) hab)

lemma modulus_ofPositive (i j : SingularCusp χ) (b : CongruenceSubgroup.Gamma0 q)
    (hb : 0 < integralMatrix χ i j b 1 0) :
    (modulus χ i j (ofPositive χ i j b hb):ℤ)=integralMatrix χ i j b 1 0 := by
  obtain ⟨n,m,h⟩ := chosen_relation χ i j b hb
  have H := congrArg (fun a : SL(2,ℤ)=>a.val 1 0) h
  rw [KloostermanCosets.translation_matrix] at H
  change integralMatrix χ i j (positiveLift χ i j (ofPositive χ i j b hb)) 1 0=
    integralMatrix χ i j b 1 0 at H
  simpa only [modulus_cast] using H

lemma ofPositive_positiveLift (i j : SingularCusp χ) (d : Classes χ i j) :
    ofPositive χ i j (positiveLift χ i j d) (positiveLift_lower_pos χ i j d)=d := by
  unfold ofPositive
  have he : (⟨gamma0Projection q (positiveLift χ i j d),
    fun h=>(positiveLift_lower_pos χ i j d).ne' ((linked_projection_iff χ i j _).mp h)⟩ : Off χ i j)=
      representative χ i j d := Subtype.ext (positiveLift_projection χ i j d)
  rw [he]
  exact Quotient.out_eq d

lemma fiberCode_ofPositive (i j : SingularCusp χ) (b : CongruenceSubgroup.Gamma0 q)
    (hb : 0 < integralMatrix χ i j b 1 0) (c : ℕ+)
    (hc : modulus χ i j (ofPositive χ i j b hb)=c) :
    fiberCode χ i j c ⟨ofPositive χ i j b hb,hc⟩ =
      CuspCellResidues.code (width χ j) (width χ i)
        ⟨integralMatrix χ i j b,by rw [←hc]; exact (modulus_ofPositive χ i j b hb).symm⟩ := by
  subst c
  change CuspCellResidues.code (width χ j) (width χ i) (cell χ i j (ofPositive χ i j b hb))=_
  obtain ⟨n,m,h⟩ := chosen_relation χ i j b hb
  exact CuspCellCanonical.code_eq_of_relation (width χ j) (width χ i) _ _ n m h

lemma character_ofPositive (i j : SingularCusp χ) (b : CongruenceSubgroup.Gamma0 q)
    (hb : 0 < integralMatrix χ i j b 1 0) :
    EffectiveNebentypus.character χ (representative χ i j (ofPositive χ i j b hb)).val =
      EffectiveNebentypus.character χ (gamma0Projection q b) := by
  have h : relation χ i j (representative χ i j (ofPositive χ i j b hb))
      ⟨gamma0Projection q b,fun h=>hb.ne' ((linked_projection_iff χ i j b).mp h)⟩ :=
    Quotient.exact (Quotient.out_eq (ofPositive χ i j b hb))
  obtain ⟨p,hp⟩ := h
  have H := congrArg (fun a : Off χ i j=>EffectiveNebentypus.character χ a.val) hp
  simpa only [AllCuspDoubleCosets.act,AllCuspDoubleTransport.translated,map_mul,
    AllCuspStabilizer.character_translation,one_mul,mul_one] using H

end DirichletWeylBound.AllCuspPositiveClass
