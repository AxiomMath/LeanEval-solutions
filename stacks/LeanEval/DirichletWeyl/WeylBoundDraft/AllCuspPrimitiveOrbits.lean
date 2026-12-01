module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryPrimitiveSigns
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspLeftCosets
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspPositiveClass
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspBoundaryBasis

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspPrimitiveOrbits
open Classical Complex Matrix Matrix.SpecialLinearGroup AllCuspLogPackets HyperbolicQuotient
open BinaryPrimitiveSigns CuspTransporterCount
open scoped MatrixGroups
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Actual signed bottom row of a cusp-normalized effective matrix. -/
def row (j : SingularCusp χ) (a : effectiveGamma0 q) : BinaryPrimitiveSigns.Classes :=
  classify (bottom ((RationalCuspAtlas.matrix j.val)⁻¹*(lift a).val))

lemma row_projection (j : SingularCusp χ) (γ : CongruenceSubgroup.Gamma0 q) :
    row χ j (gamma0Projection q γ)=classify (bottom ((RationalCuspAtlas.matrix j.val)⁻¹*γ.val)) := by
  have h := (AllCuspPositiveClass.projection_eq_iff (lift (gamma0Projection q γ)) γ).mp
    (projection_lift (gamma0Projection q γ))
  rcases h with h | h
  · rw [row,h]
  · rw [row,h,mul_neg,bottom_class_neg]

lemma row_translation (j : SingularCusp χ) (a : effectiveGamma0 q) (n : ℤ) :
    row χ j (AllCuspStabilizer.translation χ j n*a)=row χ j a := by
  rw [←projection_lift a,AllCuspStabilizer.translation,←map_mul,row_projection,row_projection]
  change classify (bottom ((RationalCuspAtlas.matrix j.val)⁻¹*
    (((CuspStabilizer.generator q (RationalCuspAtlas.matrix j.val))^n).val*(lift a).val)))=_
  rw [CuspStabilizer.generator_zpow,CuspWidthArithmetic.conjugateTranslation]
  have he : (RationalCuspAtlas.matrix j.val)⁻¹*
      (RationalCuspAtlas.matrix j.val*KloostermanCosets.translation
        ((CuspWidthArithmetic.width q (RationalCuspAtlas.matrix j.val):ℤ)*n)*
          (RationalCuspAtlas.matrix j.val)⁻¹*(lift a).val)=
      KloostermanCosets.translation ((CuspWidthArithmetic.width q (RationalCuspAtlas.matrix j.val):ℤ)*n)*
        ((RationalCuspAtlas.matrix j.val)⁻¹*(lift a).val) := by group
  rw [he,bottom_class_translation]

lemma row_eq_iff (j : SingularCusp χ) (a b : effectiveGamma0 q) :
    row χ j a=row χ j b ↔ AllCuspLeftCosets.relation χ j a b := by
  constructor
  · intro h
    have hs : lift b*(lift a)⁻¹ ∈ CuspStabilizer.stabilizer q (RationalCuspAtlas.matrix j.val) := by
      rw [CuspStabilizer.mem_stabilizer_iff,CuspStabilizer.fixes_iff]
      obtain ⟨n,hn | hn⟩ := (bottom_class_eq_iff _ _).mp h
      all_goals refine ⟨n,?_⟩
      · left
        change (lift b).val*(lift a).val⁻¹=_
        have hb : (lift b).val=RationalCuspAtlas.matrix j.val*
            (KloostermanCosets.translation n*((RationalCuspAtlas.matrix j.val)⁻¹*(lift a).val)) := by
          simpa only [mul_inv_cancel_left] using congrArg (fun g=>RationalCuspAtlas.matrix j.val*g) hn
        rw [hb,CuspWidthArithmetic.conjugateTranslation]
        group
      · right
        change (lift b).val*(lift a).val⁻¹=_
        have hb : (lift b).val= -(RationalCuspAtlas.matrix j.val*
            (KloostermanCosets.translation n*((RationalCuspAtlas.matrix j.val)⁻¹*(lift a).val))) := by
          simpa only [mul_inv_cancel_left,mul_neg] using congrArg (fun g=>RationalCuspAtlas.matrix j.val*g) hn
        rw [hb,neg_mul,CuspWidthArithmetic.conjugateTranslation]
        congr 1
        group
    have hm : gamma0Projection q (lift b*(lift a)⁻¹) ∈ AllCuspStabilizer.stabilizer χ j := ⟨_,hs,rfl⟩
    change gamma0Projection q (lift b*(lift a)⁻¹) ∈ (AllCuspStabilizer.stabilizer χ j : Set (effectiveGamma0 q)) at hm
    rw [AllCuspStabilizer.stabilizer_range] at hm
    obtain ⟨k,hk⟩ := hm
    refine ⟨k,?_⟩
    change AllCuspStabilizer.translation χ j k*a=b
    rw [hk,map_mul,map_inv,projection_lift,projection_lift,inv_mul_cancel_right]
  · rintro ⟨n,rfl⟩
    exact (row_translation χ j a n).symm

/-- Exact injective parametrization of true left cusp cosets by signed primitive rows. -/
def embedding (j : SingularCusp χ) : AllCuspLeftCosets.Classes χ j ↪ BinaryPrimitiveSigns.Classes where
  toFun := Quotient.lift (row χ j) (fun _ _ h=>(row_eq_iff χ j _ _).mpr h)
  inj' := by
    intro a b
    induction a using Quotient.inductionOn with | h a =>
      induction b using Quotient.inductionOn with | h b =>
        intro h
        exact Quotient.sound ((row_eq_iff χ j a b).mp h)

lemma embedding_class (j : SingularCusp χ) (a : effectiveGamma0 q) :
    embedding χ j (Quotient.mk (AllCuspLeftCosets.relation χ j) a)=row χ j a := rfl

lemma embedding_representative (j : SingularCusp χ) (c : AllCuspLeftCosets.Classes χ j) :
    row χ j (AllCuspLeftCosets.representative χ j c)=embedding χ j c := by
  exact congrArg (embedding χ j) (Quotient.out_eq c)

lemma value_eq_of_class (j : SingularCusp χ) (g h : SL(2,ℤ))
    (he : classify (bottom g)=classify (bottom h)) :
    AllCuspBoundaryBasis.value χ j g=AllCuspBoundaryBasis.value χ j h := by
  obtain ⟨n,rfl | rfl⟩ := (bottom_class_eq_iff g h).mp he
  · rw [AllCuspBoundaryBasis.value_translate]
  · rw [AllCuspBoundaryBasis.value_neg,AllCuspBoundaryBasis.value_translate]

/-- The actual arithmetic boundary basis on signed primitive rows. -/
def weight (j : SingularCusp χ) (c : BinaryPrimitiveSigns.Classes) : ℂ :=
  AllCuspBoundaryBasis.value χ j (BinaryPrimitiveMatrices.representative (BinaryPrimitiveSigns.representative c))

lemma weight_class (j : SingularCusp χ) (g : SL(2,ℤ)) :
    weight χ j (classify (bottom g))=AllCuspBoundaryBasis.value χ j g := by
  apply value_eq_of_class
  rw [bottom_representative]
  exact Quotient.out_eq _

lemma weight_row (j : SingularCusp χ) (a : effectiveGamma0 q) :
    weight χ j (row χ j a)=EffectiveNebentypus.character χ a := by
  rw [row,weight_class,AllCuspBoundaryBasis.value_right,AllCuspBoundaryBasis.value_cusp,
    ite_eq_left rfl,one_mul,←EffectiveNebentypus.character_projection,projection_lift]

lemma weight_embedding (j : SingularCusp χ) (c : AllCuspLeftCosets.Classes χ j) :
    weight χ j (embedding χ j c)=EffectiveNebentypus.character χ (AllCuspLeftCosets.representative χ j c) := by
  rw [←embedding_representative,weight_row]

lemma cusp_eq_of_value_ne_zero (j : SingularCusp χ) (k : RationalCuspAtlas.Orbits q)
    (hv : AllCuspBoundaryBasis.value χ j (RationalCuspAtlas.matrix k)⁻¹≠0) : k=j.val := by
  have hk : CuspNebentypus.Singular χ (RationalCuspAtlas.matrix k) := by
    by_contra hk
    exact hv (CuspBoundaryDetermination.zero_of_nonsingular χ (AllCuspBoundaryBasis.data χ j) _ hk)
  let k' : SingularCusp χ := ⟨k,hk⟩
  have he : k'=j := by
    by_contra hkj
    exact hv ((AllCuspBoundaryBasis.value_cusp χ j k').trans (ite_eq_right hkj))
  exact congrArg Subtype.val he

lemma exists_row_of_value_ne_zero (j : SingularCusp χ) (g : SL(2,ℤ))
    (hv : AllCuspBoundaryBasis.value χ j g≠0) :
    ∃ γ : CongruenceSubgroup.Gamma0 q,
      classify (bottom g)=classify (bottom ((RationalCuspAtlas.matrix j.val)⁻¹*γ.val)) := by
  obtain ⟨k,γ,n,hg⟩ := IntegralCuspDecomposition.exists_cusp q g
  have hgclass : classify (bottom g)=classify (bottom ((RationalCuspAtlas.matrix k)⁻¹*γ.val)) := by
    rcases hg with hg | hg
    · rw [hg,mul_assoc,bottom_class_translation]
    · rw [hg,bottom_class_neg,mul_assoc,bottom_class_translation]
  have he : AllCuspBoundaryBasis.value χ j g=
      AllCuspBoundaryBasis.value χ j (RationalCuspAtlas.matrix k)⁻¹*KloostermanCosets.nebentypus χ γ := by
    rw [value_eq_of_class χ j _ _ hgclass,AllCuspBoundaryBasis.value_right]
  have hk : k=j.val := cusp_eq_of_value_ne_zero χ j k (by
    intro hz
    exact hv (he.trans (by rw [hz,zero_mul])))
  exact ⟨γ,by simpa only [hk] using hgclass⟩

/-- No spurious arithmetic support: a nonzero actual basis weight lies in the true cusp orbit. -/
lemma mem_range_of_weight_ne_zero (j : SingularCusp χ) (c : BinaryPrimitiveSigns.Classes)
    (hc : weight χ j c≠0) : c ∈ Set.range (embedding χ j) := by
  let g := BinaryPrimitiveMatrices.representative (BinaryPrimitiveSigns.representative c)
  have hgclass : classify (bottom g)=c := by
    rw [show bottom g=BinaryPrimitiveSigns.representative c from bottom_representative _]
    exact Quotient.out_eq c
  have hv : AllCuspBoundaryBasis.value χ j g≠0 := hc
  obtain ⟨γ,hγ⟩ := exists_row_of_value_ne_zero χ j g hv
  refine ⟨Quotient.mk (AllCuspLeftCosets.relation χ j) (gamma0Projection q γ),?_⟩
  rw [embedding_class,row_projection,←hγ,hgclass]

lemma mem_range_iff_weight_ne_zero (j : SingularCusp χ) (c : BinaryPrimitiveSigns.Classes) :
    c ∈ Set.range (embedding χ j) ↔ weight χ j c≠0 := by
  constructor
  · rintro ⟨a,rfl⟩
    rw [weight_embedding]
    exact norm_ne_zero_iff.mp (by rw [EffectiveNebentypus.norm_character];norm_num)
  · exact mem_range_of_weight_ne_zero χ j c

end DirichletWeylBound.AllCuspPrimitiveOrbits
