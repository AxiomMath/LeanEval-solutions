module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.SectionOrd
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Defs
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.CanonicalSectionOrder

set_option maxSynthPendingDepth 3

/-!
# Principle: the class of `L` is the class of the divisor of any nonzero meromorphic section

For an invertible sheaf `L` on a locally noetherian integral scheme and `0 ≠ σ ∈ L_η`, `L` has
Weil class `[ordAt L σ]` (`HasDivClass`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.Lsim Stacks.Divisors

universe u

namespace KLOS.ODB

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]

theorem hasDivClass_ordAt {σ : L.presheaf.stalk (genericPoint X)} (hσ : σ ≠ 0) :
    HasDivClass L (fun y : CodimOne X => ordAt L σ y.1) := by
  haveI hinv : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L := inferInstance
  haveI : L.IsQuasicoherent := AlgebraicGeometry.isQuasicoherent_of_isInvertible L
  have hreg : AlgebraicGeometry.IsRegularMeromorphicSection X.sheaf L
      (AlgebraicGeometry.meromorphicSectionOfGenericStalk X L σ) := by
    rw [← AlgebraicGeometry.meromorphicSectionOfConstantGenericStalk_eq_meromorphicSectionOfGenericStalk]
    apply AlgebraicGeometry.isRegularMeromorphicSection_meromorphicSectionOfConstantGenericStalk
    have hfield : IsField (X.presheaf.stalk (genericPoint X)) :=
      isField_stalk_of_isMax (fun b _ => genericPoint_specializes b)
    intro r r' h
    by_contra hne
    obtain ⟨w, hw⟩ := hfield.mul_inv_cancel (sub_ne_zero.2 hne)
    have h0 : (r - r') • σ = 0 := by rw [sub_smul]; exact sub_eq_zero.2 h
    apply hσ
    calc σ = (w * (r - r')) • σ := by rw [mul_comm, hw, one_smul]
      _ = 0 := by rw [mul_smul, h0, smul_zero]
  refine ⟨AlgebraicGeometry.weilDivisorOfMeromorphicSection X L _ hreg, fun y => ?_,
    AlgebraicGeometry.weilDivisorClassOfInvertibleSheaf_eq X L _ hreg⟩
  obtain ⟨a, ha⟩ := exists_isCoordinateAt (isTrivializedNear_of_isInvertible L
    (codimOneEquivPrimeDivisor X y).genericPoint) σ
  rw [AlgebraicGeometry.weilDivisorOfMeromorphicSection_apply,
    AlgebraicGeometry.orderOfVanishingMeromorphic_eq_ord_of_isCoordinateAt L _ hreg _ σ rfl a ha]
  rw [genericPoint_codimOneEquivPrimeDivisor]
  exact (ordAt_eq (by simpa using ha)).symm

/-- A nonzero element of the (field-valued) function field acts injectively on `L_η`. -/
theorem smul_ne_zero_of_ne_zero {c : X.functionField} (hc : c ≠ 0)
    {σ : L.presheaf.stalk (genericPoint X)} (hσ : σ ≠ 0) : c • σ ≠ 0 := by
  intro h
  apply hσ
  have hfield : IsField (X.presheaf.stalk (genericPoint X)) :=
    isField_stalk_of_isMax (fun b _ => genericPoint_specializes b)
  obtain ⟨w, hw⟩ := hfield.mul_inv_cancel hc
  calc σ = (w * c) • σ := by rw [mul_comm, hw, one_smul]
    _ = 0 := by rw [mul_smul, h, smul_zero]

/-- `L_η` has a nonzero element (a local trivialization is a basis of the generic stalk). -/
theorem exists_ne_zero_stalk : ∃ σ : L.presheaf.stalk (genericPoint X), σ ≠ 0 := by
  obtain ⟨W, hηW, t, ht⟩ := isTrivializedNear_of_isInvertible L (genericPoint X)
  refine ⟨L.presheaf.germ W (genericPoint X) hηW t, fun h0 => ?_⟩
  have hb := (ht (genericPoint X) hηW).1
  have : (1 : X.presheaf.stalk (genericPoint X)) = 0 := by
    apply hb
    simp only [h0, smul_zero]
  exact one_ne_zero this

/-- Weil classes: `[W] = 0` iff `W = div f`. -/
theorem weil_class_eq_zero_iff (W : AlgebraicGeometry.WeilDivisor X) :
    (W : weilDivisorClassGroup X) = 0 ↔ ∃ f : X.functionField, f ≠ 0 ∧
      ∀ Z : AlgebraicGeometry.PrimeDivisor X, X.ord f Z.genericPoint = W.val Z := by
  rw [AlgebraicGeometry.mk_eq_zero_iff]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨(Stacks.Chow.rationalFunctionsEquivFunctionField X).val u, ?_, fun Z => ?_⟩
    · intro h0
      have := (Stacks.Chow.rationalFunctionsEquivFunctionField X).val.injective
        (h0.trans (map_zero _).symm)
      exact u.ne_zero this
    · rw [← hu]; rfl
  · rintro ⟨f, hf0, hf⟩
    refine ⟨Units.mk0 ((Stacks.Chow.rationalFunctionsEquivFunctionField X).val.symm f) (by
      simpa using hf0), ?_⟩
    apply Subtype.ext; funext Z
    simp only [AlgebraicGeometry.principalDivisor_apply]
    simpa using hf Z

/-- If `L` has class `[D]`, then `D = div σ` for a nonzero meromorphic section `σ ∈ L_η`. -/
theorem exists_ordAt_of_hasDivClass {D : Div X} (h : HasDivClass L D) :
    ∃ σ : L.presheaf.stalk (genericPoint X), σ ≠ 0 ∧ ∀ y : CodimOne X, ordAt L σ y.1 = D y := by
  haveI hinv : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L := inferInstance
  obtain ⟨σ₀, hσ₀⟩ := exists_ne_zero_stalk L
  obtain ⟨W, hW, hcl⟩ := h
  obtain ⟨W₀, hW₀, hcl₀⟩ := hasDivClass_ordAt L hσ₀
  have hz : ((W - W₀ : AlgebraicGeometry.WeilDivisor X) : weilDivisorClassGroup X) = 0 := by
    have : (W : weilDivisorClassGroup X) = (W₀ : weilDivisorClassGroup X) := hcl.symm.trans hcl₀
    change (W : weilDivisorClassGroup X) - (W₀ : weilDivisorClassGroup X) = 0
    rw [this, sub_self]
  obtain ⟨f, hf0, hf⟩ := (weil_class_eq_zero_iff _).1 hz
  refine ⟨f • σ₀, smul_ne_zero_of_ne_zero L hf0 hσ₀, fun y => ?_⟩
  rw [ordAt_smul hf0 hσ₀]
  have h1 := hf (codimOneEquivPrimeDivisor X y)
  rw [genericPoint_codimOneEquivPrimeDivisor] at h1
  have h2 := hW y
  have h3 : W₀.1 (codimOneEquivPrimeDivisor X y) = ordAt L σ₀ y.1 := hW₀ y
  rw [h1]
  have hsub : (W - W₀).1 (codimOneEquivPrimeDivisor X y) =
      W.1 (codimOneEquivPrimeDivisor X y) - W₀.1 (codimOneEquivPrimeDivisor X y) := rfl
  rw [hsub] at h1
  omega

end KLOS.ODB

end
