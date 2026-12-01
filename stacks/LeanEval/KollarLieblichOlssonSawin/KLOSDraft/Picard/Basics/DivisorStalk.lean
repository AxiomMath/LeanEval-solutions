module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Basics.DivisorIdeal
public import StacksFrontier.AlgebraicGeometry.Properties.NormalCodimensionOne
public import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.IdealSheafStalk

set_option maxSynthPendingDepth 3

/-!
# The stalk of `divisorIdeal D`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

theorem genericPoint_mem_support (Z : PrimeDivisor X) : Z.genericPoint ∈ Z.support := by
  rw [PrimeDivisor.support_eq_closure_genericPoint]
  exact subset_closure rfl

theorem mem_support_iff_specializes (Z : PrimeDivisor X) (x : X) :
    x ∈ Z.support ↔ Z.genericPoint ⤳ x := by
  rw [PrimeDivisor.support_eq_closure_genericPoint, specializes_iff_mem_closure]

/-- An affine neighbourhood of `x` on which only the prime divisors through `x` matter. -/
theorem exists_affine_nbhd_relevant (D : WeilDivisor X) (x : X) :
    ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∀ Z : PrimeDivisor X, D.val Z ≠ 0 → Z.genericPoint ∈ U.1 → Z.genericPoint ⤳ x := by
  obtain ⟨U₀, hU₀, hxU₀, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  have hF := finite_primeDivisors_meeting_affine D ⟨U₀, hU₀⟩
  let C : Set X := ⋃ Z ∈ {Z : PrimeDivisor X | (D.val Z ≠ 0 ∧ (Z.support ∩ (U₀ : Set X)).Nonempty) ∧
    x ∉ Z.support}, Z.support
  have hCfin : {Z : PrimeDivisor X | (D.val Z ≠ 0 ∧ (Z.support ∩ (U₀ : Set X)).Nonempty) ∧
    x ∉ Z.support}.Finite := hF.subset fun Z hZ => hZ.1
  have hC : IsClosed C := hCfin.isClosed_biUnion fun Z _ => by
    rw [PrimeDivisor.support_eq_closure_genericPoint]; exact isClosed_closure
  have hxC : x ∉ C := by
    simp only [C, Set.mem_iUnion, not_exists]
    exact fun Z hZ hx => hZ.2 hx
  let V : X.Opens := ⟨Cᶜ, hC.isOpen_compl⟩ ⊓ U₀
  obtain ⟨W, hW, hxW, hWV⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := V)
    ⟨hxC, hxU₀⟩
  refine ⟨⟨W, hW⟩, hxW, fun Z hZ hη => ?_⟩
  by_contra hspec
  have hxZ : x ∉ Z.support := fun h => hspec ((mem_support_iff_specializes Z x).mp h)
  have hηV := hWV hη
  have : Z.genericPoint ∈ C := by
    simp only [C, Set.mem_iUnion]
    exact ⟨Z, ⟨⟨hZ, Z.genericPoint, genericPoint_mem_support Z, hηV.2⟩, hxZ⟩,
      genericPoint_mem_support Z⟩
  exact hηV.1 this

/-- The ideal of the stalk at `x` of `divisorIdeal D`: elements whose image at each generization
`η_Z` of `x` lies in `𝔪^{D_Z}`. -/
def stalkOrderIdeal (D : WeilDivisor X) (x : X) : Ideal (X.presheaf.stalk x) :=
  ⨅ (Z : PrimeDivisor X) (h : Z.genericPoint ⤳ x),
    (IsLocalRing.maximalIdeal (X.presheaf.stalk Z.genericPoint) ^ (D.val Z).toNat).comap
      (X.presheaf.stalkSpecializes h).hom

theorem divisorIdeal_ideal_eq (D : WeilDivisor X) {x : X} (U : X.affineOpens) (hxU : x ∈ U.1)
    (hU : ∀ Z : PrimeDivisor X, D.val Z ≠ 0 → Z.genericPoint ∈ U.1 → Z.genericPoint ⤳ x) :
    (divisorIdeal D).ideal U = ⨅ z : {Z : PrimeDivisor X // Z.genericPoint ⤳ x},
      (IsLocalRing.maximalIdeal (X.presheaf.stalk z.1.genericPoint) ^ (D.val z.1).toNat).comap
        (X.presheaf.germ U.1 z.1.genericPoint (z.2.mem_open U.1.isOpen hxU)).hom := by
  change (⨅ Z : PrimeDivisor X, orderIdeal (D.val Z).toNat Z U.1) = _
  rw [← iInf_subtype' (p := fun Z : PrimeDivisor X => Z.genericPoint ⤳ x)
    (f := fun Z h => (IsLocalRing.maximalIdeal (X.presheaf.stalk Z.genericPoint) ^
      (D.val Z).toNat).comap (X.presheaf.germ U.1 Z.genericPoint (h.mem_open U.1.isOpen hxU)).hom)]
  refine iInf_congr fun Z => ?_
  by_cases hZ : Z.genericPoint ⤳ x
  · have hη := hZ.mem_open U.1.isOpen hxU
    rw [orderIdeal_of_mem _ Z hη, iInf_pos hZ]
  · rw [iInf_neg hZ]
    by_cases hη : Z.genericPoint ∈ U.1
    · have h0 : D.val Z = 0 := by
        by_contra hne
        exact hZ (hU Z hne hη)
      rw [h0]
      exact orderIdeal_zero Z _
    · exact orderIdeal_of_not_mem _ Z hη

theorem stalk_divisorIdeal (D : WeilDivisor X) (x : X) :
    IdealSheafData.stalk (divisorIdeal D) x = stalkOrderIdeal D x := by
  obtain ⟨U, hxU, hU⟩ := exists_affine_nbhd_relevant D x
  rw [IdealSheafData.stalk_eq_map_germ _ x U hxU, divisorIdeal_ideal_eq D U hxU hU]
  obtain ⟨xU, rfl⟩ : ∃ xU : U.1, (xU : X) = x := ⟨⟨x, hxU⟩, rfl⟩
  have hloc := U.2.isLocalization_stalk xU
  have key := map_iInf_of_comap_eq (A := Γ(X, U.1)) (B := X.presheaf.stalk (xU : X))
    (U.2.primeIdealOf xU).asIdeal.primeCompl
    (fun z : {Z : PrimeDivisor X // Z.genericPoint ⤳ (xU : X)} =>
      (IsLocalRing.maximalIdeal (X.presheaf.stalk z.1.genericPoint) ^ (D.val z.1).toNat).comap
        (X.presheaf.germ U.1 z.1.genericPoint (z.2.mem_open U.1.isOpen hxU)).hom)
    (fun z : {Z : PrimeDivisor X // Z.genericPoint ⤳ (xU : X)} =>
      (IsLocalRing.maximalIdeal (X.presheaf.stalk z.1.genericPoint) ^ (D.val z.1).toNat).comap
        (X.presheaf.stalkSpecializes z.2).hom) (fun z => ?_)
  · rw [stalkOrderIdeal, iInf_subtype']
    exact key
  · rw [Ideal.comap_comap]
    congr 1
    ext a
    exact (X.presheaf.germ_stalkSpecializes_apply hxU z.2 a).symm

end KLOS

end
