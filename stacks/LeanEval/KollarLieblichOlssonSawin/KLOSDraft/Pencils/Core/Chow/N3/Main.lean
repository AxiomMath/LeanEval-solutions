module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N3.Algebra
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N3.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N3.Trdeg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N3.Valuative

set_option maxSynthPendingDepth 3

/-!
# N3: the pencil field `F` and the identification `F ∩ 𝒪_{X,j} = 𝒪_{C,c_j}`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Chow.N3

variable {X V C : Scheme.{u}} [IsIntegral X] [IsIntegral V] [IsIntegral C]
  {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} {gC : C ⟶ Spec (.of k)}
  {π : V ⟶ C} [IsDominant π] {χ : V ⟶ X}

/-- `K(C) → K(X)` as a `k`-algebra map. -/
def phiAlg (hχ : IsBirational χ) (hcomm : π ≫ gC = χ ≫ f) :
    @AlgHom k C.functionField X.functionField _ _ _ (KLOS.functionFieldAlgebra gC)
      (KLOS.functionFieldAlgebra f) :=
  letI := KLOS.functionFieldAlgebra gC
  letI := KLOS.functionFieldAlgebra f
  { (thetaC hχ π).hom with
    commutes' := fun c => thetaC_algebraMap hχ π f gC hcomm c }

/-- The pencil field: the image of `K(C)` in `K(X)`. -/
def pencilFieldOf (hχ : IsBirational χ) (hcomm : π ≫ gC = χ ≫ f) : PencilField f :=
  @AlgHom.fieldRange k C.functionField X.functionField _ _ _ (KLOS.functionFieldAlgebra gC)
    (KLOS.functionFieldAlgebra f) (phiAlg hχ hcomm)

theorem mem_pencilFieldOf (hχ : IsBirational χ) (hcomm : π ≫ gC = χ ≫ f) (x : X.functionField) :
    x ∈ pencilFieldOf hχ hcomm ↔ ∃ y, (thetaC hχ π).hom y = x := by
  letI := KLOS.functionFieldAlgebra gC
  letI := KLOS.functionFieldAlgebra f
  exact AlgHom.mem_fieldRange

theorem isPencil_pencilFieldOf (hχ : IsBirational χ) (hcomm : π ≫ gC = χ ≫ f)
    [LocallyOfFiniteType gC] (hdim : topologicalKrullDim C = 1) :
    (pencilFieldOf hχ hcomm).IsPencil f := by
  letI := KLOS.functionFieldAlgebra gC
  letI := KLOS.functionFieldAlgebra f
  have h1 := trdeg_functionField_eq_one gC hdim
  have e := AlgEquiv.ofInjectiveField (phiAlg hχ hcomm)
  unfold PencilField.IsPencil
  rw [← h1]
  exact (AlgEquiv.trdeg_eq e).symm

section Local

variable (hχ : IsBirational χ) (hcomm : π ≫ gC = χ ≫ f)

theorem mem_pencilFieldOf_iotaC (c : C) (r : C.presheaf.stalk c) :
    iotaC hχ π c r ∈ pencilFieldOf hχ hcomm :=
  (mem_pencilFieldOf hχ hcomm _).2 ⟨_, rfl⟩

theorem val_of_mem_pencilFieldOf (c : C) [ValuationRing (C.presheaf.stalk c)] {x : X.functionField}
    (hx : x ∈ pencilFieldOf hχ hcomm) (hx0 : x ≠ 0) :
    x ∈ (iotaC hχ π c).range ∨ x⁻¹ ∈ (iotaC hχ π c).range := by
  obtain ⟨y, rfl⟩ := (mem_pencilFieldOf hχ hcomm x).1 hx
  have hy : y ≠ 0 := fun h => hx0 (by simp [h])
  rcases ValuationRing.isInteger_or_isInteger (C.presheaf.stalk c) y with ⟨r, hr⟩ | ⟨r, hr⟩
  · left
    exact ⟨r, by rw [iotaC, RingHom.comp_apply, hr]⟩
  · right
    refine ⟨r, ?_⟩
    rw [iotaC, RingHom.comp_apply, hr, map_inv₀]

/-- `F ∩ 𝒪_{X,χ w} = image of 𝒪_{C,π w}`. -/
theorem pRing_eq_range (w : V) [IsDiscreteValuationRing (C.presheaf.stalk (π w))]
    (hvalX : ∀ x : X.functionField, x ≠ 0 →
      x ∈ (algebraMap (X.presheaf.stalk (χ w)) X.functionField).range ∨
        x⁻¹ ∈ (algebraMap (X.presheaf.stalk (χ w)) X.functionField).range) :
    pRing f (pencilFieldOf hχ hcomm) (χ w) = (iotaC hχ π (π w)).range := by
  letI := KLOS.functionFieldAlgebra f
  set F := pencilFieldOf hχ hcomm with hF
  set α := algebraMap (X.presheaf.stalk (χ w)) X.functionField with hα
  set β := iotaV hχ w with hβ
  set δ := iotaC hχ π (π w) with hδ
  have hαinj : Function.Injective α := IsFractionRing.injective _ _
  have hβγ : β.comp (χ.stalkMap w).hom = α := RingHom.ext (iotaV_stalkMap hχ w)
  have hβψ : β.comp (π.stalkMap w).hom = δ := RingHom.ext (iotaV_stalkMap_pi hχ π w)
  have hle : β.range ≤ α.range :=
    range_le_of_local α β (iotaV_injective hχ w) (χ.stalkMap w).hom hβγ hvalX
  have hge : α.range ≤ β.range := by
    rintro _ ⟨a, rfl⟩
    exact ⟨(χ.stalkMap w).hom a, by rw [← hβγ]; rfl⟩
  have hval : ∀ x ∈ F.toSubfield, x ≠ 0 → x ∈ δ.range ∨ x⁻¹ ∈ δ.range :=
    fun x hx hx0 => val_of_mem_pencilFieldOf hχ hcomm (π w) hx hx0
  ext x
  rw [show pRing f F (χ w) = F.toSubalgebra.toSubring ⊓ α.range from rfl, Subring.mem_inf]
  constructor
  · rintro ⟨hxF, hxα⟩
    exact mem_range_of_mem_range F.toSubfield δ (iotaC_injective hχ π (π w)) β
      (iotaV_injective hχ w) (π.stalkMap w).hom hβψ hval hxF (hge hxα)
  · rintro ⟨r, rfl⟩
    refine ⟨mem_pencilFieldOf_iotaC hχ hcomm _ r, ?_⟩
    exact hle ⟨(π.stalkMap w).hom r, by rw [← hβψ]; rfl⟩

/-- `j` is vertical for `F`. -/
theorem pVertical_of (j : CodimOne X) (w : V) (hw : χ w = j.1)
    [IsDiscreteValuationRing (C.presheaf.stalk (π w))]
    (hvalX : ∀ x : X.functionField, x ≠ 0 →
      x ∈ (algebraMap (X.presheaf.stalk (χ w)) X.functionField).range ∨
        x⁻¹ ∈ (algebraMap (X.presheaf.stalk (χ w)) X.functionField).range) :
    pVertical f (pencilFieldOf hχ hcomm) j := by
  letI := KLOS.functionFieldAlgebra f
  have hR := pRing_eq_range hχ hcomm w hvalX
  rw [hw] at hR
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (C.presheaf.stalk (π w))
  have hne : iotaC hχ π (π w) ϖ ≠ 0 := fun h0 =>
    hϖ.ne_zero (iotaC_injective hχ π (π w) (by rw [h0, map_zero]))
  intro heq
  have hmem : (iotaC hχ π (π w) ϖ)⁻¹ ∈ pencilRing (pencilFieldOf hχ hcomm) j.1 := by
    rw [show pencilRing (pencilFieldOf hχ hcomm) j.1 =
      (pencilFieldOf hχ hcomm).toSubalgebra.toSubring from heq]
    exact (pencilFieldOf hχ hcomm).inv_mem (mem_pencilFieldOf_iotaC hχ hcomm _ ϖ)
  change (iotaC hχ π (π w) ϖ)⁻¹ ∈ pRing f (pencilFieldOf hχ hcomm) j.1 at hmem
  rw [hR] at hmem
  obtain ⟨r, hr⟩ := hmem
  apply hϖ.not_isUnit
  refine IsUnit.of_mul_eq_one r (iotaC_injective hχ π (π w) ?_)
  rw [map_mul, mul_comm, hr, map_one]
  exact inv_mul_cancel₀ hne

theorem eq_of_mem_closure {j y' : CodimOne X} (h : y'.1 ∈ closure ({j.1} : Set X)) : y' = j := by
  by_contra hne
  have hspec : j.1 ⤳ y'.1 := specializes_iff_mem_closure.2 h
  have hle : y'.1 ≤ j.1 := hspec
  have hlt : y'.1 < j.1 := lt_of_le_not_ge hle fun h => hne (Subtype.ext (hspec.antisymm h).eq.symm)
  have h2 := Order.coheight_add_one_le hlt
  rw [j.2, y'.2] at h2
  norm_num at h2

/-- Uniqueness over a place (valuative criterion): if `y'` is a codimension-one point with
`F ∩ 𝒪_{X,y'} = F ∩ 𝒪_{X,j}` then `y' = j`. -/
theorem eq_of_pRing_eq [IsProper π] [IsSeparated f] (j : CodimOne X) (w : V) (hw : χ w = j.1)
    [IsDiscreteValuationRing (C.presheaf.stalk (π w))]
    (hvalX : ∀ x : X.functionField, x ≠ 0 →
      x ∈ (algebraMap (X.presheaf.stalk (χ w)) X.functionField).range ∨
        x⁻¹ ∈ (algebraMap (X.presheaf.stalk (χ w)) X.functionField).range)
    (hfib : ∀ ξ : V, π ξ = π w → χ ξ ∈ closure ({j.1} : Set X))
    (y' : CodimOne X) [IsDiscreteValuationRing (X.presheaf.stalk y'.1)]
    (h : pRing f (pencilFieldOf hχ hcomm) y'.1 = pRing f (pencilFieldOf hχ hcomm) j.1) :
    y' = j := by
  letI := KLOS.functionFieldAlgebra f
  have hR := pRing_eq_range hχ hcomm w hvalX
  rw [hw] at hR
  rw [hR] at h
  set δ := iotaC hχ π (π w) with hδ
  set α' := algebraMap (X.presheaf.stalk y'.1) X.functionField with hα'
  have hδinj : Function.Injective δ := iotaC_injective hχ π (π w)
  have hle : ∀ r, δ r ∈ α'.range := fun r => by
    have : δ r ∈ pRing f (pencilFieldOf hχ hcomm) y'.1 := by rw [h]; exact ⟨r, rfl⟩
    exact (Subring.mem_inf.1 this).2
  have hloc : ∀ r, (∃ a, α' a * δ r = 1) → IsUnit r := by
    rintro r ⟨a, ha⟩
    have hne : δ r ≠ 0 := fun h0 => by rw [h0, mul_zero] at ha; exact zero_ne_one ha
    have hinv : (δ r)⁻¹ ∈ pRing f (pencilFieldOf hχ hcomm) y'.1 := by
      refine Subring.mem_inf.2 ⟨(pencilFieldOf hχ hcomm).inv_mem
        (mem_pencilFieldOf_iotaC hχ hcomm _ r), ⟨a, ?_⟩⟩
      exact eq_inv_of_mul_eq_one_left ha
    rw [h] at hinv
    obtain ⟨r', hr'⟩ := hinv
    refine IsUnit.of_mul_eq_one r' (hδinj ?_)
    rw [map_mul, mul_comm, hr', map_one]
    exact inv_mul_cancel₀ hne
  obtain ⟨ψ, hψ, hψloc⟩ := exists_local_lift δ α' (IsFractionRing.injective _ _) hle hloc
  obtain ⟨ξ, hξ1, hξ2⟩ := exists_point_over f π χ hχ (π w) y'.1 ψ hψ
  have hmem := hfib ξ hξ1
  rw [hξ2] at hmem
  exact eq_of_mem_closure hmem

end Local

end KLOS.Chow.N3

end
