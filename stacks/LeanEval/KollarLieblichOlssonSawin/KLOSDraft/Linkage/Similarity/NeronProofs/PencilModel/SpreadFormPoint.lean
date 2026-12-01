module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormLocal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadLine

set_option maxSynthPendingDepth 3

/-!
# Points of `Γ` over a point of `S` lying over the closed point `(P)` of `𝔸¹_K`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules
  Stacks.Divisors Polynomial

open scoped Stacks.ModuleStalk

universe u

namespace KLOS.Lsim

/-- The closed point `(P)` of `𝔸¹_K = Spec K[t]` attached to an irreducible polynomial `P`
(the same as `polyPoint`, see `SpreadGenGeom.lean`, defined here to avoid an import cycle). -/
def polyPt {K : Type u} [Field K] (P : K[X]) (hP : Irreducible P) : Line K :=
  (lineIso K).inv.base
    (show PrimeSpectrum K[X] from
      ⟨Ideal.span {P}, (Ideal.span_singleton_prime hP.ne_zero).2 hP.prime⟩)

/-- The function `P(t)` on `𝔸¹_K`, `t` the coordinate. -/
def polyAtCoord {K : Type u} [Field K] (P : K[X]) : Γ(Line K, ⊤) :=
  P.eval₂ ((Line.toSpec K).appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom)
    (AffineSpace.coord (Spec (.of K)) PUnit.unit)

/-- The function `P(t)` on `𝔸¹_K` is the image of `P` under `Γ(Spec K[X]) ≅ Γ(𝔸¹_K)`. -/
theorem lineIso_hom_appTop_polyAtCoord {K : Type u} [Field K] (r : K[X]) :
    (lineIso K).hom.appTop ((Scheme.ΓSpecIso (.of K[X])).inv r) = polyAtCoord r := by
  have gX : (lineIso K).inv.appTop (AffineSpace.coord (Spec (.of K)) PUnit.unit) =
      (Scheme.ΓSpecIso (.of K[X])).inv (Polynomial.X) := by
    unfold lineIso
    simp only [Iso.trans_inv, Functor.mapIso_inv, Iso.op_inv, Scheme.Spec_map, Quiver.Hom.unop_op,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    erw [AffineSpace.SpecIso_inv_appTop_coord]
    rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
    rw [CommRingCat.comp_apply]
    congr 1
    simp [MvPolynomial.pUnitAlgEquiv]
  have gC : ∀ a : K, (lineIso K).inv.appTop
      ((Line.toSpec K).appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom a)) =
      (Scheme.ΓSpecIso (.of K[X])).inv (Polynomial.C a) := by
    intro a
    have h := congrArg (fun f => f.appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom a))
      (lineIso_inv_toSpec K)
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h
    rw [h]
    rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
    rfl
  have key' : ∀ r : K[X], (lineIso K).inv.appTop (polyAtCoord r) =
      (Scheme.ΓSpecIso (.of K[X])).inv r := by
    intro r
    have : ((lineIso K).inv.appTop.hom).comp (Polynomial.eval₂RingHom
        ((Line.toSpec K).appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom)
        (AffineSpace.coord (Spec (.of K)) PUnit.unit)) = (Scheme.ΓSpecIso (.of K[X])).inv.hom := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_
      · simpa using gC a
      · simpa using gX
    exact congrArg (fun h => h r) this
  rw [← key' r, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
  simp

/-- A point of `𝔸¹_K` is the closed point `(P)` iff the function `P(t)` vanishes at it. -/
theorem eq_polyPt_iff {K : Type u} [Field K] (P : K[X]) (hP : Irreducible P) (y : Line K) :
    y = polyPt P hP ↔ y ∉ (Line K).basicOpen (polyAtCoord P) := by
  have key : ∀ r : K[X], (lineIso K).hom.appTop ((Scheme.ΓSpecIso (.of K[X])).inv r) =
      polyAtCoord r := lineIso_hom_appTop_polyAtCoord
  set x0 : PrimeSpectrum K[X] :=
      ⟨Ideal.span {P}, (Ideal.span_singleton_prime hP.ne_zero).2 hP.prime⟩ with hx0
  have e1 : ∀ z, (lineIso K).hom.base ((lineIso K).inv.base z) = z := fun z => by
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
  have e2 : ∀ z, (lineIso K).inv.base ((lineIso K).hom.base z) = z := fun z => by
    rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]; rfl
  have h1 : y = polyPt P hP ↔ (lineIso K).hom.base y = x0 := by
    unfold polyPt
    constructor
    · rintro rfl
      exact e1 x0
    · intro h
      rw [← e2 y, h]
  have h2 : y ∈ (Line K).basicOpen (polyAtCoord P) ↔
      (lineIso K).hom.base y ∈ (Spec (.of K[X])).basicOpen ((Scheme.ΓSpecIso (.of K[X])).inv P) := by
    rw [← key P]
    have := Scheme.preimage_basicOpen (lineIso K).hom ((Scheme.ΓSpecIso (.of K[X])).inv P)
    exact (Iff.of_eq (congrArg (y ∈ ·) this.symm)).trans Iff.rfl
  rw [h1, h2, basicOpen_eq_of_affine]
  simp only [Iso.inv_hom_id_apply]
  have fin : ∀ z : PrimeSpectrum K[X], z = x0 ↔ z ∉ PrimeSpectrum.basicOpen P := by
    intro z
    simp only [PrimeSpectrum.mem_basicOpen, not_not]
    constructor
    · intro h
      rw [h]
      exact Ideal.subset_span rfl
    · intro h
      have hm : (Ideal.span {P} : Ideal K[X]).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hP
      exact PrimeSpectrum.ext ((hm.eq_of_le z.2.ne_top
        ((Ideal.span_singleton_le_iff_mem _).2 h)).symm)
  exact fin _

end KLOS.Lsim

end
