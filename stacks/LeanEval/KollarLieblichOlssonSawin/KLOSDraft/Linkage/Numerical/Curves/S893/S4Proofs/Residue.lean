module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.Defs

set_option maxSynthPendingDepth 3

/-!
# S4 (residue fields): `k`-algebra structure on residue fields and functoriality
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial

universe u

namespace KLOS.S893

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

/-- The residue field map of a morphism over `Spec k` is `k`-linear. -/
theorem residueFieldMap_algebraMap (h : X ⟶ Y) (fY : Y ⟶ Spec (.of k)) (f' : X ⟶ Spec (.of k))
    (hh : h ≫ fY = f') (x : X) (a : k) :
    h.residueFieldMap x (@algebraMap k _ _ _ (residueAlgebra fY (h x)) a) =
      @algebraMap k _ _ _ (residueAlgebra f' x) a := by
  subst hh
  show h.residueFieldMap x (Y.Γevaluation (h x) (fY.appTop ((Scheme.ΓSpecIso (.of k)).inv a))) = _
  rw [Scheme.Γevaluation_naturality_apply]
  rfl

/-- A preimmersion induces bijections on residue fields. -/
theorem residueFieldMap_bijective_of_isPreimmersion (h : X ⟶ Y) [IsPreimmersion h] (x : X) :
    Function.Bijective (h.residueFieldMap x) := by
  refine ⟨(h.residueFieldMap x).hom.injective, ?_⟩
  intro b
  obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective b
  obtain ⟨r, rfl⟩ := h.stalkMap_surjective x s
  exact ⟨IsLocalRing.residue _ r, IsLocalRing.ResidueField.map_residue _ r⟩

theorem isPreimmersion_opens_ι_comp (I : X.IdealSheafData) (U : X.Opens) :
    IsPreimmersion ((I.subschemeι ⁻¹ᵁ U).ι ≫ I.subschemeι) := inferInstance

/-- A bijective residue field map of a morphism over `Spec k` is a `k`-algebra isomorphism. -/
def residueAlgEquiv (h : X ⟶ Y) (fY : Y ⟶ Spec (.of k)) (f' : X ⟶ Spec (.of k))
    (hh : h ≫ fY = f') (x : X) (hb : Function.Bijective (h.residueFieldMap x)) :
    letI := residueAlgebra fY (h x)
    letI := residueAlgebra f' x
    Y.residueField (h x) ≃ₐ[k] X.residueField x :=
  letI := residueAlgebra fY (h x)
  letI := residueAlgebra f' x
  AlgEquiv.ofBijective
    { (h.residueFieldMap x).hom with
      commutes' := fun a => residueFieldMap_algebraMap h fY f' hh x a } hb

/-- The residue field of `k[X]` at `(q)` is `AdjoinRoot q`, as `k`-algebras. -/
def resFieldAdjoinRoot (q : k[X]) (hq : Irreducible q) :
    haveI : (Ideal.span {q}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hq
    (Ideal.span {q}).ResidueField ≃ₐ[k] AdjoinRoot q :=
  haveI : (Ideal.span {q}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hq
  ((AlgEquiv.ofBijective (IsScalarTower.toAlgHom k[X] (k[X] ⧸ Ideal.span {q})
    (Ideal.span {q}).ResidueField)
    (Ideal.span {q}).bijective_algebraMap_quotient_residueField).symm.restrictScalars k)

/-- The residue field of `𝔸¹_k` at the closed point `V(q)` is `AdjoinRoot q` as a `k`-algebra. -/
theorem residueField_pt (q : k[X]) (hq : Irreducible q) :
    letI := residueAlgebra (AffLine.toSpec k) (AffLine.pt q hq)
    haveI := Fact.mk hq
    Nonempty ((AffLine k).residueField (AffLine.pt q hq) ≃ₐ[k] AdjoinRoot q) := by
  letI := residueAlgebra (AffLine.toSpec k) (AffLine.pt q hq)
  haveI := Fact.mk hq
  haveI : (Ideal.span {q}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hq
  let x : PrimeSpectrum k[X] := AffLine.pt q hq
  let e1 := (Scheme.Spec.residueFieldIso (.of k[X]) x).commRingCatIsoToRingEquiv
  have hcompat : ∀ a : k, e1 (algebraMap k _ a) =
      algebraMap k x.asIdeal.ResidueField a := by
    intro a
    have step : algebraMap k ((AffLine k).residueField x) a =
        (AffLine k).Γevaluation x ((Scheme.ΓSpecIso (.of k[X])).inv (algebraMap k k[X] a)) := by
      show (AffLine k).Γevaluation x ((AffLine.toSpec k).appTop ((Scheme.ΓSpecIso (.of k)).inv a)) = _
      have := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k k[X]))
      have h2 := congrArg (fun h => h.hom a) this
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
      rw [AffLine.toSpec, ← h2]
      rfl
    have h3 := congrArg (fun h => h.hom (algebraMap k k[X] a))
      (Scheme.Spec.algebraMap_residueFieldIso_inv (.of k[X]) x)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h3
    rw [step]
    have h4 := h3.symm
    refine (congrArg e1 h4).trans ?_
    show (Scheme.Spec.residueFieldIso (.of k[X]) x).hom.hom
      ((Scheme.Spec.residueFieldIso (.of k[X]) x).inv.hom _) = _
    rw [← CommRingCat.comp_apply, Iso.inv_hom_id]
    exact (IsScalarTower.algebraMap_apply k k[X] x.asIdeal.ResidueField a).symm
  have hx : x.asIdeal = Ideal.span {q} := rfl
  exact ⟨(AlgEquiv.ofRingEquiv (f := e1) hcompat).trans (resFieldAdjoinRoot q hq)⟩

end KLOS.S893

end
