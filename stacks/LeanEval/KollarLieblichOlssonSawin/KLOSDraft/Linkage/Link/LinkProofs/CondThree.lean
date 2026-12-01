module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LinkProofs.Basic

set_option maxSynthPendingDepth 3

/-!
# `condThree_of_coker` (book 8.7.7, Step 6, algebra/scheme part)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.LP

theorem nonempty_of_topologicalKrullDim_eq {X : Type*} [TopologicalSpace X] (S : Set X) {n : ℕ}
    (h : topologicalKrullDim S = n) : S.Nonempty := by
  by_contra hS
  rw [Set.not_nonempty_iff_eq_empty] at hS
  subst hS
  have : IsEmpty (TopologicalSpace.IrreducibleCloseds (↥(∅ : Set X))) :=
    ⟨fun c => by
      obtain ⟨x, _⟩ := c.2.nonempty
      exact x.2.elim⟩
  unfold topologicalKrullDim at h
  rw [Order.krullDim_eq_bot] at h
  simp at h

/-- The two black boxes of 10.4.9 combine to surjectivity. -/
theorem surjective_of_coker {k A B : Type*} [Field k] [CharZero k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Module.Finite k A] [Module.Finite k B] (φ : A →ₐ[k] B)
    (h1 : CokerQRankFinite (φ : A →+* B))
    (h2 : Module.Finite ℚ k → CokerTorsion (φ : A →+* B)) : Function.Surjective φ := by
  rcases (finiteRank_coker_iff φ).1 h1 with h | ⟨hk, _⟩
  · exact h
  · exact (torsion_coker_iff φ).1 (h2 hk)

theorem moduleFinite_gamma {k : Type u} [Field k] {T : Scheme.{u}} (g : T ⟶ Spec (.of k))
    (h : g.appTop.hom.Finite) : letI := gammaAlg g; Module.Finite k Γ(T, ⊤) := by
  letI := gammaAlg g
  have : (algebraMap k Γ(T, ⊤)).Finite := by
    have e : algebraMap k Γ(T, ⊤) = g.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom := rfl
    rw [e]
    exact h.comp (RingHom.Finite.of_surjective _ (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm.surjective)
  exact RingHom.finite_algebraMap.1 this

theorem condThree_of_coker_aux {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] {f : X ⟶ Spec (.of k)} [IsProper f]
    (Z W : Set X) (hZ : IsClosed Z ∧ IsIrreducible Z) (hW : IsClosed W ∧ IsIrreducible W)
    (hdim : topologicalKrullDim (Z ∩ W : Set X) = (0 : ℕ))
    (h1 : CokerQRankFinite (Limits.pullback.fst (redSubι Z) (redSubι W)).appTop.hom)
    (h2 : Module.Finite ℚ k →
      CokerTorsion (Limits.pullback.fst (redSubι Z) (redSubι W)).appTop.hom) :
    CondThree Z W := by
  haveI := redSub_isIntegral hZ
  have hne : Nonempty (interSch Z W) := by
    obtain ⟨x, hx⟩ := nonempty_of_topologicalKrullDim_eq _ hdim
    rw [← range_ιT hZ.1 hW.1] at hx
    obtain ⟨y, _⟩ := hx
    exact ⟨y⟩
  haveI : IsFinite (ιT Z W ≫ f) := isFinite_interSch hZ.1 hW.1 hdim
  haveI : IsAffine (interSch Z W) := isAffine_of_isAffineHom (ιT Z W ≫ f)
  letI algA := gammaAlg (redSubι Z ≫ f)
  letI algB := gammaAlg (ιT Z W ≫ f)
  have hfA : IsField Γ(redSub Z, ⊤) := isField_of_universallyClosed k (redSubι Z ≫ f)
  haveI : Module.Finite k Γ(redSub Z, ⊤) :=
    moduleFinite_gamma _ (finite_appTop_of_universallyClosed k (redSubι Z ≫ f))
  haveI : Module.Finite k Γ(interSch Z W, ⊤) := moduleFinite_gamma _ (Scheme.Hom.finite_appTop _)
  haveI : Nontrivial Γ(interSch Z W, ⊤) := by
    have : Nonempty (⊤ : (interSch Z W).Opens) := ⟨⟨hne.some, trivial⟩⟩
    infer_instance
  let φ : Γ(redSub Z, ⊤) →ₐ[k] Γ(interSch Z W, ⊤) :=
    { (Limits.pullback.fst (redSubι Z) (redSubι W)).appTop.hom with
      commutes' := fun a => by
        have e : ιT Z W ≫ f =
            Limits.pullback.fst (redSubι Z) (redSubι W) ≫ (redSubι Z ≫ f) := by
          unfold ιT; exact Category.assoc _ _ _
        change (Limits.pullback.fst (redSubι Z) (redSubι W)).appTop.hom
            ((redSubι Z ≫ f).appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom a)) =
          (ιT Z W ≫ f).appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom a)
        rw [e, Scheme.Hom.comp_appTop]
        rfl }
  have hsurj : Function.Surjective φ := surjective_of_coker φ h1 h2
  letI : Field Γ(redSub Z, ⊤) := hfA.toField
  have hinj : Function.Injective φ := (φ : Γ(redSub Z, ⊤) →+* Γ(interSch Z W, ⊤)).injective
  have hbij : Function.Bijective φ := ⟨hinj, hsurj⟩
  let e := RingEquiv.ofBijective (φ : Γ(redSub Z, ⊤) →+* Γ(interSch Z W, ⊤)) hbij
  haveI : IsReduced Γ(interSch Z W, ⊤) :=
    isReduced_of_injective e.symm.toRingHom e.symm.injective
  haveI : IsReduced (Spec Γ(interSch Z W, ⊤)) := inferInstance
  haveI : IsReduced (interSch Z W) :=
    isReduced_of_isOpenImmersion (interSch Z W).isoSpec.hom
  exact ⟨inferInstance, Or.inl hbij⟩

end KLOS.Link.LP

end
