module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N3.Setup

set_option maxSynthPendingDepth 3

/-!
# N3.4: uniqueness over a place (valuative criterion)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Chow.N3

/-- `Spec K ⟶ Spec R` is dominant for `R ⊆ K` a domain with fraction field `K`. -/
instance isDominant_spec_algebraMap (R K : Type u) [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] :
    IsDominant (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
  rw [isDominant_iff]
  have : DenseRange (PrimeSpectrum.comap (algebraMap R K)) := by
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
    intro x hx
    have : x = 0 := (IsFractionRing.injective R K) (by simpa using hx)
    simp [this]
  exact this

/-- Two morphisms `Spec R ⟶ Spec k` agreeing on `Spec K` are equal. -/
theorem hom_ext_spec {R K : Type u} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {S : CommRingCat.{u}} {u v : Spec (CommRingCat.of R) ⟶ Spec S}
    (h : Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ u =
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ v) : u = v :=
  ext_of_isDominant_of_isSeparated
    (Spec.map (CommRingCat.ofHom ((Int.castRingHom S).comp (ULift.ringEquiv : ULift ℤ ≃+* ℤ).toRingHom)))
    (specULiftZIsTerminal.hom_ext _ _) _ h

variable {V X C : Scheme.{u}} [IsIntegral V] [IsIntegral X] [IsIntegral C]

/-- **Valuative criterion step.** If a valuation ring `𝒪_{X,y'} ⊇ ψ(𝒪_{C,c})` dominates (via a local
map `ψ`, compatible with the embeddings into `K(X)`), then there is a point of `V` over `c` and
`y'`. -/
theorem exists_point_over {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) [IsSeparated f]
    (π : V ⟶ C) [IsDominant π]
    [IsProper π] (χ : V ⟶ X) (hχ : IsBirational χ) (c : C) (y' : X)
    [ValuationRing (X.presheaf.stalk y')]
    (ψ : C.presheaf.stalk c →+* X.presheaf.stalk y') [IsLocalHom ψ]
    (hψ : (algebraMap (X.presheaf.stalk y') X.functionField).comp ψ = iotaC hχ π c) :
    ∃ ξ : V, π ξ = c ∧ χ ξ = y' := by
  let R := X.presheaf.stalk y'
  let K := X.functionField
  have hexist : ValuativeCriterion.Existence π := by
    have h : UniversallyClosed π := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  have hspec : π (genericPoint V) ⤳ c := by
    rw [map_genericPoint π]; exact genericPoint_specializes c
  let alg := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let i₁ : Spec (CommRingCat.of K) ⟶ V := Spec.map (eK hχ) ≫ V.fromSpecStalk (genericPoint V)
  let i₂ : Spec (CommRingCat.of R) ⟶ C := Spec.map (CommRingCat.ofHom ψ) ≫ C.fromSpecStalk c
  have hsq : i₁ ≫ π = alg ≫ i₂ := by
    have e1 : i₁ ≫ π = Spec.map (eK hχ) ≫ Spec.map (π.stalkMap (genericPoint V)) ≫
        Spec.map (C.presheaf.stalkSpecializes hspec) ≫ C.fromSpecStalk c := by
      simp only [i₁, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk,
        Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    have e2 : alg ≫ i₂ = Spec.map (CommRingCat.ofHom ψ ≫ CommRingCat.ofHom (algebraMap R K)) ≫
        C.fromSpecStalk c := by
      simp only [alg, i₂, Spec.map_comp, Category.assoc]
    rw [e1, e2, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    congr 2
    ext r
    have h1 := congrArg (fun g => g r) hψ
    simp only [RingHom.comp_apply] at h1
    rw [iotaC_apply hχ π c hspec r] at h1
    exact h1.symm
  let S : ValuativeCommSq π :=
    { R := ↑R, K := ↑K, i₁ := i₁, i₂ := i₂, commSq := ⟨hsq⟩ }
  obtain ⟨⟨l, hl1, hl2⟩⟩ := (hexist S).exists_lift
  have hU : alg ≫ l ≫ χ = alg ≫ X.fromSpecStalk y' := by
    haveI := isIso_stalkMap_generic hχ
    have key : χ.stalkMap (genericPoint V) ≫ eK hχ =
        X.presheaf.stalkSpecializes (genericPoint_specializes (χ (genericPoint V))) := by
      simp [eK]
    have h1 : alg ≫ X.fromSpecStalk y' = X.fromSpecStalk (genericPoint X) :=
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes y')
    rw [h1, ← Category.assoc, hl1]
    change Spec.map (eK hχ) ≫ V.fromSpecStalk (genericPoint V) ≫ χ = _
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Category.assoc, ← Spec.map_comp, key,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  have hf : (l ≫ χ) ≫ f = X.fromSpecStalk y' ≫ f := by
    refine hom_ext_spec (R := ↑R) (K := ↑K) ?_
    have := congrArg (fun g => g ≫ f) hU
    simpa only [Category.assoc] using this
  have hg : l ≫ χ = X.fromSpecStalk y' :=
    ext_of_isDominant_of_isSeparated f hf alg hU
  let l' : Spec (X.presheaf.stalk y') ⟶ V := l
  have hl2' : l' ≫ π = i₂ := hl2
  have hg' : l' ≫ χ = X.fromSpecStalk y' := hg
  obtain ⟨p, hp1, hp2⟩ : ∃ p : Spec (X.presheaf.stalk y'), X.fromSpecStalk y' p = y' ∧
      C.fromSpecStalk c (Spec.map (CommRingCat.ofHom ψ) p) = c :=
    ⟨IsLocalRing.closedPoint _, Scheme.fromSpecStalk_closedPoint, by
      rw [Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]⟩
  refine ⟨l' p, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, hl2']
    exact hp2
  · rw [← Scheme.Hom.comp_apply, hg']
    exact hp1

end KLOS.Chow.N3

end
