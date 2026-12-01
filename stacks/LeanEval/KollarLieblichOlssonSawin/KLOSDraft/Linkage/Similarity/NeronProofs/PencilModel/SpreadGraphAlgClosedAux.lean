module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadHyp
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadSteinData

set_option maxSynthPendingDepth 3

/-!
# Auxiliary lemmas for `graphZ_algClosed`: transfer along a birational morphism
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial

universe u

namespace KLOS.Lsim

/-- Pure algebra: transfer of "algebraically closed" along a bijection and an injection. -/
theorem algClosed_aux {K F B E : Type*} [Field K] [CommRing F] [Algebra K F] [CommRing B]
    [CommRing E] (iK : K →+* B) (φ : F →+* E) (germ : B →+* E) (hφ : Function.Bijective φ)
    (hg : Function.Injective germ) (hcomp : φ.comp (algebraMap K F) = germ.comp iK)
    (halg : ∀ a : F, IsAlgebraic K a → a ∈ Set.range (algebraMap K F)) (b : B)
    (hb : ∃ q : K[X], q ≠ 0 ∧ q.eval₂ iK b = 0) : ∃ c : K, iK c = b := by
  obtain ⟨a, ha⟩ := hφ.2 (germ b)
  obtain ⟨q, hq0, hq⟩ := hb
  have hal : IsAlgebraic K a := by
    refine ⟨q, hq0, ?_⟩
    apply hφ.1
    rw [aeval_def, map_zero, Polynomial.hom_eval₂, hcomp, ha, ← Polynomial.hom_eval₂, hq,
      map_zero]
  obtain ⟨c, hc⟩ := halg a hal
  refine ⟨c, hg ?_⟩
  have h2 := congrArg (fun f => f c) hcomp
  simp only [RingHom.comp_apply] at h2
  rw [← h2, hc, ha]

/-- Transfer of the algebraic-closedness of `K` in `K(S)` to the global functions of an integral
`X` over `S` whose generic point maps to the generic point of `S` with an isomorphic stalk map. -/
theorem algClosed_of_generic {S X : Scheme.{u}} {K : Type u} [Field K] [IsIntegral S]
    [IsIntegral X] (gS : S ⟶ Spec (.of K)) (π : X ⟶ S)
    (hξ : π.base (genericPoint X) = genericPoint S)
    [IsIso (π.stalkMap (genericPoint X))]
    (halg : letI := functionFieldAlgebra gS
      ∀ a : S.functionField, IsAlgebraic K a → a ∈ Set.range (algebraMap K S.functionField))
    (b : Γ(X, ⊤))
    (hb : ∃ q : K[X], q ≠ 0 ∧ q.eval₂ (fRing (π ≫ gS)).hom b = 0) :
    ∃ c : K, (fRing (π ≫ gS)).hom c = b := by
  set ξ := genericPoint X with hξdef
  have hins : Inseparable (genericPoint S) (π.base ξ) := by rw [hξ]
  let φ : S.functionField ⟶ X.presheaf.stalk ξ :=
    (S.presheaf.stalkCongr hins).hom ≫ π.stalkMap ξ
  haveI : IsIso φ := by unfold φ; infer_instance
  have hφgerm : ∀ s : Γ(S, ⊤), φ.hom ((S.presheaf.germ ⊤ (genericPoint S) trivial).hom s) =
      (X.presheaf.germ ⊤ ξ trivial).hom (π.appTop.hom s) := by
    intro s
    have h1 : S.presheaf.germ ⊤ (genericPoint S) trivial ≫ (S.presheaf.stalkCongr hins).hom =
        S.presheaf.germ ⊤ (π.base ξ) trivial := by
      rw [TopCat.Presheaf.stalkCongr_hom]
      exact S.presheaf.germ_stalkSpecializes (U := ⊤) (y := genericPoint S) (Set.mem_univ _) hins.ge
    have h2 := Scheme.Hom.germ_stalkMap π ⊤ ξ trivial
    have h4 := congrArg (fun f => f.hom s) (congrArg (· ≫ π.stalkMap ξ) h1)
    have h5 := congrArg (fun f => f.hom s) h2
    simp only [Category.assoc] at h4 h5
    exact h4.trans h5
  letI : Algebra K S.functionField := functionFieldAlgebra gS
  have hcomp : φ.hom.comp (algebraMap K S.functionField) =
      (X.presheaf.germ ⊤ ξ trivial).hom.comp (fRing (π ≫ gS)).hom := by
    ext c
    have := hφgerm (gS.appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom c))
    refine this.trans ?_
    rfl
  exact algClosed_aux (fRing (π ≫ gS)).hom φ.hom (X.presheaf.germ ⊤ ξ trivial).hom
    (ConcreteCategory.bijective_of_isIso φ)
    (germ_injective_of_isIntegral (X := X) (U := ⊤) ξ trivial) hcomp halg b hb

end KLOS.Lsim

end
