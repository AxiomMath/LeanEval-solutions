module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.Etale.F3Kummer
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.Etale.F3Abut
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.Etale.F3Sections
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.Etale.F3HIso
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.MultiplicativeGroupBoundedSiteVanishing
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale.Existence
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ConstantSheafHom

set_option maxSynthPendingDepth 3

/-!
# F3, step 2: the Leray argument (skeleton, sorried lemmas)

See `blueprint/B-LNT-F.md`.  Notation: `Ω = k`, `S = Spec k`, `g : U ⟶ S`, `π : T ⟶ U`,
`μ := muLift B ℓ T`.  The pieces:

* `exists_bigEtaleSite`      a big étale site containing `T, U, Spec k`;
* `Setting.affineCurve`      `U` is an affine smooth curve over `k`;
* `H_iso_sections`           `Hⁿ(X, G) ≅ Γ(Spec k, Rⁿ f_* G)` for `f : X ⟶ Spec k`;
* `H_ulift_finite`           the coefficient universe lift does not change finiteness;
* `H0_constant_finite`       `H⁰(U, const M)` finite for connected `U`, finite `M`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron KLOS.Descent Opposite

universe t u

namespace KLOS.Descent.Lnt.F3

section Plumbing

/-- A big étale site containing `T`, `U` and `Spec k`. -/
theorem exists_bigEtaleSite (k : Type u) [Field k] (T U : Scheme.{u}) :
    ∃ B : BigEtaleSite.{u}, B.Contains T ∧ B.Contains U ∧ B.Contains (Spec (.of k)) := by
  have : Small.{u} ({T, U, Spec (.of k)} : Set Scheme.{u}) :=
    haveI : Finite ({T, U, Spec (.of k)} : Set Scheme.{u}) := Set.toFinite _
    inferInstance
  obtain ⟨B, hB⟩ := BigEtaleSite.exists_contains_of_small ({T, U, Spec (.of k)} : Set Scheme.{u})
  exact ⟨B, hB _ (by simp), hB _ (by simp), hB _ (by simp)⟩

/-- The two instance hypotheses of F1', F2' hold for every big étale site (sheafification on the
over-sites, and the existence of the inverse image for morphisms of the site). -/
theorem bigEtaleSite_instances (B : BigEtaleSite.{u}) :
    (∀ (S T : B.Scheme) (f : T ⟶ S),
      ((smallEtaleBaseChange B f).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
        (SmallEtale.topology B S.obj S.property)
        (SmallEtale.topology B T.obj T.property)).IsRightAdjoint) ∧
    (∀ (T : B.Scheme) (V : SmallEtale B T.obj T.property),
      Nonempty (HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V)
        AddCommGrpCat.{u + 1})) := by
  refine ⟨fun S T f => ?_, fun T V => ⟨inferInstance⟩⟩
  have : HasWeakSheafify (SmallEtale.topology B T.obj T.property) AddCommGrpCat.{u + 1} :=
    inferInstance
  exact (smallEtaleInverseImageAdjunction B f AddCommGrpCat.{u + 1}).isRightAdjoint

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {Cb U T : Scheme.{u}} {cb : Cb ⟶ Spec (.of k)} {j : U ⟶ Cb} {π : T ⟶ U}

end Plumbing

section Sections

variable (B : BigEtaleSite.{u}) (S : B.Scheme)

/-- Sections over the final object of the small étale site of `S`. -/
abbrev sectionsOfFinal (M : Sheaf (SmallEtale.topology B S.obj S.property) AddCommGrpCat.{u + 1}) :
    AddCommGrpCat.{u + 1} :=
  M.obj.obj (op (SmallEtale.final B S.obj S.property))

/-- **`Hⁿ(X, G) ≅ Γ(Spec k, Rⁿ f_* G)`** for `f : X ⟶ Spec k`, `k` separably closed. -/
theorem H_iso_sections {k : Type u} [Field k] [IsSepClosed k] (X : B.Scheme)
    (hS : S.obj = Spec (.of k)) (f : X ⟶ S)
    [HasExt.{u + 1} (Sheaf (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{u + 1})]
    (G : Sheaf (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{u + 1}) (n : ℕ) :
    Nonempty (Sheaf.H.{u + 1} G n ≃
      sectionsOfFinal B S ((BigEtaleSite.higherDirectImage.{u + 1} B f n).obj G)) := by
  obtain ⟨o, p⟩ := S
  dsimp only at hS
  subst hS
  haveI : EnoughInjectives (Sheaf (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{u + 1}) :=
    IsGrothendieckAbelian.enoughInjectives
  exact ⟨((Big.higherDirectImageCompSectionsIso B k p f n).app G).addCommGroupIsoToAddEquiv.symm.toEquiv⟩

/-- Finiteness of sections over the final object of `Spec k` is a Serre class (`k` sep. closed). -/
theorem isSerreClass_finite_sections {k : Type u} [Field k] [IsSepClosed k]
    (hS : S.obj = Spec (.of k)) :
    (show ObjectProperty (Sheaf (SmallEtale.topology B S.obj S.property) AddCommGrpCat.{u + 1})
      from fun M => Finite (sectionsOfFinal B S M)).IsSerreClass :=
  Sections.isSerreClass_finite_sections_aux B S hS

end Sections


section Ulift

variable (B : BigEtaleSite.{u}) (X : Scheme.{u}) (hX : B.Contains X) (ℓ : ℕ)

/-- Coefficient universe: `Hⁿ` of `μ_ℓ` at `AddCommGrpCat.{u}` and of its lift to `AddCommGrpCat.{u + 1}`
are in bijection. -/
theorem H_ulift_equiv
    [HasExt.{u + 1} (Sheaf (SmallEtale.topology B X hX) AddCommGrpCat.{u})]
    [HasExt.{u + 1} (Sheaf (SmallEtale.topology B X hX) AddCommGrpCat.{u + 1})] (n : ℕ) :
    Nonempty (Sheaf.H.{u + 1} (kummerSmallEtale B X hX ℓ).X₁ n ≃
      Sheaf.H.{u + 1} (muLift B ℓ ⟨X, hX⟩) n) := by
  obtain ⟨h1, h2⟩ := boundedSmallEtaleUlift_properties.{u + 1} B X hX
  haveI := h1
  haveI := h2
  exact ⟨(Stacks.Cohomology.CoefficientLift.sheafHUliftAddEquiv.{u, u + 1, u + 1, u + 1}
      (SmallEtale.topology B X hX) (kummerSmallEtale B X hX ℓ).X₁ n).toEquiv⟩

theorem finite_H_kummer_of_finite_H_lift
    [HasExt.{u + 1} (Sheaf (SmallEtale.topology B X hX) AddCommGrpCat.{u})]
    [HasExt.{u + 1} (Sheaf (SmallEtale.topology B X hX) AddCommGrpCat.{u + 1})] (n : ℕ)
    (h : Finite (Sheaf.H.{u + 1} (muLift B ℓ ⟨X, hX⟩) n)) :
    Finite (Sheaf.H.{u + 1} (kummerSmallEtale B X hX ℓ).X₁ n) :=
  Finite.of_equiv _ (H_ulift_equiv B X hX ℓ n).some.symm

theorem finite_H_lift_of_finite_H_kummer
    [HasExt.{u + 1} (Sheaf (SmallEtale.topology B X hX) AddCommGrpCat.{u})]
    [HasExt.{u + 1} (Sheaf (SmallEtale.topology B X hX) AddCommGrpCat.{u + 1})] (n : ℕ)
    (h : Finite (Sheaf.H.{u + 1} (kummerSmallEtale B X hX ℓ).X₁ n)) :
    Finite (Sheaf.H.{u + 1} (muLift B ℓ ⟨X, hX⟩) n) :=
  Finite.of_equiv _ (H_ulift_equiv B X hX ℓ n).some

end Ulift


end KLOS.Descent.Lnt.F3

end
