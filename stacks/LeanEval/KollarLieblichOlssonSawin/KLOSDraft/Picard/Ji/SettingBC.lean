module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelExtBCB
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelExtBCC
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelExtBCD
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelZero
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.Defs
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceBaseChange.Basic

set_option maxSynthPendingDepth 3

/-!
# `SettingPn` is stable under base change (copy of the relevant part of `KernelExt.lean`)

`KLOSDraft.Picard.Ji.KernelExt` imports `NTDm` and hence (transitively) `RelJacobianBC`, so the
base change layer needed by `RelJacobianKer` is duplicated here (namespace `KLOS.Ji.SettingBC`)
to avoid an import cycle.  Statements and proofs are verbatim copies of `KLOS.Ji.Ext.bcMapEq`,
`specK`, `jBC`, `settingPn_bc` and their lemmas.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Order Classical Stacks.Ample
  KLOS.LeanEvalDefs KLOS.Neron

universe u

namespace KLOS.Ji.SettingBC

section BC

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]

open KLOS.Lefschetz in
/-- The structure morphism `Spec K ⟶ Spec k`. -/
abbrev specK : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k K))

/-- Base change of a morphism `a : A ⟶ B` of `k`-schemes, with the structure morphism of the source
given as `h'` with `a ≫ g = h'` (so that the source can be, e.g., `T` over `Spec k` through
`π ≫ j ≫ toSpec`). -/
def bcMapEq {A B : Scheme.{u}} (a : A ⟶ B) {g : B ⟶ Spec (.of k)} {h' : A ⟶ Spec (.of k)}
    (hh : a ≫ g = h') : Bertini.baseChange h' K ⟶ Bertini.baseChange g K :=
  pullback.lift (pullback.fst _ _ ≫ a) (pullback.snd _ _)
    (by rw [Category.assoc, hh, pullback.condition])

theorem bcMapEq_fst {A B : Scheme.{u}} (a : A ⟶ B) {g : B ⟶ Spec (.of k)}
    {h' : A ⟶ Spec (.of k)} (hh : a ≫ g = h') :
    bcMapEq K a hh ≫ Lefschetz.bcProj g K = Lefschetz.bcProj h' K ≫ a := by
  unfold bcMapEq; exact pullback.lift_fst _ _ _

theorem bcMapEq_snd {A B : Scheme.{u}} (a : A ⟶ B) {g : B ⟶ Spec (.of k)}
    {h' : A ⟶ Spec (.of k)} (hh : a ≫ g = h') :
    bcMapEq K a hh ≫ Lefschetz.bcStruct g K = Lefschetz.bcStruct h' K := by
  unfold bcMapEq; exact pullback.lift_snd _ _ _

theorem bcMap_eq_bcMapEq {Z X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (ι : Z ⟶ X) :
    Lefschetz.bcMap (f := f) K ι = bcMapEq K ι rfl := rfl

theorem bcMapEq_comp {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) {g : C ⟶ Spec (.of k)}
    {h' : B ⟶ Spec (.of k)} {h'' : A ⟶ Spec (.of k)} (hh : b ≫ g = h') (hh' : a ≫ h' = h'') :
    bcMapEq K a hh' ≫ bcMapEq K b hh = bcMapEq K (a ≫ b) (by rw [Category.assoc, hh, hh']) := by
  refine pullback.hom_ext ?_ ?_
  · show (bcMapEq K a hh' ≫ bcMapEq K b hh) ≫ Lefschetz.bcProj g K =
      bcMapEq K (a ≫ b) _ ≫ Lefschetz.bcProj g K
    rw [Category.assoc, bcMapEq_fst, ← Category.assoc, bcMapEq_fst, Category.assoc,
      bcMapEq_fst]
  · show (bcMapEq K a hh' ≫ bcMapEq K b hh) ≫ Lefschetz.bcStruct g K =
      bcMapEq K (a ≫ b) _ ≫ Lefschetz.bcStruct g K
    rw [Category.assoc, bcMapEq_snd, bcMapEq_snd, bcMapEq_snd]

/-- The square defining `bcMapEq` is cartesian. -/
theorem isPullback_bcMapEq {A B : Scheme.{u}} (a : A ⟶ B) {g : B ⟶ Spec (.of k)}
    {h' : A ⟶ Spec (.of k)} (hh : a ≫ g = h') :
    IsPullback (bcMapEq K a hh) (Lefschetz.bcProj h' K) (Lefschetz.bcProj g K) a := by
  subst hh
  refine IsPullback.of_right ?_ (bcMapEq_fst K a rfl) (IsPullback.of_hasPullback g (specK K)).flip
  rw [bcMapEq_snd]
  exact (IsPullback.of_hasPullback (a ≫ g) (specK K)).flip


variable {m : ℕ}

/-- The base change `j_K : U_K ⟶ ℙᵐ_K` (in the model `Pn K m`) of `j : U ⟶ Pn k m`, where
`U_K = U ×_k K` with the structure morphism `j ≫ Pn.toSpec`. -/
def jBC {U : Scheme.{u}} (j : U ⟶ Pn k m) :
    Bertini.baseChange (j ≫ Pn.toSpec k m) K ⟶ Pn K m :=
  (isPullback_projectiveSpaceOverMap m (specK K)).lift
    (Lefschetz.bcProj (j ≫ Pn.toSpec k m) K ≫ j ≫ (pnIso k m).hom)
    (Lefschetz.bcStruct (j ≫ Pn.toSpec k m) K) (by
      rw [Category.assoc, Category.assoc]
      erw [pnIso_hom_fst]
      exact pullback.condition) ≫ (pnIso K m).inv

theorem jBC_comp_pnIso {U : Scheme.{u}} (j : U ⟶ Pn k m) :
    jBC K j ≫ (pnIso K m).hom =
      (isPullback_projectiveSpaceOverMap m (specK K)).lift
        (Lefschetz.bcProj (j ≫ Pn.toSpec k m) K ≫ j ≫ (pnIso k m).hom)
        (Lefschetz.bcStruct (j ≫ Pn.toSpec k m) K) (by
          rw [Category.assoc, Category.assoc]
          erw [pnIso_hom_fst]
          exact pullback.condition) := by
  simp [jBC]

theorem jBC_toSpec {U : Scheme.{u}} (j : U ⟶ Pn k m) :
    jBC K j ≫ Pn.toSpec K m = Lefschetz.bcStruct (j ≫ Pn.toSpec k m) K := by
  rw [← pnIso_hom_fst K m, ← Category.assoc, jBC_comp_pnIso]
  exact (isPullback_projectiveSpaceOverMap m (specK K)).lift_snd _ _ _


end BC

section BCFacts2

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K] {m : ℕ}
variable {U T : Scheme.{u}} {j : U ⟶ Pn k m} {π : T ⟶ U}

/-- **`SettingPn` is stable under base change** (`U_K ⊆ ℙᵐ_K` is open, nonempty, not everything;
`T_K → U_K` is smooth projective of relative dimension one; the geometric fibres of `π_K` are
fibres of `π`). -/
theorem settingPn_bc (hS : SettingPn k m U T j π) :
    SettingPn K m (Bertini.baseChange (j ≫ Pn.toSpec k m) K)
      (Bertini.baseChange (π ≫ j ≫ Pn.toSpec k m) K) (jBC K j)
      (bcMapEq (k := k) K π (g := j ≫ Pn.toSpec k m) rfl) := by
  have hP := isPullback_projectiveSpaceOverMap m (specK (k := k) K)
  have hpb : IsPullback (jBC K j ≫ (pnIso K m).hom)
      (Lefschetz.bcProj (j ≫ Pn.toSpec k m) K) (projectiveSpaceOverMap m (specK (k := k) K))
      (j ≫ (pnIso k m).hom) := by
    rw [jBC_comp_pnIso]
    refine KLOS.Ji.BC.isPullback_of_lift hP (j ≫ (pnIso k m).hom) ?_ (hP.lift_fst _ _ _)
      (hP.lift_snd _ _ _)
    rw [Category.assoc]; erw [pnIso_hom_fst]
  have hπ := isPullback_bcMapEq (k := k) K π (g := j ≫ Pn.toSpec k m) rfl
  haveI := hS.isOpenImmersion
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : IsOpenImmersion (jBC K j ≫ (pnIso K m).hom) :=
      MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpb.flip inferInstance
    have h2 : IsOpenImmersion ((jBC K j ≫ (pnIso K m).hom) ≫ (pnIso K m).inv) := inferInstance
    simpa using h2
  · obtain ⟨u⟩ := hS.nonempty
    have hs : Function.Surjective (Lefschetz.bcProj (j ≫ Pn.toSpec k m) K) :=
      KLOS.Ji.BC.surjective_fst_of_isPullback (IsPullback.of_hasPullback _ _)
        (KLOS.Ji.BC.surjective_specMap_field (algebraMap k K)).surj
    obtain ⟨y, _⟩ := hs u
    exact ⟨y⟩
  · intro hsurj
    apply hS.notSurjective
    have hs : Function.Surjective (jBC K j ≫ (pnIso K m).hom) := by
      intro y
      obtain ⟨z, hz⟩ := hsurj ((pnIso K m).inv y)
      exact ⟨z, by simp [hz]⟩
    have hpm : Function.Surjective (projectiveSpaceOverMap m (specK (k := k) K)) :=
      KLOS.Ji.BC.surjective_fst_of_isPullback hP
        (KLOS.Ji.BC.surjective_specMap_field (algebraMap k K)).surj
    intro x
    obtain ⟨w, hw⟩ := hpm ((pnIso k m).hom x)
    obtain ⟨z, hz⟩ := hs w
    refine ⟨Lefschetz.bcProj (j ≫ Pn.toSpec k m) K z, ?_⟩
    have h3 : ((jBC K j ≫ (pnIso K m).hom) ≫ projectiveSpaceOverMap m (specK (k := k) K)) z =
        (Lefschetz.bcProj (j ≫ Pn.toSpec k m) K ≫ j ≫ (pnIso k m).hom) z := by rw [hpb.w]
    rw [Scheme.Hom.comp_apply, hz, hw] at h3
    simp only [Scheme.Hom.comp_apply] at h3
    have := congrArg (pnIso k m).inv h3
    simpa using this.symm
  · haveI := smoothOfRelativeDimension_isStableUnderBaseChange 1
    exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) hπ.flip hS.smooth
  · exact KLOS.Ji.BC.isProjectiveMorphism_of_isPullback hπ.flip hS.projective
  · exact KLOS.Ji.BC.geomConnectedFibres_of_isPullback hπ.flip hS.connected


end BCFacts2

end KLOS.Ji.SettingBC

end
