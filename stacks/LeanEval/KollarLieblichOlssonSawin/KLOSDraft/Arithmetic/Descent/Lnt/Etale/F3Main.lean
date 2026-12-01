module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.Etale.F3Skeleton
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.Etale.F3Abut
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.Etale.F2prime
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.Etale.F1W1

set_option maxSynthPendingDepth 3

/-!
# F3, step 3: assembly of `finite_pic_quot_total` from F1, F2 and the pieces of `F3Skeleton`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron KLOS.Descent Opposite

universe t u

namespace KLOS.Descent.Lnt.F3

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {Cb U T : Scheme.{u}} {cb : Cb ⟶ Spec (.of k)} {j : U ⟶ Cb} {π : T ⟶ U}

attribute [local instance] HasDerivedCategory.standard
  AlgebraicGeometry.SmallEtale.isGrothendieckAbelian_sheaf_succ
attribute [local instance 2000]
  HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section Aux

variable (B : BigEtaleSite.{u}) (S : B.Scheme) {k : Type u} [Field k] [IsSepClosed k]
  (hS : S.obj = Spec (.of k)) {X : B.Scheme} (f : X ⟶ S)
  [HasExt.{u + 1} (Sheaf (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{u + 1})]
  (G : Sheaf (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{u + 1}) (n : ℕ)

include hS in
theorem finite_sections_of_finite_H (h : Finite (Sheaf.H.{u + 1} G n)) :
    Finite (sectionsOfFinal B S ((BigEtaleSite.higherDirectImage.{u + 1} B f n).obj G)) :=
  Finite.of_equiv _ (H_iso_sections B S (k := k) X hS f G n).some

include hS in
theorem finite_H_of_finite_sections
    (h : Finite (sectionsOfFinal B S ((BigEtaleSite.higherDirectImage.{u + 1} B f n).obj G))) :
    Finite (Sheaf.H.{u + 1} G n) :=
  Finite.of_equiv _ (H_iso_sections B S (k := k) X hS f G n).some.symm

end Aux

attribute [local instance] smallEtaleSheaf_hasExt in
/-- `H²_ét(T, μ_ℓ)` (lifted to `AddCommGrpCat.{u + 1}`) is finite: Leray for `T ⟶ U ⟶ Spec k`;
every `E₂^{p,q} = H^p(U, R^qπ_*μ_ℓ)` is finite by F1' and F2'. -/
theorem finite_H2_muLift (h : GSetting k Cb U T cb j π) (ℓ : ℕ) [Fact ℓ.Prime]
    (B : BigEtaleSite.{u}) (hT : B.Contains T) (hU : B.Contains U)
    (hS : B.Contains (Spec (.of k)))
    [∀ (S T : B.Scheme) (f : T ⟶ S),
      ((smallEtaleBaseChange B f).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
        (SmallEtale.topology B S.obj S.property)
        (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
    [∀ (T : B.Scheme) (V : SmallEtale B T.obj T.property),
      HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V) AddCommGrpCat.{u + 1}] :
    Finite (Sheaf.H.{u + 1} (muLift B ℓ (B.obj T hT)) 2) := by
  let Sb : B.Scheme := B.obj _ hS
  let Ub : B.Scheme := B.obj U hU
  let Tb : B.Scheme := B.obj T hT
  let π' : Tb ⟶ Ub := ⟨π⟩
  let g : Ub ⟶ Sb := ⟨j ≫ cb⟩
  let F := muLift B ℓ Tb
  obtain ⟨E, hE2, hzero, habuts, hiso⟩ :=
    BigEtaleSite.exists_abutsTo_leraySpectralSequence_comp B π' g F
  let P : ObjectProperty (Sheaf (SmallEtale.topology B Sb.obj Sb.property)
      AddCommGrpCat.{u + 1}) := fun M => Finite (sectionsOfFinal B Sb M)
  haveI : P.IsSerreClass := isSerreClass_finite_sections B Sb (k := k) rfl
  haveI := h.isOpenImmersion
  haveI := h.smooth_cb
  haveI := h.isSeparated_cb
  haveI : LocallyOfFiniteType (j ≫ cb) := inferInstance
  haveI := h.noetherianSpace_U
  haveI : QuasiCompact (j ≫ cb) := inferInstance
  haveI : IsSeparated (j ≫ cb) := inferInstance
  have hE : ∀ p q : ℕ, P ((BigEtaleSite.higherDirectImage.{u + 1} B g p).obj
      ((BigEtaleSite.higherDirectImage.{u + 1} B π' q).obj F)) := fun p q =>
    finite_sections_of_finite_H B Sb (k := k) rfl g _ p
      (finite_etaleH_of_isConstructibleAbelianSheaf_of_isSeparated.{u + 1, u} B Ub (j ≫ cb)
        h.topologicalKrullDim_U_le _
        (isConstructibleAbelianSheaf_higherDirectImage_muLift B Tb Ub π' ℓ h q) p)
  have hP : P (((B.smallPushforward (π' ≫ g) AddCommGrpCat.{u + 1}).rightDerivedPlus 2).obj F) := by
    refine AbutsTo_prop_degree P habuts (r := 2) zero_le_two 2 (fun p q hpq => ?_)
    by_cases hneg : p < 0 ∨ q < 0
    · exact P.prop_of_isZero (hzero p q hneg)
    · push Not at hneg
      obtain ⟨hp, hq⟩ := hneg
      obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hp
      obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hq
      exact P.prop_of_iso (hE2 p q).some.symm (hE p q)
  have hP' : P ((BigEtaleSite.higherDirectImage.{u + 1} B (π' ≫ g) 2).obj F) :=
    P.prop_of_iso (hiso 2).some hP
  exact finite_H_of_finite_sections B Sb (k := k) rfl (π' ≫ g) F 2 hP'

attribute [local instance] smallEtaleSheaf_hasExt in
/-- **F3**, proved from F1, F2 (through `finite_H2_muLift`) and the plumbing lemmas. -/
theorem finite_pic_quot_total' (h : GSetting k Cb U T cb j π) (ℓ : ℕ) [Fact ℓ.Prime] :
    Finite (Pic T ⧸ mulRange (Pic T) ℓ) := by
  obtain ⟨B, hT, hU, hS⟩ := exists_bigEtaleSite k T U
  obtain ⟨hRA, hWS⟩ := bigEtaleSite_instances B
  haveI := hRA
  haveI : ∀ (T : B.Scheme) (V : SmallEtale B T.obj T.property),
      HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V) AddCommGrpCat.{u + 1} :=
    fun T V => (hWS T V).some
  have hℓ : IsUnit (ℓ : k) := (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero).isUnit
  exact finite_pic_quot_of_finite_H2.{u + 1, u} B T hT (π ≫ j ≫ cb) ℓ hℓ
    (finite_H_kummer_of_finite_H_lift B T hT ℓ 2 (finite_H2_muLift h ℓ B hT hU hS))

end KLOS.Descent.Lnt.F3

end
