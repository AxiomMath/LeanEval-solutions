module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelExt.NoHk

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
end Ext

end KLOS.Ji

end
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Order Classical Stacks.Ample
  KLOS.LeanEvalDefs KLOS.Neron

universe u

namespace KLOS.Ji

namespace Ext

/-! ### Base change of the data of `lefschetzGood_of_goodFibre` -/

section BC

-- `specK`, `bcMapEq`, … live in `KernelExtBCMap.lean`

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]

theorem bcMap_eq_bcMapEq {Z X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (ι : Z ⟶ X) :
    Lefschetz.bcMap (f := f) K ι = bcMapEq K ι rfl := rfl


variable {m : ℕ}

/-- The base change `q_K : X'_K ⟶ ℙᵐ_K` of a morphism `q : X' ⟶ ℙᵐ_k` over `Spec k`
(`ℙᵐ_K = ℙᵐ_k ×_k K`, `isPullback_projectiveSpaceOverMap`). -/
def qBC {X' : Scheme.{u}} {g : X' ⟶ Spec (.of k)}
    (q : X' ⟶ projectiveSpaceOver m (Spec (.of k)))
    (hq : q ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k) = g) :
    Bertini.baseChange g K ⟶ projectiveSpaceOver m (Spec (.of K)) :=
  (isPullback_projectiveSpaceOverMap m (specK K)).lift (Lefschetz.bcProj g K ≫ q)
    (Lefschetz.bcStruct g K) (by
      rw [Category.assoc]
      erw [hq]
      exact pullback.condition)

theorem qBC_fst {X' : Scheme.{u}} {g : X' ⟶ Spec (.of k)}
    (q : X' ⟶ projectiveSpaceOver m (Spec (.of k)))
    (hq : q ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k) = g) :
    qBC K q hq ≫ projectiveSpaceOverMap m (specK K) = Lefschetz.bcProj g K ≫ q :=
  (isPullback_projectiveSpaceOverMap m (specK K)).lift_fst _ _ _

theorem qBC_snd {X' : Scheme.{u}} {g : X' ⟶ Spec (.of k)}
    (q : X' ⟶ projectiveSpaceOver m (Spec (.of k)))
    (hq : q ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k) = g) :
    qBC K q hq ≫ projectiveSpaceOver m (Spec (.of K)) ↘ Spec (.of K) = Lefschetz.bcStruct g K :=
  (isPullback_projectiveSpaceOverMap m (specK K)).lift_snd _ _ _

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

/-- The base change `u_K : Spec K ⟶ U_K` of a rational point `u` of `U`. -/
def uBC {U : Scheme.{u}} (j : U ⟶ Pn k m) (u : RatPt (j ≫ Pn.toSpec k m)) :
    RatPt (jBC K j ≫ Pn.toSpec K m) :=
  ⟨pullback.lift (specK K ≫ u.1) (𝟙 _) (by rw [Category.assoc, u.2]; simp), by
    rw [jBC_toSpec]; exact pullback.lift_snd _ _ _⟩

theorem uBC_bcProj {U : Scheme.{u}} (j : U ⟶ Pn k m) (u : RatPt (j ≫ Pn.toSpec k m)) :
    (uBC K j u).1 ≫ Lefschetz.bcProj (j ≫ Pn.toSpec k m) K = specK K ≫ u.1 :=
  pullback.lift_fst _ _ _

theorem bc_hh {X X' U T : Scheme.{u}} {f : X ⟶ Spec (.of k)} {p : X' ⟶ X}
    {q : X' ⟶ projectiveSpaceOver m (Spec (.of k))}
    (hq : q ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k) = p ≫ f)
    (j : U ⟶ Pn k m) (π : T ⟶ U) (ιT : T ⟶ X') (hcomm : ιT ≫ q = π ≫ j ≫ (pnIso k m).hom) :
    ιT ≫ p ≫ f = π ≫ j ≫ Pn.toSpec k m := by
  rw [← hq, ← Category.assoc, hcomm, Category.assoc, Category.assoc, pnIso_hom_fst]

/-- `ι_T` is compatible with `q_K`, `π_K`, `j_K`. -/
theorem bc_hcomm {X X' U T : Scheme.{u}} {f : X ⟶ Spec (.of k)} {p : X' ⟶ X}
    {q : X' ⟶ projectiveSpaceOver m (Spec (.of k))}
    (hq : q ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k) = p ≫ f)
    (j : U ⟶ Pn k m) (π : T ⟶ U) (ιT : T ⟶ X') (hcomm : ιT ≫ q = π ≫ j ≫ (pnIso k m).hom) :
    bcMapEq (k := k) K ιT (bc_hh hq j π ιT hcomm) ≫ qBC K q hq =
      bcMapEq (k := k) K π (g := j ≫ Pn.toSpec k m) rfl ≫ jBC K j ≫ (pnIso K m).hom := by
  have hA1 := bcMapEq_fst (k := k) K ιT (bc_hh hq j π ιT hcomm)
  have hA2 := bcMapEq_snd (k := k) K ιT (bc_hh hq j π ιT hcomm)
  have hB1 := bcMapEq_fst (k := k) K π (g := j ≫ Pn.toSpec k m) rfl
  have hB2 := bcMapEq_snd (k := k) K π (g := j ≫ Pn.toSpec k m) rfl
  generalize bcMapEq (k := k) K ιT (bc_hh hq j π ιT hcomm) = A at hA1 hA2 ⊢
  generalize bcMapEq (k := k) K π (g := j ≫ Pn.toSpec k m) rfl = B at hB1 hB2 ⊢
  have hP := isPullback_projectiveSpaceOverMap m (specK (k := k) K)
  refine hP.hom_ext ?_ ?_
  · have l1 : A ≫ Lefschetz.bcProj (p ≫ f) K ≫ q =
        Lefschetz.bcProj (π ≫ j ≫ Pn.toSpec k m) K ≫ π ≫ j ≫ (pnIso k m).hom := by
      rw [← Category.assoc A, hA1, Category.assoc, hcomm]
    have l2 : (B ≫ jBC K j ≫ (pnIso K m).hom) ≫ projectiveSpaceOverMap m (specK (k := k) K) =
        Lefschetz.bcProj (π ≫ j ≫ Pn.toSpec k m) K ≫ π ≫ j ≫ (pnIso k m).hom := by
      rw [Category.assoc B, jBC_comp_pnIso, hP.lift_fst, ← Category.assoc B, hB1, Category.assoc]
    rw [Category.assoc, qBC_fst, l1, l2]
  · have l1 : A ≫ qBC K q hq ≫ pullback.fst (terminal.from (Spec (.of K)))
        (terminal.from (projectiveSpaceAtUniverse.{u} m)) =
        Lefschetz.bcStruct (π ≫ j ≫ Pn.toSpec k m) K := by
      have h0 : qBC K q hq ≫ pullback.fst (terminal.from (Spec (.of K)))
          (terminal.from (projectiveSpaceAtUniverse.{u} m)) = Lefschetz.bcStruct (p ≫ f) K :=
        qBC_snd K q hq
      rw [h0, hA2]
    have l2 : (B ≫ jBC K j ≫ (pnIso K m).hom) ≫ pullback.fst (terminal.from (Spec (.of K)))
        (terminal.from (projectiveSpaceAtUniverse.{u} m)) =
        Lefschetz.bcStruct (π ≫ j ≫ Pn.toSpec k m) K := by
      rw [Category.assoc B, jBC_comp_pnIso, hP.lift_snd, hB2]
    rw [Category.assoc, l1, l2]

end BC


