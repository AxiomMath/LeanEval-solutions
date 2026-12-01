module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LinkProofs.SecAPI
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjChartPullbackCotensorator
public import StacksFrontier.AlgebraicGeometry.Constructions.MorphismToProjRatios

set_option maxSynthPendingDepth 3

/-!
# Products of sections commute with pullback (general bridge)

For `ι : T ⟶ X` and an invertible `L` on `X`, the product `secMul` of global sections of the
integral tensor powers `L^m` is compatible with pullback `pullbackGlobalSections ι`, in the sense
that ratios multiply: if `ι^*s₂ = u · ι^*s₁` and `ι^*t₂ = v · ι^*t₁` then
`ι^*(s₂ t₂) = (u v) · ι^*(s₁ t₁)`.  Built from Stacks'
`ProjChartPullbackCotensorator.pullSection_mulSections` and
`MorphismToProjRatios.resTop_mulSections_smul_{left,right}`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample

universe u

namespace KLOS.Gen

open Stacks.AlgebraicGeometry.ProjChartRatioPullback (pullSection pullbackNatTensorPowIso)
open Stacks.TensorPowers (natTensorPow)

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

variable {T X : Scheme.{u}} (ι : T ⟶ X) (L : X.Modules) [IsInvertibleModule X L]

/-- The comparison of sections of `ι^*(L^m)` (integral powers) with sections of the iterated tensor
power of `ι^*L`. -/
def cmp (m : ℕ) (z : Γ((Scheme.Modules.pullback ι).obj (tensorPowModule X L (m : ℤ)), ⊤)) :
    Γ(natTensorPow ((Scheme.Modules.pullback ι).obj L) m, ⊤) :=
  (pullbackNatTensorPowIso ι L m).inv.app ⊤
    (((Scheme.Modules.pullback ι).map (KLOS.Link.LP.natPowIso L m).inv).app ⊤ z)

theorem cmp_smul (m : ℕ) (c : Γ(T, ⊤))
    (z : Γ((Scheme.Modules.pullback ι).obj (tensorPowModule X L (m : ℤ)), ⊤)) :
    cmp ι L m (c • z) = c • cmp ι L m z := by
  unfold cmp
  rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul]

theorem app_hom_inv_id_top {Y : Scheme.{u}} {M N : Y.Modules} (e : M ≅ N) (a : Γ(M, ⊤)) :
    e.inv.app ⊤ (e.hom.app ⊤ a) = a := by
  have h : e.hom.app (⊤ : Y.Opens) ≫ e.inv.app (⊤ : Y.Opens) = 𝟙 Γ(M, ⊤) :=
    (Scheme.Modules.Hom.comp_app e.hom e.inv).symm.trans
      ((congrArg (fun φ => Scheme.Modules.Hom.app φ (⊤ : Y.Opens)) e.hom_inv_id).trans
        (Scheme.Modules.Hom.id_app _))
  exact congrArg (fun f => f a) h

theorem app_inv_hom_id_top' {Y : Scheme.{u}} {M N : Y.Modules} (e : M ≅ N) (b : Γ(N, ⊤)) :
    e.hom.app ⊤ (e.inv.app ⊤ b) = b := app_hom_inv_id_top e.symm b

theorem cmp_injective (m : ℕ) : Function.Injective (cmp ι L m) := by
  let E : (Scheme.Modules.pullback ι).obj (tensorPowModule X L (m : ℤ)) ≅
      (Scheme.Modules.pullback ι).obj (natTensorPow L m) :=
    (Scheme.Modules.pullback ι).mapIso (KLOS.Link.LP.natPowIso L m).symm
  have hA : Function.Injective
      (fun z : Γ((Scheme.Modules.pullback ι).obj (natTensorPow L m), ⊤) =>
        (pullbackNatTensorPowIso ι L m).inv.app ⊤ z) :=
    Function.LeftInverse.injective (g := fun w => (pullbackNatTensorPowIso ι L m).hom.app ⊤ w)
      (fun z => app_inv_hom_id_top' _ z)
  have hB : Function.Injective (fun z : Γ((Scheme.Modules.pullback ι).obj
      (tensorPowModule X L (m : ℤ)), ⊤) => E.hom.app ⊤ z) :=
    Function.LeftInverse.injective (g := fun w => E.inv.app ⊤ w)
      (fun z => app_hom_inv_id_top E z)
  exact hA.comp hB

theorem cmp_pullbackGlobalSections (m : ℕ) (x : Γ(tensorPowModule X L (m : ℤ), ⊤)) :
    cmp ι L m (pullbackGlobalSections ι _ x) =
      pullSection ι L m ((KLOS.Link.LP.natPowIso L m).inv.app ⊤ x) := by
  unfold cmp pullSection
  congr 1
  exact (Stacks.PullbackUnitSection.pullbackSectionHom_app ι (KLOS.Link.LP.natPowIso L m).inv ⊤ ⊤
    (Stacks.AlgebraicGeometry.ProjChartRatioPullback.top_le_preimage_top ι) x).symm

open Stacks.AlgebraicGeometry.ProjChartFromRatios (mulSections mulSections_globalSection
  resTop_mulSections_smul_right resTop_mulSections_smul_left)
open Stacks.TensorPowerTrivialize (resTop)

omit [IsInvertibleModule X L] in
theorem resTop_top {Y : Scheme.{u}} (M : Y.Modules) (x : Γ(M, ⊤)) : resTop M x ⊤ = x := by
  show M.presheaf.map (homOfLE (le_top : (⊤ : Y.Opens) ≤ ⊤)).op x = x
  rw [show (homOfLE (le_top : (⊤ : Y.Opens) ≤ ⊤)).op = 𝟙 _ from Subsingleton.elim _ _]
  simp

/-- Bilinearity of `mulSections` over the global functions, right variable. -/
theorem mulSections_smul_right {Y : Scheme.{u}} (M : Y.Modules) [IsInvertibleModule Y M] {n m : ℕ}
    (c : Γ(Y, ⊤)) (s : Γ(natTensorPow M n, ⊤)) (t : Γ(natTensorPow M m, ⊤)) :
    mulSections M s (c • t) = c • mulSections M s t := by
  have := resTop_mulSections_smul_right M s (V := ⊤) (y := c) (t := c • t) (u := t)
    (by rw [resTop_top, resTop_top])
  rwa [resTop_top, resTop_top] at this

theorem mulSections_smul_left {Y : Scheme.{u}} (M : Y.Modules) [IsInvertibleModule Y M] {n m : ℕ}
    (c : Γ(Y, ⊤)) (s : Γ(natTensorPow M n, ⊤)) (t : Γ(natTensorPow M m, ⊤)) :
    mulSections M (c • s) t = c • mulSections M s t := by
  have := resTop_mulSections_smul_left M t (V := ⊤) (x := c) (s := c • s) (u := s)
    (by rw [resTop_top, resTop_top])
  rwa [resTop_top, resTop_top] at this

theorem toNat_secMul {a b : ℕ} (s : Γ(tensorPowModule X L (a : ℤ), ⊤))
    (t : Γ(tensorPowModule X L (b : ℤ), ⊤)) :
    (KLOS.Link.LP.natPowIso L (a + b)).inv.app ⊤ (KLOS.Link.LP.secMul L s t) =
      mulSections L ((KLOS.Link.LP.natPowIso L a).inv.app ⊤ s)
        ((KLOS.Link.LP.natPowIso L b).inv.app ⊤ t) := by
  have hs := Classical.choose_spec (KLOS.Link.LP.toSec_surjective L a s)
  have ht := Classical.choose_spec (KLOS.Link.LP.toSec_surjective L b t)
  unfold KLOS.Link.LP.secMul
  generalize Classical.choose (KLOS.Link.LP.toSec_surjective L a s) = A at hs ⊢
  generalize Classical.choose (KLOS.Link.LP.toSec_surjective L b t) = B at ht ⊢
  subst hs ht
  unfold KLOS.Link.LP.toSec
  simp only [app_hom_inv_id_top]
  exact (mulSections_globalSection L A B).symm

theorem cmp_secMul {a b : ℕ} (s : Γ(tensorPowModule X L (a : ℤ), ⊤))
    (t : Γ(tensorPowModule X L (b : ℤ), ⊤)) :
    cmp ι L (a + b) (pullbackGlobalSections ι _ (KLOS.Link.LP.secMul L s t)) =
      mulSections ((Scheme.Modules.pullback ι).obj L)
        (cmp ι L a (pullbackGlobalSections ι _ s)) (cmp ι L b (pullbackGlobalSections ι _ t)) := by
  rw [cmp_pullbackGlobalSections, cmp_pullbackGlobalSections, cmp_pullbackGlobalSections,
    toNat_secMul, Stacks.AlgebraicGeometry.ProjChartPullbackCotensorator.pullSection_mulSections]

/-- **Ratios multiply under pullback**: if `ι^*s₂ = u · ι^*s₁` and `ι^*t₂ = v · ι^*t₁`, then
`ι^*(s₂ t₂) = (u v) · ι^*(s₁ t₁)`. -/
theorem pullbackGlobalSections_secMul_smul {a b : ℕ} {s₁ s₂ : Γ(tensorPowModule X L (a : ℤ), ⊤)}
    {t₁ t₂ : Γ(tensorPowModule X L (b : ℤ), ⊤)} {u v : Γ(T, ⊤)}
    (hs : pullbackGlobalSections ι _ s₂ = u • pullbackGlobalSections ι _ s₁)
    (ht : pullbackGlobalSections ι _ t₂ = v • pullbackGlobalSections ι _ t₁) :
    pullbackGlobalSections ι _ (KLOS.Link.LP.secMul L s₂ t₂) =
      (u * v) • pullbackGlobalSections ι _ (KLOS.Link.LP.secMul L s₁ t₁) := by
  apply cmp_injective ι L (a + b)
  rw [cmp_secMul, hs, ht, cmp_smul, cmp_smul, mulSections_smul_left,
    mulSections_smul_right, smul_smul, cmp_smul, cmp_secMul]

end KLOS.Gen

end
