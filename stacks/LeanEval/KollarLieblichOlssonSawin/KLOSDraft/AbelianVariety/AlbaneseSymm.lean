module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.AlbaneseSetup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.AlbaneseQuotient
public import StacksFrontier.AlgebraicGeometry.Chow.VoevodskyNilpotence.FibrePowerPermutation

set_option maxSynthPendingDepth 3

/-!
# The symmetric group action on the fibre power, as scheme endomorphisms (node AV-E1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry Stacks.RigidifiedPicard
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.AV

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
  [Smooth f] [GeometricallyIrreducible f] [SmoothOfRelativeDimension 1 f]

/-- The action of `Sₙᵐᵒᵖ` on the underlying scheme of the fibre power. -/
def fibrePowerRho (d : ℕ) : (Equiv.Perm (Fin d))ᵐᵒᵖ →* End (fibrePower f d).left :=
  ((Over.forget (Spec (.of k))).mapEnd (fibrePower f d)).comp
    ((Aut.toEnd (X := fibrePower f d)).comp (Stacks.Scheme.fibrePowerPermAut (Over.mk f) d))

/-- The same action, indexed by a group in the universe of the scheme. -/
def fibrePowerRhoU (d : ℕ) : ULift.{u} (Equiv.Perm (Fin d))ᵐᵒᵖ →* End (fibrePower f d).left :=
  (fibrePowerRho f d).comp MulEquiv.ulift.toMonoidHom

theorem fibrePowerRhoU_apply (d : ℕ) (g : ULift.{u} (Equiv.Perm (Fin d))ᵐᵒᵖ) :
    fibrePowerRhoU f d g = fibrePowerRho f d g.down := rfl

theorem fibrePowerRho_apply (d : ℕ) (g : (Equiv.Perm (Fin d))ᵐᵒᵖ) :
    (fibrePowerRho f d g).asHom = (Stacks.Scheme.fibrePowerPerm (Over.mk f) d g.unop).left := rfl

variable {H : ℕ → Over (Spec (.of k))}
  (hH : ∀ d, Stacks.Hilbert.RepresentsHilbertFunctorOfRank (Over.mk f) (H d) d)

theorem fibrePowerRho_comp_symmetricPowerMap (d : ℕ) (g : (Equiv.Perm (Fin d))ᵐᵒᵖ) :
    (fibrePowerRho f d g).asHom ≫ (Stacks.Hilbert.symmetricPowerMap hH d).left =
      (Stacks.Hilbert.symmetricPowerMap hH d).left :=
  Stacks.Hilbert.fibrePowerPerm_left_comp_symmetricPowerMap_left hH d g.unop

/-- The sum `Σᵢ φ ∘ prᵢ : Xᵈ ⟶ B`. -/
def sumHom (B : Over (Spec (.of k))) [GrpObj B] [IsCommMonObj B] (φ : Over.mk f ⟶ B) (d : ℕ) :
    fibrePower f d ⟶ B :=
  ∏ i : Fin d, (Pi.π (fun _ : Fin d => Over.mk f) i ≫ φ)

theorem fibrePowerPerm_comp_sumHom (B : Over (Spec (.of k))) [GrpObj B] [IsCommMonObj B]
    (φ : Over.mk f ⟶ B) (d : ℕ) (σ : Equiv.Perm (Fin d)) :
    Stacks.Scheme.fibrePowerPerm (Over.mk f) d σ ≫ sumHom f B φ d = sumHom f B φ d := by
  let P := Stacks.Scheme.fibrePowerPerm (Over.mk f) d σ
  let m : (fibrePower f d ⟶ B) →* (fibrePower f d ⟶ B) :=
    { toFun := fun a => P ≫ a
      map_one' := by simp [MonObj.comp_one]
      map_mul' := fun a b => MonObj.comp_mul P a b }
  have h : P ≫ sumHom f B φ d = ∏ i : Fin d, P ≫ (Pi.π (fun _ : Fin d => Over.mk f) i ≫ φ) :=
    map_prod m _ _
  rw [h]
  unfold sumHom
  simp only [Stacks.Scheme.fibrePowerPerm_comp_π, P, ← Category.assoc]
  exact Equiv.prod_comp σ fun i => Pi.π (fun _ : Fin d => Over.mk f) i ≫ φ

omit [Smooth f] [GeometricallyIrreducible f] [SmoothOfRelativeDimension 1 f] [IsProper f] in
/-- Faithfulness of the permutation action on the fibre power, with an arbitrary test object `T`
carrying two distinct points. -/
theorem fibrePowerPerm_left_injective' {S : Scheme.{u}} (Y : Over S) (n : ℕ) {T : Over S}
    {s t : T ⟶ Y} (hst : s ≠ t) :
    Function.Injective fun σ : Equiv.Perm (Fin n) => (Stacks.Scheme.fibrePowerPerm Y n σ).left := by
  intro σ τ h
  have h' : Stacks.Scheme.fibrePowerPerm Y n σ = Stacks.Scheme.fibrePowerPerm Y n τ :=
    Over.OverMorphism.ext h
  refine Equiv.ext fun i ↦ Classical.byContradiction fun hi ↦ ?_
  let p : T ⟶ (∏ᶜ fun _ : Fin n => Y) :=
    Pi.lift fun j ↦ if j = σ i then s else t
  have hs : p ≫ Stacks.Scheme.fibrePowerPerm Y n σ ≫ Pi.π (fun _ : Fin n => Y) i = s := by
    rw [Stacks.Scheme.fibrePowerPerm_comp_π]
    dsimp only [p]
    rw [Pi.lift_comp_π, ite_eq_left rfl]
  have ht : p ≫ Stacks.Scheme.fibrePowerPerm Y n τ ≫ Pi.π (fun _ : Fin n => Y) i = t := by
    rw [Stacks.Scheme.fibrePowerPerm_comp_π]
    dsimp only [p]
    rw [Pi.lift_comp_π, ite_eq_right (Ne.symm hi)]
  exact hst (hs.symm.trans (h' ▸ ht))

/-- The permutation action on the underlying scheme of `Xᵈ` is faithful (for a curve `X`). -/
theorem fibrePowerRho_faithful [IsCurve k f] (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ f = 𝟙 _) (d : ℕ)
    (g : (Equiv.Perm (Fin d))ᵐᵒᵖ) (h : (fibrePowerRho f d g).asHom = 𝟙 _) : g = 1 := by
  have hst : (𝟙 (Over.mk f) : Over.mk f ⟶ Over.mk f) ≠ sectionPoint f σ hσ (Over.mk f) := by
    intro hh
    have h1 : 𝟙 X = f ≫ σ := by
      simpa using congrArg (fun m => m.left) hh
    have : IsIso f := ⟨σ, h1.symm, hσ⟩
    have hdim1 := IsCurve.topologicalKrullDim_eq_one (k := k) (f := f)
    have hh2 := IsHomeomorph.topologicalKrullDim_eq _ (asIso f).hom.homeomorph.isHomeomorph
    have hh3 : topologicalKrullDim (Spec (.of k)) = 0 := by
      have := PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim k
      rw [ringKrullDim_eq_zero_of_field] at this
      exact this
    rw [hh3] at hh2
    rw [hh2] at hdim1
    exact absurd hdim1 (by norm_num)
  have hinj := fibrePowerPerm_left_injective' (Over.mk f) d hst
  apply MulOpposite.unop_injective
  apply hinj
  simpa [fibrePowerRho_apply] using h

end KLOS.AV

end
