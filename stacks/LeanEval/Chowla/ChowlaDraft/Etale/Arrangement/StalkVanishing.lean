module

public import LeanEval.Chowla.ChowlaDraft.Etale.SmoothBaseChangeAb
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.StrictHenselizationStalkReduction

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Vanishing of stalks of `R^q f_* F` at geometric points outside the image of `f`

For an open immersion `f : U ⟶ X` and an abelian sheaf `F` on `U`, `StalkVanishing f F` says that
all stalks of all `R^q f_* F` at geometric points of `X` outside `f(U)` vanish.  We record that it
is invariant under isomorphism, and (smooth base change, Stacks 0EYU) transfers along a smooth
morphism `g : T ⟶ S`, in both directions (the converse under a lifting property of geometric
points).
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace ChowlaDraft

/-- All stalks of all `R^q f_* F` at geometric points outside `range f` vanish. -/
def StalkVanishing {U X : Scheme.{u}} (f : U ⟶ X) (F : Sheaf U.smallEtaleTopology Ab.{u + 1}) :
    Prop :=
  ∀ (q : ℕ) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ X),
    Set.range z.base ⊆ (Set.range f.base)ᶜ →
    IsZero ((smallEtaleStalkAb z).obj (((smallEtalePushforwardAb f).rightDerived q).obj F))

variable {U Y : Scheme.{u}} {f : U ⟶ Y} {F G : Sheaf U.smallEtaleTopology Ab.{u + 1}}

/-- `StalkVanishing` is invariant under isomorphism of the sheaf `F`. -/
theorem StalkVanishing.of_iso (h : StalkVanishing f F) (e : F ≅ G) : StalkVanishing f G :=
  fun q _ _ _ z hz =>
    (h q z hz).of_iso ((smallEtaleStalkAb z).mapIso
      (((smallEtalePushforwardAb f).rightDerived q).mapIso e.symm))

section Square

variable {T S XT : Scheme.{u}} {X : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S} {f' : XT ⟶ T} {g' : XT ⟶ X}

/-- In a pullback square, a geometric point of `T` avoiding the image of `f'` maps to a geometric
point of `S` avoiding the image of `f`. -/
theorem range_subset_compl_of_isPullback (sq : IsPullback f' g' g f) {Ω : Type u} [Field Ω]
    (z : Spec (.of Ω) ⟶ T) (hz : Set.range z.base ⊆ (Set.range f'.base)ᶜ) :
    Set.range (z ≫ g).base ⊆ (Set.range f.base)ᶜ := by
  rintro _ ⟨a, rfl⟩ ⟨w, hw⟩
  have hw' : g.base (z.base a) = f.base w := hw.symm
  obtain ⟨c, h1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := g) (g := f)
    (z.base a) w hw'
  refine hz ⟨a, rfl⟩ ⟨sq.isoPullback.inv.base c, ?_⟩
  have := congrArg (fun φ => φ.base c) sq.isoPullback_inv_fst
  exact this.trans h1

/-- Converse of `range_subset_compl_of_isPullback`: if the image of a geometric point `z` of `T` in
`S` avoids the image of `f`, then `z` avoids the image of `f'`. -/
theorem range_subset_compl_of_isPullback' (sq : IsPullback f' g' g f) {Ω : Type u} [Field Ω]
    (z : Spec (.of Ω) ⟶ T)
    (h : Set.range (z ≫ g).base ⊆ (Set.range f.base)ᶜ) :
    Set.range z.base ⊆ (Set.range f'.base)ᶜ := by
  rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  refine h ⟨a, rfl⟩ ⟨g'.base b, ?_⟩
  have := congrArg (fun φ => φ.base b) sq.w
  simp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.comp_apply] at this ⊢
  rw [← this, hb]

/-- Smooth base change: stalk vanishing is preserved by pulling back along a smooth morphism. -/
theorem StalkVanishing.pullback_of_smooth (sq : IsPullback f' g' g f) [QuasiCompact f]
    [QuasiSeparated f] [Smooth g] {F : Sheaf X.smallEtaleTopology Ab.{u + 1}}
    (hF : HasTorsionOrdersInvertibleOn S F) (h : StalkVanishing f F) :
    StalkVanishing f' ((smallEtalePullbackAb g').obj F) := by
  intro q Ω _ _ z hz
  haveI : IsIso ((higherBaseChangeMapAb g f f' g' sq.w q).app F) :=
    isIso_higherBaseChangeMapAb_app_of_quasiCompact_of_smooth f g f' g' sq F hF q
  have h0 := h q (z ≫ g) (range_subset_compl_of_isPullback sq z hz)
  have h1 : IsZero ((smallEtaleStalkAb z).obj
      ((smallEtalePullbackAb g).obj (((smallEtalePushforwardAb f).rightDerived q).obj F))) :=
    h0.of_iso ((smallEtalePullbackStalkAbIso g z).app _)
  exact h1.of_iso ((smallEtaleStalkAb z).mapIso
    (asIso ((higherBaseChangeMapAb g f f' g' sq.w q).app F))).symm

/-- Converse of `StalkVanishing.pullback_of_smooth` when every geometric point of `S` lifts to
`T`. -/
theorem StalkVanishing.of_pullback_of_smooth (sq : IsPullback f' g' g f) [QuasiCompact f]
    [QuasiSeparated f] [Smooth g] {F : Sheaf X.smallEtaleTopology Ab.{u + 1}}
    (hF : HasTorsionOrdersInvertibleOn S F)
    (hlift : ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ S),
      ∃ z' : Spec (.of Ω) ⟶ T, z' ≫ g = z)
    (h : StalkVanishing f' ((smallEtalePullbackAb g').obj F)) : StalkVanishing f F := by
  intro q Ω _ _ z hz
  obtain ⟨z', rfl⟩ := hlift z
  haveI : IsIso ((higherBaseChangeMapAb g f f' g' sq.w q).app F) :=
    isIso_higherBaseChangeMapAb_app_of_quasiCompact_of_smooth f g f' g' sq F hF q
  have h0 := h q z' (range_subset_compl_of_isPullback' sq z' hz)
  have h1 : IsZero ((smallEtaleStalkAb z').obj
      ((smallEtalePullbackAb g).obj (((smallEtalePushforwardAb f).rightDerived q).obj F))) :=
    h0.of_iso ((smallEtaleStalkAb z').mapIso
      (asIso ((higherBaseChangeMapAb g f f' g' sq.w q).app F)))
  exact h1.of_iso ((smallEtalePullbackStalkAbIso g z').app _).symm

end Square

end ChowlaDraft
