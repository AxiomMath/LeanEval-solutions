module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.FibreCompBaseChange
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.FibreCompConst
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ConstPullback
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.CoordTorus

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Stalk of the inverse finite base change on constant sheaves

For a cartesian square with `g` finite, the inverse of the base change isomorphism, composed with
the comparison `h_* (e⁻¹ const M) ≅ h_* const M`, is described on stalks, in fibre coordinates, by
the identity of constant stalks (`stalk_baseChangeConstInv_comp_fibreComp`).  We specialise to the
two squares used in the Kummer pencil (`coordBaseChangeInv`, `coordBaseChangeInvOn`).
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology Opposite

universe u

namespace ChowlaDraft.Pencil

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- The stalk at `y` of the comparison `e⁻¹ const M ≅ const M`, followed by the constant stalk,
is the stalk-of-pullback identification followed by the constant stalk at `y ≫ e`. -/
theorem stalk_constPullbackIso_hom_comp {Y T : Scheme.{u}} (e : Y ⟶ T) (M : AddCommGrpCat.{u + 1})
    (y : Spec (.of Ω) ⟶ Y) :
    (smallEtaleStalkAb y).map (constPullbackIso e (smallEtaleAdjunctionAb e) M).hom ≫
        (constStalkIso y M).hom =
      (smallEtaleStalkPullbackAbIso e y).hom.app (constAb T M) ≫ (constStalkIso (y ≫ e) M).hom := by
  set adj := smallEtaleAdjunctionAb e
  have hu := unit_constPullbackIso e adj M
  have hc : (constPullbackIso e adj M).hom =
      (smallEtalePullbackAb e).map (deckTheta e M) ≫ adj.counit.app (constAb Y M) := by
    have : (constPullbackIso e adj M).hom = (adj.homEquiv _ _).symm (deckTheta e M) := by
      rw [Equiv.eq_symm_apply, Adjunction.homEquiv_unit]; exact hu
    rw [this, Adjunction.homEquiv_counit]
  have h1 := stalk_deckTheta_comp_fibreComp_const e M y
  have h2 : (smallEtaleStalkAb y).map ((smallEtalePullbackAb e).map (deckTheta e M)) ≫
      (smallEtaleStalkPullbackAbIso e y).hom.app ((smallEtalePushforwardAb e).obj (constAb Y M)) =
      (smallEtaleStalkPullbackAbIso e y).hom.app (constAb T M) ≫
        (smallEtaleStalkAb (y ≫ e)).map (deckTheta e M) :=
    (smallEtaleStalkPullbackAbIso e y).hom.naturality (deckTheta e M)
  have h3 : fibreComp e y rfl (constAb Y M) =
      (smallEtaleStalkPullbackAbIso e y).inv.app _ ≫
        (smallEtaleStalkAb y).map (adj.counit.app (constAb Y M)) := by
    simp [fibreComp, smallEtaleStalkAbCongr, adj]
  rw [hc, Functor.map_comp, Category.assoc]
  have h4 : (smallEtaleStalkAb y).map (adj.counit.app (constAb Y M)) =
      (smallEtaleStalkPullbackAbIso e y).hom.app _ ≫ fibreComp e y rfl (constAb Y M) := by
    rw [h3]; simp
  rw [h4]
  simp only [Category.assoc]
  rw [reassoc_of% h2, reassoc_of% h1]
  simp

variable {X' Y S T : Scheme.{u}} (f' : X' ⟶ S) (g : T ⟶ S) (h : Y ⟶ X') (e : Y ⟶ T)
  (w : h ≫ f' = e ≫ g)

/-- **Stalk of the inverse finite base change on constant sheaves.**  For a commutative square
`h ≫ f' = e ≫ g` with `smallEtaleBaseChangeAb f' g h e w` an isomorphism, a geometric point `y'`
of `Y` and `x' = y' ≫ h`: the stalk at `x'` of `h_* (e⁻¹ const M ≅ const M)⁻¹`-then-inverse base
change `h_* const M ⟶ f'⁻¹ g_* const M`, followed by the identification of the stalk of `f'⁻¹`,
and the `y' ≫ e`-component of `g_*`, equals the `y'`-component of `h_*` followed by the transport
of constant stalks. -/
theorem stalk_baseChangeConstInv_comp_fibreComp [IsIso (smallEtaleBaseChangeAb f' g h e w)]
    (M : AddCommGrpCat.{u + 1}) {x' : Spec (.of Ω) ⟶ X'} (y' : Spec (.of Ω) ⟶ Y)
    (hx : y' ≫ h = x') (hy : (y' ≫ e) ≫ g = x' ≫ f') :
    (smallEtaleStalkAb x').map
        ((smallEtalePushforwardAb h).map
            (constPullbackIso e (smallEtaleAdjunctionAb e) M).inv ≫
          ((asIso (smallEtaleBaseChangeAb f' g h e w)).app (constAb T M)).inv) ≫
      (smallEtaleStalkPullbackAbIso f' x').hom.app ((smallEtalePushforwardAb g).obj (constAb T M)) ≫
      fibreComp g (y' ≫ e) hy (constAb T M) =
    fibreComp h y' hx (constAb Y M) ≫ (constStalkIso y' M).hom ≫ (constStalkIso (y' ≫ e) M).inv := by
  have key := stalk_baseChangeAb_comp_fibreComp f' g h e w y' hx hy (constAb T M)
  have hiso : IsIso ((smallEtaleStalkAb x').map ((smallEtaleBaseChangeAb f' g h e w).app
      (constAb T M))) := inferInstance
  -- rewrite `key` in terms of the `hom` of the pullback iso
  have key' : (smallEtaleStalkAb x').map ((smallEtaleBaseChangeAb f' g h e w).app (constAb T M)) ≫
        fibreComp h y' hx ((smallEtalePullbackAb e).obj (constAb T M)) =
      (smallEtaleStalkPullbackAbIso f' x').hom.app ((smallEtalePushforwardAb g).obj (constAb T M)) ≫
        fibreComp g (y' ≫ e) hy (constAb T M) ≫
          (smallEtaleStalkPullbackAbIso e y').inv.app (constAb T M) := by
    rw [← key]; simp
  have L := stalk_constPullbackIso_hom_comp e M y'
  set I' := (smallEtaleStalkPullbackAbIso e y').hom.app (constAb T M) with hI'
  have key'' : (smallEtaleStalkPullbackAbIso f' x').hom.app
        ((smallEtalePushforwardAb g).obj (constAb T M)) ≫ fibreComp g (y' ≫ e) hy (constAb T M) =
      (smallEtaleStalkAb x').map ((smallEtaleBaseChangeAb f' g h e w).app (constAb T M)) ≫
        fibreComp h y' hx ((smallEtalePullbackAb e).obj (constAb T M)) ≫ I' := by
    rw [reassoc_of% key']; simp [hI']
  have step : (smallEtaleStalkAb x').map (asIso ((smallEtaleBaseChangeAb f' g h e w).app
        (constAb T M))).inv ≫ (smallEtaleStalkPullbackAbIso f' x').hom.app
        ((smallEtalePushforwardAb g).obj (constAb T M)) ≫ fibreComp g (y' ≫ e) hy (constAb T M) =
      fibreComp h y' hx ((smallEtalePullbackAb e).obj (constAb T M)) ≫ I' := by
    rw [key'', ← Category.assoc, ← Functor.map_comp]
    simp
  have hinv : ((asIso (smallEtaleBaseChangeAb f' g h e w)).app (constAb T M)).inv =
      (asIso ((smallEtaleBaseChangeAb f' g h e w).app (constAb T M))).inv := by
    simp
  rw [hinv, Functor.map_comp, Category.assoc, step,
    reassoc_of% (fibreComp_naturality h y' hx (constPullbackIso e (smallEtaleAdjunctionAb e) M).inv)]
  congr 1
  have hcc : (smallEtaleStalkAb y').map (constPullbackIso e (smallEtaleAdjunctionAb e) M).inv ≫ I' =
      (constStalkIso y' M).hom ≫ (constStalkIso (y' ≫ e) M).inv := by
    rw [← cancel_mono (constStalkIso (y' ≫ e) M).hom, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, ← L]
    simp
  exact hcc

section Specializations

variable (R : Type u) [CommRing R] (r : ℕ) (ℓ : ℕ)

/-- **Stalk of `coordBaseChangeInv`** in fibre coordinates, for the cartesian square
`𝔾_m^r → 𝔸^r` over `π`. -/
theorem stalk_coordBaseChangeInv_comp_fibreComp {x' : Spec (.of Ω) ⟶ Spec (CommRingCat.of (coordTorus R r))}
    (y' : Spec (.of Ω) ⟶ Spec (CommRingCat.of (coordTorus R r)))
    (hx : y' ≫ coordTorusSqHom R r = x')
    (hy : (y' ≫ coordTorusJ R r) ≫ coordSquare R r = x' ≫ coordTorusJ R r) :
    (smallEtaleStalkAb x').map (coordBaseChangeInv R r ℓ) ≫
      (smallEtaleStalkPullbackAbIso (coordTorusJ R r) x').hom.app
        ((smallEtalePushforwardAb (coordSquare R r)).obj
          (constAb (Spec (CommRingCat.of (MvPolynomial (Fin r) R))) (zmodAb ℓ))) ≫
      fibreComp (coordSquare R r) (y' ≫ coordTorusJ R r) hy
        (constAb (Spec (CommRingCat.of (MvPolynomial (Fin r) R))) (zmodAb ℓ)) =
    fibreComp (coordTorusSqHom R r) y' hx
        (constAb (Spec (CommRingCat.of (coordTorus R r))) (zmodAb ℓ)) ≫
      (constStalkIso y' (zmodAb ℓ)).hom ≫ (constStalkIso (y' ≫ coordTorusJ R r) (zmodAb ℓ)).inv := by
  haveI : IsFinite (coordSquare R r) := isFinite_coordSquare R r
  haveI := isIso_smallEtaleBaseChangeAb_of_isFinite (coordTorusJ R r) (coordSquare R r)
    (coordTorusSqHom R r) (coordTorusJ R r) (coordKummer_isPullback R r)
  unfold coordBaseChangeInv coordBaseChange
  exact stalk_baseChangeConstInv_comp_fibreComp (coordTorusJ R r) (coordSquare R r)
    (coordTorusSqHom R r) (coordTorusJ R r) (coordKummer_isPullback R r).w (zmodAb ℓ) y' hx hy

end Specializations

end ChowlaDraft.Pencil
