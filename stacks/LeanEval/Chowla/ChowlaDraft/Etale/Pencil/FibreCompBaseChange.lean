module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.DeckAction
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleBaseChangeAbIntegral
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GeometricFibreBaseChangeSections

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The base change map and the fibre components

For a commutative square `h ≫ f' = e ≫ g` (`h : Y ⟶ X'`, `e : Y ⟶ T`, `f' : X' ⟶ S`,
`g : T ⟶ S`), the base change map `smallEtaleBaseChangeAb f' g h e w : g_* ⋙ f'⁻¹ ⟶ e⁻¹ ⋙ h_*`
sends the component at `y' ≫ e` of the stalk of `g_* F` to the component at `y'` of the stalk of
`h_* e⁻¹ F` (`stalk_baseChangeAb_comp_fibreComp`).
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology Opposite

universe u

namespace ChowlaDraft.Pencil

/-- Auxiliary diagram chase for `stalk_baseChangeAb_comp_fibreComp`. -/
lemma comp_aux {C : Type*} [Category C] {A B D E G H H' : C} {gv : A ⟶ B} {pi : B ⟶ D}
    {mp : D ⟶ E} {fc : E ⟶ G} {un : A ⟶ H} {g1 : H ⟶ D} {bcW : H ⟶ H'} {g1' : H' ⟶ E}
    {g2 : H' ⟶ G} (P1 : gv ≫ pi = un ≫ g1) (P2 : g1 ≫ mp = bcW ≫ g1') (P3 : g1' ≫ fc = g2) :
    gv ≫ (pi ≫ mp ≫ fc) = un ≫ bcW ≫ g2 := by
  rw [← P3, ← Category.assoc, ← Category.assoc, ← Category.assoc, P1, Category.assoc,
    Category.assoc, ← Category.assoc g1, P2]
  simp

/-- Auxiliary diagram chase for `stalk_baseChangeAb_comp_fibreComp`. -/
lemma comp_aux2 {C : Type*} [Category C] {A H H' K G G' G'' : C} {un : A ⟶ H}
    {bcW : H ⟶ H'} {ue : A ⟶ K} {m : K ⟶ H'} {g2 : H' ⟶ G} {g3 : K ⟶ G} {gr : A ⟶ G'}
    {pe : G' ⟶ G} {gv : A ⟶ G''} {fcg : G'' ⟶ G'} (P4 : un ≫ bcW = ue ≫ m)
    (P5 : m ≫ g2 = g3) (Q2 : gr ≫ pe = ue ≫ g3) (Q1 : gv ≫ fcg = gr) :
    un ≫ bcW ≫ g2 = gv ≫ fcg ≫ pe := by
  rw [← Category.assoc, P4, Category.assoc, P5, ← Q2, ← Q1, Category.assoc]

variable {X' Y S T : Scheme.{u}} (f' : X' ⟶ S) (g : T ⟶ S) (h : Y ⟶ X') (e : Y ⟶ T)
  (w : h ≫ f' = e ≫ g) {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- **The base change map is compatible with the fibre components.** Let `y'` be a geometric
point of `Y` and `x' = y' ≫ h`. The stalk at `x'` of the base change map
`(f')⁻¹ g_* F ⟶ h_* e⁻¹ F`, followed by the `y'`-component of `h_*`, equals the component of
`g_*` at `y' ≫ e` followed by the identification of the stalk of `F` at `y' ≫ e` with the stalk
of `e⁻¹ F` at `y'`. -/
theorem stalk_baseChangeAb_comp_fibreComp {x' : Spec (.of Ω) ⟶ X'} (y' : Spec (.of Ω) ⟶ Y)
    (hx : y' ≫ h = x') (hy : (y' ≫ e) ≫ g = x' ≫ f')
    (F : Sheaf T.smallEtaleTopology Ab.{u + 1}) :
    (smallEtaleStalkPullbackAbIso f' x').inv.app ((smallEtalePushforwardAb g).obj F) ≫
        (smallEtaleStalkAb x').map ((smallEtaleBaseChangeAb f' g h e w).app F) ≫
        fibreComp h y' hx ((smallEtalePullbackAb e).obj F) =
      fibreComp g (y' ≫ e) hy F ≫ (smallEtaleStalkPullbackAbIso e y').inv.app F := by
  subst hx
  refine (Scheme.pointSmallEtale ((y' ≫ h) ≫ f')).presheafFiber_hom_ext fun W v => ?_
  -- the lift of `y' ≫ h` to the base change along `f'`, then along `h`
  set u1 := (pointSmallEtaleComapFiberIso f' (y' ≫ h)).hom.app W v with hu1
  set u2 := (pointSmallEtaleComapFiberIso h y').hom.app ((smallEtaleBaseChange f').obj W) u1
    with hu2
  have a1 := pointSmallEtaleComapFiberIso_hom_app_left_fst f' (y' ≫ h) W v
  have a2 := pointSmallEtaleComapFiberIso_hom_app_left_snd f' (y' ≫ h) W v
  have b1 := pointSmallEtaleComapFiberIso_hom_app_left_fst h y' ((smallEtaleBaseChange f').obj W) u1
  have b2 := pointSmallEtaleComapFiberIso_hom_app_left_snd h y' ((smallEtaleBaseChange f').obj W) u1
  set ι := smallEtaleBaseChangeSquareObjHom f' g h e w W with hι
  set u3 := (Scheme.pointSmallEtale y').fiber.map ι u2 with hu3
  have c1 := smallEtaleBaseChangeSquareObjHom_left_fst_fst f' g h e w W
  have c2 : ι.left ≫ ((smallEtaleBaseChange e).obj ((smallEtaleBaseChange g).obj W)).hom =
      ((smallEtaleBaseChange h).obj ((smallEtaleBaseChange f').obj W)).hom := Over.w ι.hom
  have hu : (u2.left ≫ ι.left) ≫ pullback.snd ((smallEtaleBaseChange g).obj W).hom e = y' :=
    (Category.assoc _ _ _).trans ((congrArg (u2.left ≫ ·) c2).trans b2)
  -- the lift of `y' ≫ e` to the base change along `g`
  set r : (Scheme.pointSmallEtale (y' ≫ e)).fiber.obj ((smallEtaleBaseChange g).obj W) :=
    Over.homMk (u3.left ≫ pullback.fst ((smallEtaleBaseChange g).obj W).hom e) (by
      have := pullback.condition (f := ((smallEtaleBaseChange g).obj W).hom) (g := e)
      have cond : pullback.fst ((smallEtaleBaseChange g).obj W).hom e ≫
          pullback.snd W.hom g = pullback.snd _ e ≫ e := pullback.condition
      change (u2.left ≫ ι.left) ≫ pullback.fst ((smallEtaleBaseChange g).obj W).hom e ≫
        pullback.snd W.hom g = y' ≫ e
      erw [cond, ← Category.assoc, hu]) with hr
  have r1 : r.left ≫ pullback.fst W.hom g = v.left := by
    change (u2.left ≫ ι.left) ≫ pullback.fst ((smallEtaleBaseChange g).obj W).hom e ≫
      pullback.fst W.hom g = v.left
    erw [Category.assoc, c1, ← Category.assoc, b1, a1]
  have r2 : r.left ≫ pullback.snd W.hom g = y' ≫ e := Over.w r
  have hcomp : (pointSmallEtaleComapFiberIso e y').hom.app ((smallEtaleBaseChange g).obj W) r =
      u3 := by
    refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
    · exact (pointSmallEtaleComapFiberIso_hom_app_left_fst e y' _ r).trans rfl
    · refine (pointSmallEtaleComapFiberIso_hom_app_left_snd e y' _ r).trans ?_
      exact hu.symm
  have P1 := toPresheafFiber_comp_smallEtaleStalkPullbackAbIso_inv f' (y' ≫ h)
    ((smallEtalePushforwardAb g).obj F) W v
  have P2 := (Scheme.pointSmallEtale (y' ≫ h)).toPresheafFiber_naturality
    ((smallEtaleBaseChangeAb f' g h e w).app F).hom ((smallEtaleBaseChange f').obj W) u1
  have P3 := germ_comp_fibreComp h rfl ((smallEtalePullbackAb e).obj F)
    ((smallEtaleBaseChange f').obj W) u1 u2 b1 b2
  have P4 := congrArg (fun z => z.hom.app (op W))
    (unit_comp_smallEtaleBaseChangeAb_app f' g h e w F)
  have P5 := (Scheme.pointSmallEtale y').toPresheafFiber_w ι u2 ((smallEtalePullbackAb e).obj F).obj
  have Q1 := germ_comp_fibreComp g hy F W v r r1 r2
  have Q2 := toPresheafFiber_comp_smallEtaleStalkPullbackAbIso_inv e y' F
    ((smallEtaleBaseChange g).obj W) r
  rw [hcomp] at Q2
  have e1 : (Scheme.pointSmallEtale ((y' ≫ h) ≫ f')).toPresheafFiber W v
        ((smallEtalePushforwardAb g).obj F).obj ≫
      ((smallEtaleStalkPullbackAbIso f' (y' ≫ h)).inv.app ((smallEtalePushforwardAb g).obj F) ≫
        (smallEtaleStalkAb (y' ≫ h)).map ((smallEtaleBaseChangeAb f' g h e w).app F) ≫
        fibreComp h y' rfl ((smallEtalePullbackAb e).obj F)) =
      ((smallEtaleAdjunctionAb f').unit.app ((smallEtalePushforwardAb g).obj F)).hom.app (op W) ≫
        ((smallEtaleBaseChangeAb f' g h e w).app F).hom.app
          (op ((smallEtaleBaseChange f').obj W)) ≫
        (Scheme.pointSmallEtale y').toPresheafFiber _ u2 ((smallEtalePullbackAb e).obj F).obj := by
    exact comp_aux P1 P2 P3
  have P4' : ((smallEtaleAdjunctionAb f').unit.app ((smallEtalePushforwardAb g).obj F)).hom.app
        (op W) ≫ ((smallEtaleBaseChangeAb f' g h e w).app F).hom.app
          (op ((smallEtaleBaseChange f').obj W)) =
      ((smallEtaleAdjunctionAb e).unit.app F).hom.app (op ((smallEtaleBaseChange g).obj W)) ≫
        ((smallEtalePullbackAb e).obj F).obj.map ι.op := by
    refine P4.trans ?_
    simp only [NatTrans.comp_app, ObjectProperty.FullSubcategory.comp_hom]
    rw [smallEtalePushforwardAbSquareIso_hom_app_hom_app]
    rfl
  exact e1.trans (comp_aux2 P4' P5 Q2 Q1)
