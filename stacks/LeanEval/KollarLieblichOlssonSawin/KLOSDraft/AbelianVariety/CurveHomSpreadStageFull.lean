module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.CurveHomSpreadStageEq
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.E1.Schemes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.E2c.Limit

set_option maxSynthPendingDepth 3

/-!
# Pass 1: the generic morphism spreads out (Stacks 0EY1, fullness)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory KLOS.Neron.Spec KLOS.Descent
open scoped CategoryTheory.Obj CategoryTheory.MonObj

universe u

namespace KLOS.Descent.Spread

open KLOS.MordellWeil.Weak.Spreading.E2c KLOS.MordellWeil.Weak.Spreading

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A] [IsDomain A]

section Formal

variable {C : Type*} [Category C]

theorem assoc3 {A₁ B₁ C₁ D₁ E₁ : C} (a : A₁ ⟶ B₁) (b : B₁ ⟶ C₁) (c : C₁ ⟶ D₁) (d : D₁ ⟶ E₁) :
    (a ≫ b ≫ c) ≫ d = a ≫ b ≫ c ≫ d := by simp

theorem chain_aux {P Q R S T W : C} (iota : P ⟶ Q) (cxl : Q ⟶ R) (cxg : P ⟶ S) (ainv : S ⟶ T)
    (fs : T ⟶ R) (ahom : T ⟶ S) (cxginv : S ⟶ P) (L : P ⟶ W) (Gt : R ⟶ W)
    (hαα : ainv ≫ ahom = 𝟙 S) (hXX : cxg ≫ cxginv = 𝟙 P)
    (claim2 : cxg ≫ ainv ≫ fs = iota ≫ cxl) (star : ahom ≫ cxginv ≫ L = fs ≫ Gt) :
    iota ≫ cxl ≫ Gt = L := by
  rw [← Category.assoc, ← claim2, Category.assoc, Category.assoc, ← star]
  rw [← Category.assoc ainv, hαα, Category.id_comp, ← Category.assoc, hXX, Category.id_comp]

theorem claim2_fst_aux {P S T R U : C} (cx : P ⟶ S) (ainv : S ⟶ T) (ahom : T ⟶ S) (fs : T ⟶ R)
    (fb : R ⟶ U) (fs1 : S ⟶ U) (hα : ahom ≫ fs1 = fs ≫ fb) (hαα : ainv ≫ ahom = 𝟙 S) :
    (cx ≫ ainv ≫ fs) ≫ fb = cx ≫ fs1 := by
  rw [Category.assoc, Category.assoc, ← hα, ← Category.assoc ainv, hαα, Category.id_comp]

theorem claim2_snd_aux {P S T R U Y : C} (cx : P ⟶ S) (ainv : S ⟶ T) (fs : T ⟶ R) (fb : R ⟶ U)
    (snσ : T ⟶ Y) (σ : Y ⟶ U) (sn1 : S ⟶ Y) (snF : P ⟶ Y) (cond : fs ≫ fb = snσ ≫ σ)
    (w1 : ainv ≫ snσ = sn1) (w2 : cx ≫ sn1 = snF) : (cx ≫ ainv ≫ fs) ≫ fb = snF ≫ σ := by
  rw [Category.assoc, Category.assoc, cond, ← Category.assoc ainv, w1, ← Category.assoc, w2]

end Formal

section Proj

variable {SF S₁ Sj W : Scheme.{u}}

theorem stage_proj (σ₁ : SF ⟶ S₁) (σj : SF ⟶ Sj) (b : Sj ⟶ S₁) {Xi Yi : Over S₁}
    (f : (Over.pullback σ₁).obj Xi ⟶ (Over.pullback σ₁).obj Yi)
    (g : (Over.pullback b).obj Xi ⟶ (Over.pullback b).obj Yi)
    (α : (Over.pullback σj).obj ((Over.pullback b).obj Xi) ≅ (Over.pullback σ₁).obj Xi)
    (β : (Over.pullback σj).obj ((Over.pullback b).obj Yi) ≅ (Over.pullback σ₁).obj Yi)
    (hβ : β.hom.left ≫ pullback.fst Yi.hom σ₁ =
      pullback.fst ((Over.pullback b).obj Yi).hom σj ≫ pullback.fst Yi.hom b)
    (hfg : α.hom ≫ f = (Over.pullback σj).map g ≫ β.hom) (π : Yi.left ⟶ W) :
    α.hom.left ≫ f.left ≫ pullback.fst Yi.hom σ₁ ≫ π =
      pullback.fst ((Over.pullback b).obj Xi).hom σj ≫ g.left ≫ pullback.fst Yi.hom b ≫ π := by
  have h := congrArg (fun z => Over.Hom.left z ≫ pullback.fst Yi.hom σ₁ ≫ π) hfg
  simp only [Over.comp_left, Category.assoc] at h
  rw [h, reassoc_of% hβ]
  have := pullbackMap_left_fst (τ := σj) g
  rw [reassoc_of% this]

theorem stage_proj_D {I : Type*} [Preorder I] (D : Iᵒᵖ ⥤ Scheme.{u}) (c : Cone D) {i j : I}
    (hij : i ≤ j) {Xi Yi : Over (D.obj (Opposite.op i))}
    (f : (Over.pullback (c.π.app (Opposite.op i))).obj Xi ⟶
      (Over.pullback (c.π.app (Opposite.op i))).obj Yi)
    (g : (Over.pullback (D.map (homOfLE hij).op)).obj Xi ⟶
      (Over.pullback (D.map (homOfLE hij).op)).obj Yi)
    (α : (Over.pullback (c.π.app (Opposite.op j))).obj
        ((Over.pullback (D.map (homOfLE hij).op)).obj Xi) ≅
      (Over.pullback (c.π.app (Opposite.op i))).obj Xi)
    (β : (Over.pullback (c.π.app (Opposite.op j))).obj
        ((Over.pullback (D.map (homOfLE hij).op)).obj Yi) ≅
      (Over.pullback (c.π.app (Opposite.op i))).obj Yi)
    (hβ : β.hom.left ≫ pullback.fst Yi.hom (c.π.app (Opposite.op i)) =
      pullback.fst ((Over.pullback (D.map (homOfLE hij).op)).obj Yi).hom (c.π.app (Opposite.op j)) ≫
        pullback.fst Yi.hom (D.map (homOfLE hij).op))
    (hfg : α.hom ≫ f = (Over.pullback (c.π.app (Opposite.op j))).map g ≫ β.hom) {W : Scheme.{u}}
    (π : Yi.left ⟶ W) :
    α.hom.left ≫ f.left ≫ pullback.fst Yi.hom (c.π.app (Opposite.op i)) ≫ π =
      pullback.fst ((Over.pullback (D.map (homOfLE hij).op)).obj Xi).hom (c.π.app (Opposite.op j)) ≫
        g.left ≫ pullback.fst Yi.hom (D.map (homOfLE hij).op) ≫ π := by
  have h := congrArg (fun z => Over.Hom.left z ≫ pullback.fst Yi.hom (c.π.app (Opposite.op i)) ≫ π)
    hfg
  simp only [Over.comp_left, Category.assoc] at h
  rw [h, reassoc_of% hβ]
  have := pullbackMap_left_fst (τ := c.π.app (Opposite.op j)) g
  rw [reassoc_of% this]

end Proj

/-- The diagram of the localizations `A[1/t]`, `t ≠ 0`. -/
abbrev dgm (A : Type u) [CommRing A] [IsDomain A] : (Idx (1 : A))ᵒᵖ ⥤ Scheme.{u} :=
  locDiagram (1 : A)

/-- Its limit cone, with vertex `Spec Frac A`. -/
abbrev cne (A : Type u) [CommRing A] [IsDomain A] : Cone (dgm A) :=
  locCone (K' := FractionRing A) (1 : A)

/-- The base index `1`. -/
abbrev i0 (A : Type u) [CommRing A] [IsDomain A] : Idx (1 : A) := ⟨1, one_ne_zero, dvd_rfl⟩

theorem cne_pi_eq : (cne A).π.app (Opposite.op (i0 A)) = sigma (1 : A) one_ne_zero := rfl

theorem cne_pi_eq' (j : Idx (1 : A)) : (cne A).π.app (Opposite.op j) = sigma j.1 j.2.1 := rfl

/-- The stage-`1` object `Alb × Spec A[1/1]`, over the stage scheme of the diagram. -/
abbrev Xs (Alb : Over (Spec (CommRingCat.of k))) :
    Over ((dgm A).obj (Opposite.op (i0 A))) := (baseChangeFun k (Localization.Away (1 : A))).obj Alb

/-- The stage-`1` object `𝒥 × Spec A[1/1]`, over the stage scheme of the diagram. -/
abbrev Ys (J : Over (Spec (CommRingCat.of A))) : Over ((dgm A).obj (Opposite.op (i0 A))) :=
  Jloc (1 : A) J

theorem exists_stage_spread (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [IsCommMonObj J]
    [IsAbelianScheme J] (Alb : Over (Spec (CommRingCat.of k))) [GrpObj Alb] [IsCommMonObj Alb]
    [IsAbelianVariety k Alb] (lamF : (baseChangeFun k (FractionRing A)).obj Alb ⟶ Jgen J) :
    ∃ (t : A) (ht : t ≠ 0) (u : (baseChangeFun k (Localization.Away t)).obj Alb ⟶ Jloc t J),
      iota Alb t ht ≫ u.left ≫ fstLoc t J = lamF.left ≫ genFst J := by
  haveI : Nonempty (Idx (1 : A)) := Idx.nonempty one_ne_zero
  have hc := locConeIsLimit (K' := FractionRing A) (1 : A) one_ne_zero
  haveI : ∀ i : (Idx (1 : A))ᵒᵖ, CompactSpace ((dgm A).obj i) :=
    fun i => inferInstanceAs (CompactSpace (Spec _))
  haveI : ∀ i : (Idx (1 : A))ᵒᵖ, QuasiSeparatedSpace ((dgm A).obj i) :=
    fun i => inferInstanceAs (QuasiSeparatedSpace (Spec _))
  haveI : ∀ {a b : (Idx (1 : A))ᵒᵖ} (t : a ⟶ b), IsAffineHom ((dgm A).map t) :=
    fun t => inferInstance
  have hXfp : FinitePresentation ((baseChangeFun k (Localization.Away (1 : A))).obj Alb).hom :=
    ⟨inferInstanceAs (LocallyOfFinitePresentation ((baseChangeFun k (Localization.Away (1 : A))).obj
        Alb).hom),
     inferInstanceAs (QuasiCompact ((baseChangeFun k (Localization.Away (1 : A))).obj Alb).hom),
     inferInstanceAs (QuasiSeparated ((baseChangeFun k (Localization.Away (1 : A))).obj Alb).hom)⟩
  have hYfp : FinitePresentation (Jloc (1 : A) J).hom :=
    ⟨inferInstanceAs (LocallyOfFinitePresentation (Jloc (1 : A) J).hom),
     inferInstanceAs (QuasiCompact (Jloc (1 : A) J).hom),
     inferInstanceAs (QuasiSeparated (Jloc (1 : A) J).hom)⟩
  haveI : CompactSpace ((baseChangeFun k (Localization.Away (1 : A))).obj Alb).left :=
    E1.compactSpace_of_fp (dgm A) (i := i0 A)
      (X := (baseChangeFun k (Localization.Away (1 : A))).obj Alb) hXfp
  haveI : QuasiSeparatedSpace ((baseChangeFun k (Localization.Away (1 : A))).obj Alb).left :=
    E1.quasiSeparatedSpace_of_fp (dgm A) (i := i0 A)
      (X := (baseChangeFun k (Localization.Away (1 : A))).obj Alb) hXfp
  haveI : CompactSpace (Jloc (1 : A) J).left := E1.compactSpace_of_fp (dgm A) (i := i0 A) (X := Jloc (1 : A) J) hYfp
  haveI : QuasiSeparatedSpace (Jloc (1 : A) J).left := E1.quasiSeparatedSpace_of_fp (dgm A) (i := i0 A) (X := Jloc (1 : A) J) hYfp
  obtain ⟨j, hij, g, α, β, hα, hβ, hfg⟩ :=
    AlgebraicGeometry.LimitDescent.exists_morphism_after_baseChange_of_small (dgm A) (cne A) hc
      (i0 A) (Xs Alb) (Ys J)
      inferInstance inferInstance inferInstance inferInstance hXfp.1 hYfp.1
      ((cvXg Alb (1 : A) one_ne_zero).inv ≫ lamF ≫ (cvYg J (1 : A) one_ne_zero).hom)
  have hb₀ : (dgm A).map (homOfLE hij).op = Spec.map (CommRingCat.ofHom (transition hij)) :=
    locDiagram_map (1 : A) hij
  have hX : (dgm A).map (homOfLE hij).op ≫ specStruct k (Localization.Away (1 : A)) =
      specStruct k (Localization.Away j.1) := by
    rw [hb₀]
    unfold specStruct
    erw [← Spec.map_comp]
    congr 1
    ext x
    show transition hij (algebraMap k (Localization.Away (1 : A)) x) =
      algebraMap k (Localization.Away j.1) x
    rw [IsScalarTower.algebraMap_apply k A (Localization.Away (1 : A)),
      IsScalarTower.algebraMap_apply k A (Localization.Away j.1), transition_algebraMap]
  have hY : (dgm A).map (homOfLE hij).op ≫ locMap (1 : A) = locMap j.1 := by
    rw [hb₀]
    unfold locMap
    erw [← Spec.map_comp]
    congr 1
    ext x
    exact transition_algebraMap hij x
  refine ⟨j.1, j.2.1, (cvXl Alb _ hX).hom ≫ g ≫ (cvYl J _ hY).inv, ?_⟩
  have star : α.hom.left ≫ (cvXg Alb (1 : A) one_ne_zero).inv.left ≫ lamF.left ≫ genFst J =
      pullback.fst ((Over.pullback ((dgm A).map (homOfLE hij).op)).obj (Xs Alb)).hom
        ((cne A).π.app (Opposite.op j)) ≫
      (g.left ≫ pullback.fst (Ys J).hom ((dgm A).map (homOfLE hij).op) ≫
        fstLoc (1 : A) J) := by
    have p := stage_proj_D (dgm A) (cne A) hij _ g α β hβ hfg (fstLoc (1 : A) J)
    have hY1 : (cvYg J (1 : A) one_ne_zero).hom.left ≫
        pullback.fst (Ys J).hom ((cne A).π.app (Opposite.op (i0 A))) ≫ fstLoc (1 : A) J =
        genFst J :=
      cvIso_hom_left_fst (sigma (1 : A) one_ne_zero) (locMap (1 : A)) (genMap A)
        (sigma_comp_locMap (1 : A) one_ne_zero) J
    have e : Over.Hom.left ((cvXg Alb (1 : A) one_ne_zero).inv ≫ lamF ≫
        (cvYg J (1 : A) one_ne_zero).hom) ≫
        pullback.fst (Ys J).hom ((cne A).π.app (Opposite.op (i0 A))) ≫ fstLoc (1 : A) J =
        (cvXg Alb (1 : A) one_ne_zero).inv.left ≫ lamF.left ≫ genFst J := by
      simp only [Over.comp_left, Category.assoc]
      rw [hY1]
    exact (congrArg (fun z => α.hom.left ≫ z) e).symm.trans p
  have claim2 : (cvXg Alb (1 : A) one_ne_zero).hom.left ≫ α.inv.left ≫
      pullback.fst ((Over.pullback ((dgm A).map (homOfLE hij).op)).obj (Xs Alb)).hom
        ((cne A).π.app (Opposite.op j)) =
      iota Alb j.1 j.2.1 ≫ (cvXl Alb _ hX).hom.left := by
    have hαα : α.inv.left ≫ α.hom.left = 𝟙 _ := by
      have := congrArg Over.Hom.left α.inv_hom_id
      simpa using this
    refine pullback.hom_ext (f := (Xs Alb).hom) (g := (dgm A).map (homOfLE hij).op) ?_ ?_
    · have hσ : sigma j.1 j.2.1 ≫ (dgm A).map (homOfLE hij).op = sigma (1 : A) one_ne_zero :=
        (cne A).w (homOfLE hij).op
      have rhs : iota Alb j.1 j.2.1 ≫ (cvXl Alb _ hX).hom.left ≫
          pullback.fst (Xs Alb).hom ((dgm A).map (homOfLE hij).op) = iota Alb (1 : A) one_ne_zero :=
        iota_comp_cv Alb (1 : A) j.1 one_ne_zero j.2.1 _ hσ hX
      have lhs := claim2_fst_aux (cvXg Alb (1 : A) one_ne_zero).hom.left α.inv.left α.hom.left
        (pullback.fst ((Over.pullback ((dgm A).map (homOfLE hij).op)).obj (Xs Alb)).hom
          ((cne A).π.app (Opposite.op j)))
        (pullback.fst (Xs Alb).hom ((dgm A).map (homOfLE hij).op))
        (pullback.fst (Xs Alb).hom ((cne A).π.app (Opposite.op (i0 A)))) hα hαα
      exact lhs.trans ((cvX_left_fst Alb (1 : A) one_ne_zero).trans
        (rhs.symm.trans (Category.assoc _ _ _).symm))
    · have cond : pullback.fst ((Over.pullback ((dgm A).map (homOfLE hij).op)).obj (Xs Alb)).hom
          ((cne A).π.app (Opposite.op j)) ≫ pullback.snd (Xs Alb).hom ((dgm A).map (homOfLE hij).op) =
          pullback.snd ((Over.pullback ((dgm A).map (homOfLE hij).op)).obj (Xs Alb)).hom
            ((cne A).π.app (Opposite.op j)) ≫ (cne A).π.app (Opposite.op j) :=
        pullback.condition
      have w1 : α.inv.left ≫ pullback.snd ((Over.pullback ((dgm A).map (homOfLE hij).op)).obj
          (Xs Alb)).hom ((cne A).π.app (Opposite.op j)) =
          pullback.snd (Xs Alb).hom ((cne A).π.app (Opposite.op (i0 A))) := pb_w α.inv
      have w2 : (cvXg Alb (1 : A) one_ne_zero).hom.left ≫
          pullback.snd (Xs Alb).hom ((cne A).π.app (Opposite.op (i0 A))) =
          pullback.snd Alb.hom (specStruct k (FractionRing A)) := pb_w (cvXg Alb (1 : A) one_ne_zero).hom
      have lhs := claim2_snd_aux (cvXg Alb (1 : A) one_ne_zero).hom.left α.inv.left
        (pullback.fst ((Over.pullback ((dgm A).map (homOfLE hij).op)).obj (Xs Alb)).hom
          ((cne A).π.app (Opposite.op j)))
        (pullback.snd (Xs Alb).hom ((dgm A).map (homOfLE hij).op))
        (pullback.snd ((Over.pullback ((dgm A).map (homOfLE hij).op)).obj (Xs Alb)).hom
          ((cne A).π.app (Opposite.op j))) ((cne A).π.app (Opposite.op j)) _ _ cond w1 w2
      have w3 : (cvXl Alb _ hX).hom.left ≫ pullback.snd (Xs Alb).hom ((dgm A).map (homOfLE hij).op) =
          pullback.snd Alb.hom (specStruct k (Localization.Away j.1)) := pb_w (cvXl Alb _ hX).hom
      have rhs : (iota Alb j.1 j.2.1 ≫ (cvXl Alb _ hX).hom.left) ≫
          pullback.snd (Xs Alb).hom ((dgm A).map (homOfLE hij).op) =
          pullback.snd Alb.hom (specStruct k (FractionRing A)) ≫ (cne A).π.app (Opposite.op j) :=
        (Category.assoc _ _ _).trans
          ((congrArg (fun z => iota Alb j.1 j.2.1 ≫ z) w3).trans (iota_snd Alb j.1 j.2.1))
      exact lhs.trans rhs.symm
  have a1 : (cvYl J _ hY).inv.left ≫ fstLoc j.1 J =
      pullback.fst (Ys J).hom ((dgm A).map (homOfLE hij).op) ≫ fstLoc (1 : A) J :=
    cvIso_inv_left_fst _ (locMap (1 : A)) (locMap j.1) hY J
  have hαα : α.inv.left ≫ α.hom.left = 𝟙 _ := by
    have := congrArg Over.Hom.left α.inv_hom_id
    simpa using this
  have hXX : (cvXg Alb (1 : A) one_ne_zero).hom.left ≫ (cvXg Alb (1 : A) one_ne_zero).inv.left =
      𝟙 _ := by
    have := congrArg Over.Hom.left (cvXg Alb (1 : A) one_ne_zero).hom_inv_id
    simpa using this
  have key : Over.Hom.left ((cvXl Alb _ hX).hom ≫ g ≫ (cvYl J _ hY).inv) ≫ fstLoc j.1 J =
      (cvXl Alb _ hX).hom.left ≫ (g.left ≫ pullback.fst (Ys J).hom
        ((dgm A).map (homOfLE hij).op) ≫ fstLoc (1 : A) J) :=
    (assoc3 _ _ _ _).trans (congrArg (fun z => (cvXl Alb _ hX).hom.left ≫ g.left ≫ z) a1)
  rw [key]
  exact chain_aux _ _ _ _ _ _ _ _ _ hαα hXX claim2 star

end KLOS.Descent.Spread

end
