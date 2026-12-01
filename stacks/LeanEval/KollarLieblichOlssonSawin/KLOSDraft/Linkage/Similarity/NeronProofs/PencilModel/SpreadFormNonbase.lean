module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormLocal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormRatio
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormPoint
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadLine
import StacksFrontier.AlgebraicGeometry.AmpleThickeningAscent.PullbackNonvanishing
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadSmoothAuxPB

set_option maxSynthPendingDepth 3

/-!
# Points of `Γ` over a non-base point of `{s₁ ≠ 0}`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules
  Stacks.Divisors Polynomial

open scoped Stacks.ModuleStalk

universe u

namespace KLOS.Lsim

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  {s₀ s₁ : Γ(L, ⊤)}

theorem pgs_smul_open {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) (a : Γ(X, U))
    (s s' : Γ(M, ⊤))
    (h : a • M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s =
      M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s') :
    (U.topIso.inv a) • pullbackGlobalSections U.ι M s = pullbackGlobalSections U.ι M s' := by
  have h1 := Stacks.AmpleThickeningAscent.pullbackSection_smul U.ι M a
    (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s)
  rw [h] at h1
  have h2 := Stacks.AmpleThickeningAscent.pullbackSection_res U.ι M (le_top : U ≤ ⊤) s
  have h3 := Stacks.AmpleThickeningAscent.pullbackSection_res U.ι M (le_top : U ≤ ⊤) s'
  rw [← h3, ← h2] at h1
  set N := (Scheme.Modules.pullback U.ι).obj M
  have hle : U.ι ⁻¹ᵁ U ≤ U.ι ⁻¹ᵁ ⊤ := U.ι.preimage_mono le_top
  have hiso : IsIso (homOfLE hle) := by
    refine ⟨homOfLE (by simp), Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hinj : Function.Injective (N.presheaf.map (homOfLE hle).op) :=
    (ConcreteCategory.bijective_of_isIso (N.presheaf.map (homOfLE hle).op)).1
  apply hinj
  have key := Scheme.Modules.map_smul N (homOfLE hle) (U.topIso.inv a)
    (pullbackGlobalSections U.ι M s)
  refine Eq.trans key ?_
  have e : (U.toScheme).presheaf.map (homOfLE hle).op (U.topIso.inv a) = U.ι.app U a := by
    rw [Scheme.Opens.ι_app_self]
    change (X.presheaf.map _ ≫ X.presheaf.map _) a = _
    erw [← Functor.map_comp]
    rfl
  refine Eq.trans (congrArg (fun r => r • _) e) ?_
  rw [pgs_eq_pullbackSection, pgs_eq_pullbackSection]
  exact h1.symm

theorem stalkIso_germ_appTop {X : Scheme.{u}} (U : X.Opens) (x' : U) (r : Γ(X, ⊤)) :
    (U.stalkIso x').hom.hom ((U.toScheme.presheaf.germ ⊤ x' trivial).hom (U.ι.appTop r)) =
      (X.presheaf.germ ⊤ x'.1 trivial).hom r := by
  have h := ConcreteCategory.congr_hom
    (Scheme.Opens.germ_stalkIso_hom U (V := ⊤) x' trivial) (U.ι.appTop r)
  simp only [ConcreteCategory.comp_apply] at h
  refine h.trans ?_
  rw [Scheme.Opens.ι_appTop]
  exact X.presheaf.germ_res_apply _ _ _ _

theorem stalkIso_germ_topIso_inv {X : Scheme.{u}} (U : X.Opens) (x' : U) (c : Γ(X, U)) :
    (U.stalkIso x').hom.hom ((U.toScheme.presheaf.germ ⊤ x' trivial).hom (U.topIso.inv c)) =
      (X.presheaf.germ U x'.1 x'.2).hom c := by
  have h := ConcreteCategory.congr_hom
    (Scheme.Opens.germ_stalkIso_hom U (V := ⊤) x' trivial) (U.topIso.inv c)
  simp only [ConcreteCategory.comp_apply] at h
  refine h.trans ?_
  rw [Scheme.Opens.topIso_inv]
  exact X.presheaf.germ_res_apply _ _ _ _

theorem isUnit_germ_eval_iff (U : S.Opens) (x' : U) (c : Γ(S, U)) (P : K[X]) :
    IsUnit ((U.toScheme.presheaf.germ ⊤ x' trivial).hom
      (P.eval₂ (algebraMapΓ (U.ι ≫ gS)) (-(U.topIso.inv c)))) ↔
    IsUnit (P.eval₂ (stalkAlg gS x'.1) (-((S.presheaf.germ U x'.1 x'.2).hom c))) := by
  let e := (U.stalkIso x').commRingCatIsoToRingEquiv
  rw [← MulEquiv.isUnit_map e.toMulEquiv]
  have h1 : e ((U.toScheme.presheaf.germ ⊤ x' trivial).hom
      (P.eval₂ (algebraMapΓ (U.ι ≫ gS)) (-(U.topIso.inv c)))) =
      P.eval₂ ((e.toRingHom.comp (U.toScheme.presheaf.germ ⊤ x' trivial).hom).comp
        (algebraMapΓ (U.ι ≫ gS))) (e ((U.toScheme.presheaf.germ ⊤ x' trivial).hom
          (-(U.topIso.inv c)))) :=
    Polynomial.hom_eval₂ P (algebraMapΓ (U.ι ≫ gS))
      (e.toRingHom.comp (U.toScheme.presheaf.germ ⊤ x' trivial).hom) _
  have h2 : ((e.toRingHom.comp (U.toScheme.presheaf.germ ⊤ x' trivial).hom).comp
        (algebraMapΓ (U.ι ≫ gS))) = stalkAlg gS x'.1 := by
    ext k
    exact stalkIso_germ_appTop U x' _
  have h3 : e ((U.toScheme.presheaf.germ ⊤ x' trivial).hom (-(U.topIso.inv c))) =
      -((S.presheaf.germ U x'.1 x'.2).hom c) := by
    rw [map_neg, map_neg]
    exact congrArg Neg.neg (stalkIso_germ_topIso_inv U x' c)
  have h1' := h1
  change e.toMulEquiv _ = _ at h1'
  rw [h1', h2, h3]

theorem appTop_polyAtCoord {Z : Scheme.{u}} (F : Z ⟶ 𝔸(PUnit.{u+1}; S)) (P : K[X]) :
    (F ≫ AffineSpace.map PUnit.{u+1} gS).appTop (polyAtCoord P) =
      P.eval₂ (algebraMapΓ (F ≫ lineToBase S ≫ gS)) (F.appTop (AffineSpace.coord S PUnit.unit)) := by
  have hover : AffineSpace.map PUnit.{u+1} gS ≫ Line.toSpec K = lineToBase S ≫ gS :=
    AffineSpace.map_over (n := PUnit.{u+1}) gS
  unfold polyAtCoord
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have h1 := Polynomial.hom_eval₂ P
    ((Line.toSpec K).appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom)
    (AffineSpace.map PUnit.{u+1} gS).appTop.hom
    (AffineSpace.coord (Spec (.of K)) PUnit.unit)
  have h2 := Polynomial.hom_eval₂ P
    ((AffineSpace.map PUnit.{u+1} gS).appTop.hom.comp
      ((Line.toSpec K).appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom))
    F.appTop.hom
    ((AffineSpace.map PUnit.{u+1} gS).appTop.hom
      (AffineSpace.coord (Spec (.of K)) PUnit.unit))
  rw [h1, h2, AffineSpace.map_appTop_coord]
  congr 1
  ext k
  simp only [RingHom.comp_apply, algebraMapΓ]
  rw [← hover]
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

/-- **`π₁ : Γ ⟶ S` is injective off the base points** (equivalently, a non-base point of `S` lies in
exactly one member of the pencil, and at most one point of `Γ` lies over it): over the open
`s₁ ≠ 0` the projection is an isomorphism, and a point of `Γ` over a point where `s₁` vanishes
lies over a base point. -/
theorem graphToS_injOn_nb {w w' : graphZ L s₀ s₁}
    (h : (graphToS L s₀ s₁).base w = (graphToS L s₀ s₁).base w')
    (hx : (graphToS L s₀ s₁).base w ∉ zeroSetOf L s₀ ∩ zeroSetOf L s₁) : w = w' := by
  have h1 : (graphToS L s₀ s₁).base w ∉ zeroSetOf L s₁ :=
    fun h1 => hx ⟨graphToS_mem_zeroSetOf_zero w h1, h1⟩
  let U : S.Opens := ⟨Stacks.Ample.nonvanishingLocus L s₁,
    Stacks.NonvanishingOpen.isOpen_nonvanishingLocus S L s₁⟩
  have hU : ∀ x ∈ U, x ∉ zeroSetOf L s₁ := fun x hx hx' => hx' hx
  obtain ⟨g', hg', hcomm⟩ := exists_isIso_graphZ_restrict (L := L) (s₀ := s₀) (s₁ := s₁) U hU
  have hmem : ∀ v : graphZ L s₀ s₁, (graphToS L s₀ s₁).base v ∉ zeroSetOf L s₁ →
      v ∈ graphToS L s₀ s₁ ⁻¹ᵁ U := fun v hv => by
    show (graphToS L s₀ s₁).base v ∈ U
    simpa [U, zeroSetOf] using hv
  have hw : w' ∈ graphToS L s₀ s₁ ⁻¹ᵁ U := hmem w' (h ▸ h1)
  let a : (graphToS L s₀ s₁ ⁻¹ᵁ U).toScheme := ⟨w, hmem w h1⟩
  let a' : (graphToS L s₀ s₁ ⁻¹ᵁ U).toScheme := ⟨w', hw⟩
  have hga : U.ι.base (g'.base a) = (graphToS L s₀ s₁).base w := by
    exact (congrArg (fun f => f.base a) hcomm).symm
  have hga' : U.ι.base (g'.base a') = (graphToS L s₀ s₁).base w' := by
    exact (congrArg (fun f => f.base a') hcomm).symm
  have hUinj : Function.Injective U.ι.base := U.ι.isOpenEmbedding.injective
  haveI := hg'
  have hgi : Function.Injective g'.base := (Scheme.Hom.isOpenEmbedding g').injective
  have : a = a' := hgi (hUinj (hga.trans (h.trans hga'.symm)))
  exact congrArg Subtype.val this

theorem exists_ratio_fn' (t₀ t₁ : Γ(L, ⊤)) :
    ∃ c : Γ(S, Stacks.NonvanishingOpen.nonvanishingOpen S L t₁),
      c • L.presheaf.map (homOfLE (le_top :
        Stacks.NonvanishingOpen.nonvanishingOpen S L t₁ ≤ ⊤)).op t₁ =
        L.presheaf.map (homOfLE (le_top :
          Stacks.NonvanishingOpen.nonvanishingOpen S L t₁ ≤ ⊤)).op t₀ ∧
      ∀ (x : S) (hx : x ∈ Stacks.NonvanishingOpen.nonvanishingOpen S L t₁)
        (e : L.presheaf.stalk x), IsStalkBasis L x e → ∀ a b : S.presheaf.stalk x,
        (L.presheaf.Γgerm x).hom t₀ = a • e → (L.presheaf.Γgerm x).hom t₁ = b • e →
        (S.presheaf.germ _ x hx).hom c * b = a := by
  obtain ⟨c, hc⟩ := (Stacks.NonvanishingSpelling.bijective_smul S L t₁
    (le_refl (Stacks.NonvanishingOpen.nonvanishingOpen S L t₁))).2
    (L.presheaf.map (homOfLE (le_top : Stacks.NonvanishingOpen.nonvanishingOpen S L t₁ ≤ ⊤)).op t₀)
  refine ⟨c, hc, fun x hx e he a b h0 h1 => ?_⟩
  have h2 := congrArg (L.presheaf.germ _ x hx).hom hc
  simp only at h2
  rw [Stacks.ModuleStalk.germ_smul L x _ hx, L.presheaf.Γgerm_res_apply x hx,
    L.presheaf.Γgerm_res_apply x hx, h0, h1, smul_smul] at h2
  exact he.injective h2

theorem exists_sg (s₀ s₁ : Γ(L, ⊤)) (U : S.Opens) (c : Γ(S, U))
    (hc : c • L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s₁ =
        L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s₀) :
    ∃ sg : U.toScheme ⟶ graphZ L s₀ s₁,
      (sg ≫ graphIotaV L s₀ s₁) ≫ lineToBase S = U.ι ∧
      (sg ≫ graphIotaV L s₀ s₁).appTop (AffineSpace.coord S PUnit.unit) = -(U.topIso.inv c) := by
  have hc' : (U.topIso.inv c) • pullbackGlobalSections U.ι L s₁ = pullbackGlobalSections U.ι L s₀ :=
    pgs_smul_open L U c s₁ s₀ hc
  let σ₀ : U.toScheme ⟶ 𝔸(PUnit.{u+1}; S) := AffineSpace.homOfVector U.ι (fun _ => -(U.topIso.inv c))
  have hσ₀π : σ₀ ≫ lineToBase S = U.ι := AffineSpace.homOfVector_over _ _
  have hσ₀c : σ₀.appTop (AffineSpace.coord S PUnit.unit) = -(U.topIso.inv c) :=
    AffineSpace.homOfVector_appTop_coord _ _ _
  obtain ⟨sg, hsg⟩ : ∃ g : U.toScheme ⟶ graphZ L s₀ s₁, g ≫ graphIotaV L s₀ s₁ = σ₀ := by
    rw [exists_factor_graphZ_iff, hσ₀c, hσ₀π, neg_smul, hc']
    exact add_neg_cancel _
  exact ⟨sg, by rw [hsg, hσ₀π], by rw [hsg, hσ₀c]⟩

theorem vanishes_iff_eval_mem_aux (U : S.Opens) (c : Γ(S, U))
    (hc : c • L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s₁ =
        L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s₀)
    (hgerm : ∀ (x : S) (hx : x ∈ U)
        (e : L.presheaf.stalk x), IsStalkBasis L x e → ∀ a b : S.presheaf.stalk x,
        (L.presheaf.Γgerm x).hom s₀ = a • e → (L.presheaf.Γgerm x).hom s₁ = b • e →
        (S.presheaf.germ _ x hx).hom c * b = a)
    (P : K[X]) {x : S}
    (hxU : x ∈ U) (hx : x ∉ zeroSetOf L s₁) (e : L.presheaf.stalk x) (he : IsStalkBasis L x e)
    (a b : S.presheaf.stalk x) (ha : (L.presheaf.Γgerm x).hom s₀ = a • e)
    (hb : (L.presheaf.Γgerm x).hom s₁ = b • e) (t : S.presheaf.stalk x) (ht : t * (-b) = a) :
    (∃ w : graphZ L s₀ s₁, (graphToS L s₀ s₁).base w = x) ∧
    ∀ w : graphZ L s₀ s₁, (graphToS L s₀ s₁).base w = x →
      ((graphToLine L s₀ s₁ gS).base w ∉ (Line K).basicOpen (polyAtCoord P) ↔
        P.eval₂ (stalkAlg gS x) t ∈ IsLocalRing.maximalIdeal (S.presheaf.stalk x)) := by
  classical
  obtain ⟨sg, hsgπ, hsgc⟩ := exists_sg s₀ s₁ U c hc
  let x' : U.toScheme := ⟨x, hxU⟩
  set w0 : graphZ L s₀ s₁ := sg.base x' with hw0def
  have hw0 : (graphToS L s₀ s₁).base w0 = x := by
    show ((sg ≫ graphIotaV L s₀ s₁) ≫ lineToBase S).base x' = x
    rw [hsgπ]
    rfl
  have hnb : x ∉ zeroSetOf L s₀ ∩ zeroSetOf L s₁ := fun h => hx h.2
  have hbm : b ∉ IsLocalRing.maximalIdeal (S.presheaf.stalk x) :=
    fun h => hx ((mem_zeroSetOf_iff_of_basis s₁ x e he b hb).2 h)
  have hbu : IsUnit b := IsLocalRing.notMem_maximalIdeal.1 hbm
  have hcx : -((S.presheaf.germ U x hxU).hom c) = t := by
    have h1 := hgerm x hxU e he a b ha hb
    have h2 : ((S.presheaf.germ U x hxU).hom c + t) * b = 0 := by
      rw [add_mul, h1]
      have : t * b = -a := by rw [← ht]; ring
      rw [this]; ring
    have h3 := (hbu.mul_left_eq_zero).1 h2
    exact neg_eq_of_add_eq_zero_right h3
  have hkey : (graphToLine L s₀ s₁ gS).base w0 ∉ (Line K).basicOpen (polyAtCoord P) ↔
      P.eval₂ (stalkAlg gS x) t ∈ IsLocalRing.maximalIdeal (S.presheaf.stalk x) := by
    set F := sg ≫ graphIotaV L s₀ s₁ with hF
    have hline : (graphToLine L s₀ s₁ gS).base w0 =
        (F ≫ AffineSpace.map PUnit.{u+1} gS).base x' := rfl
    rw [hline]
    have hmem : (F ≫ AffineSpace.map PUnit.{u+1} gS).base x' ∈
        (Line K).basicOpen (polyAtCoord P) ↔
        x' ∈ U.toScheme.basicOpen ((F ≫ AffineSpace.map PUnit.{u+1} gS).appTop (polyAtCoord P)) := by
      rw [← Scheme.preimage_basicOpen_top]; rfl
    rw [hmem, Scheme.mem_basicOpen_top, appTop_polyAtCoord, hsgc,
      show F ≫ lineToBase S ≫ gS = U.ι ≫ gS by rw [← Category.assoc, hF, hsgπ],
      isUnit_germ_eval_iff U x' c P, hcx, ← IsLocalRing.notMem_maximalIdeal]
    exact not_not
  refine ⟨⟨w0, hw0⟩, fun w hw => ?_⟩
  have := graphToS_injOn_nb (hw.trans hw0.symm) (hw ▸ hnb)
  subst this
  exact hkey

theorem exists_point_iff_eval_mem_aux (U : S.Opens) (c : Γ(S, U))
    (hc : c • L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s₁ =
        L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s₀)
    (hgerm : ∀ (x : S) (hx : x ∈ U)
        (e : L.presheaf.stalk x), IsStalkBasis L x e → ∀ a b : S.presheaf.stalk x,
        (L.presheaf.Γgerm x).hom s₀ = a • e → (L.presheaf.Γgerm x).hom s₁ = b • e →
        (S.presheaf.germ _ x hx).hom c * b = a)
    (P : K[X]) (hP : Irreducible P) {x : S}
    (hxU : x ∈ U) (hx : x ∉ zeroSetOf L s₁) (e : L.presheaf.stalk x) (he : IsStalkBasis L x e)
    (a b : S.presheaf.stalk x) (ha : (L.presheaf.Γgerm x).hom s₀ = a • e)
    (hb : (L.presheaf.Γgerm x).hom s₁ = b • e) (t : S.presheaf.stalk x) (ht : t * (-b) = a) :
    (∃ w : graphZ L s₀ s₁, (graphToLine L s₀ s₁ gS).base w = polyPt P hP ∧
        (graphToS L s₀ s₁).base w = x) ↔
      P.eval₂ (stalkAlg gS x) t ∈ IsLocalRing.maximalIdeal (S.presheaf.stalk x) := by
  classical
  obtain ⟨sg, hsgπ, hsgc⟩ := exists_sg s₀ s₁ U c hc
  let x' : U.toScheme := ⟨x, hxU⟩
  set w0 : graphZ L s₀ s₁ := sg.base x' with hw0def
  have hw0 : (graphToS L s₀ s₁).base w0 = x := by
    show ((sg ≫ graphIotaV L s₀ s₁) ≫ lineToBase S).base x' = x
    rw [hsgπ]
    rfl
  have hnb : x ∉ zeroSetOf L s₀ ∩ zeroSetOf L s₁ := fun h => hx h.2
  -- the germ of the ratio
  have hbm : b ∉ IsLocalRing.maximalIdeal (S.presheaf.stalk x) :=
    fun h => hx ((mem_zeroSetOf_iff_of_basis s₁ x e he b hb).2 h)
  have hbu : IsUnit b := IsLocalRing.notMem_maximalIdeal.1 hbm
  have hcx : -((S.presheaf.germ U x hxU).hom c) = t := by
    have h1 := hgerm x hxU e he a b ha hb
    have h2 : ((S.presheaf.germ U x hxU).hom c + t) * b = 0 := by
      rw [add_mul, h1]
      have : t * b = -a := by rw [← ht]; ring
      rw [this]; ring
    have h3 := (hbu.mul_left_eq_zero).1 h2
    exact neg_eq_of_add_eq_zero_right h3
  have hkey : (graphToLine L s₀ s₁ gS).base w0 = polyPt P hP ↔
      P.eval₂ (stalkAlg gS x) t ∈ IsLocalRing.maximalIdeal (S.presheaf.stalk x) := by
    rw [eq_polyPt_iff]
    exact (vanishes_iff_eval_mem_aux U c hc hgerm P hxU hx e he a b ha hb t ht).2 w0 hw0
  constructor
  · rintro ⟨w, hw1, hw2⟩
    have := graphToS_injOn_nb (hw2.trans hw0.symm) (hw2 ▸ hnb)
    subst this
    exact hkey.1 hw1
  · intro h
    exact ⟨w0, hkey.2 h, hw0⟩

/-- **The point of `Γ` over a non-base point of `{s₁ ≠ 0}`**: for `x` with `s₁(x) ≠ 0`, `s₀ = a e`,
`s₁ = b e` and `t(-b) = a` (so `t = -a/b` is the value of the pencil parameter at `x`), some point of
`Γ` lies over `x` and over the closed point `(P)` of `𝔸¹_K` iff `P(t) ∈ 𝔪_x`.

Math.  On `U = {s₁ ≠ 0}` (`SpreadAuxV.exists_isIso_graphZ_restrict`) the projection `Γ ⟶ S` has an inverse
`sg : U ⟶ Γ`, with `t ∘ sg = -c`, where `c ∈ Γ(U, 𝒪)` is the ratio `s₀ / s₁`
(`exists_ratio_fn`); any point of `Γ` over `x ∈ U` is `sg x` (`graphToS_injOn`); and `sg x` lies over
`(P)` iff `P(-c)` vanishes at `x` (`eq_polyPt_iff`), i.e. `P(t) ∈ 𝔪_x` since `c_x b = a`. -/
theorem exists_point_iff_eval_mem (P : K[X]) (hP : Irreducible P) {x : S}
    (hx : x ∉ zeroSetOf L s₁) (e : L.presheaf.stalk x) (he : IsStalkBasis L x e)
    (a b : S.presheaf.stalk x) (ha : (L.presheaf.Γgerm x).hom s₀ = a • e)
    (hb : (L.presheaf.Γgerm x).hom s₁ = b • e) (t : S.presheaf.stalk x) (ht : t * (-b) = a) :
    (∃ w : graphZ L s₀ s₁, (graphToLine L s₀ s₁ gS).base w = polyPt P hP ∧
        (graphToS L s₀ s₁).base w = x) ↔
      P.eval₂ (stalkAlg gS x) t ∈ IsLocalRing.maximalIdeal (S.presheaf.stalk x) := by
  obtain ⟨c, hc, hgerm⟩ := exists_ratio_fn' s₀ s₁
  exact exists_point_iff_eval_mem_aux _ c hc hgerm P hP (Classical.not_not.1 hx) hx e he a b ha hb t ht

/-- Arbitrary-`P` version: every point `w` of `Γ` over `x` lies over a zero of `P` iff `P(t) ∈ 𝔪_x`
(and some point lies over `x`). -/
theorem vanishes_iff_eval_mem (P : K[X]) {x : S}
    (hx : x ∉ zeroSetOf L s₁) (e : L.presheaf.stalk x) (he : IsStalkBasis L x e)
    (a b : S.presheaf.stalk x) (ha : (L.presheaf.Γgerm x).hom s₀ = a • e)
    (hb : (L.presheaf.Γgerm x).hom s₁ = b • e) (t : S.presheaf.stalk x) (ht : t * (-b) = a) :
    (∃ w : graphZ L s₀ s₁, (graphToS L s₀ s₁).base w = x) ∧
    ∀ w : graphZ L s₀ s₁, (graphToS L s₀ s₁).base w = x →
      ((graphToLine L s₀ s₁ gS).base w ∉ (Line K).basicOpen (polyAtCoord P) ↔
        P.eval₂ (stalkAlg gS x) t ∈ IsLocalRing.maximalIdeal (S.presheaf.stalk x)) := by
  obtain ⟨c, hc, hgerm⟩ := exists_ratio_fn' s₀ s₁
  exact vanishes_iff_eval_mem_aux _ c hc hgerm P (Classical.not_not.1 hx) hx e he a b ha hb t ht

end KLOS.Lsim

end
