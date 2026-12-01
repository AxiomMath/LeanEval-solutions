module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit

set_option maxSynthPendingDepth 3

/-!
# G3-glue-B4, leaf P3a: spreading sections over affine opens in a limit of schemes
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Descent.Glue

variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
  [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] (c : Cone D) (hc : IsLimit c)

theorem cone_preimage_eq {j i : I} (f : j ⟶ i) (U : (D.obj i).Opens) :
    c.π.app j ⁻¹ᵁ D.map f ⁻¹ᵁ U = c.π.app i ⁻¹ᵁ U := by
  rw [← Scheme.Hom.comp_preimage, c.w]

include hc in
/-- **Sections over the preimage of an affine open spread to a stage.** -/
theorem exists_stage_section_of_affine (i : I) (U : (D.obj i).Opens) (hU : IsAffineOpen U)
    (s : Γ(c.pt, c.π.app i ⁻¹ᵁ U)) :
    ∃ (j : I) (f : j ⟶ i) (t : Γ(D.obj j, D.map f ⁻¹ᵁ U)),
      (c.π.app j).appLE (D.map f ⁻¹ᵁ U) (c.π.app i ⁻¹ᵁ U) (cone_preimage_eq D c f U).ge t = s := by
  have : ∀ j : Over i, IsAffine ((opensDiagram D i U).obj j) := fun j => hU.preimage (D.map _)
  obtain ⟨j, t, ht⟩ := exists_appTop_π_eq_of_isAffine_of_isLimit _ _
    (isLimitOpensCone D c hc i U) ((c.π.app i ⁻¹ᵁ U).topIso.inv s)
  refine ⟨j.left, j.hom, (D.map j.hom ⁻¹ᵁ U).topIso.hom t, ?_⟩
  have e : c.π.app i ⁻¹ᵁ U ≤ c.π.app j.left ⁻¹ᵁ D.map j.hom ⁻¹ᵁ U := (cone_preimage_eq D c j.hom U).ge
  have h1 := Scheme.Hom.resLE_app_top (U := D.map j.hom ⁻¹ᵁ U) (V := c.π.app i ⁻¹ᵁ U)
    (c.π.app j.left) e
  have h2 : (c.π.app j.left).resLE (D.map j.hom ⁻¹ᵁ U) (c.π.app i ⁻¹ᵁ U) e =
      (opensCone D c i U).π.app j := rfl
  rw [← h2] at ht
  change (((c.π.app j.left).resLE (D.map j.hom ⁻¹ᵁ U) (c.π.app i ⁻¹ᵁ U) e).app ⊤).hom t = _ at ht
  rw [h1] at ht
  apply (ConcreteCategory.bijective_of_isIso (c.π.app i ⁻¹ᵁ U).topIso.inv).1
  exact ht

/-- transition of sections to a smaller stage. -/
def stageMap {j j' i₀ : I} (g : j' ⟶ j) (f : j ⟶ i₀) (f' : j' ⟶ i₀) (hf : g ≫ f = f')
    (U : (D.obj i₀).Opens) : Γ(D.obj j, D.map f ⁻¹ᵁ U) ⟶ Γ(D.obj j', D.map f' ⁻¹ᵁ U) :=
  (D.map g).appLE _ _ (by rw [← hf, D.map_comp, Scheme.Hom.comp_preimage])

/-- sections are compatible with `stageMap` and the projection from the limit. -/
theorem appLE_stageMap {j j' i₀ : I} (g : j' ⟶ j) (f : j ⟶ i₀) (f' : j' ⟶ i₀) (hf : g ≫ f = f')
    (U : (D.obj i₀).Opens) (t : Γ(D.obj j, D.map f ⁻¹ᵁ U)) :
    (c.π.app j').appLE (D.map f' ⁻¹ᵁ U) (c.π.app i₀ ⁻¹ᵁ U) (cone_preimage_eq D c f' U).ge
        ((stageMap D g f f' hf U).hom t) =
      (c.π.app j).appLE (D.map f ⁻¹ᵁ U) (c.π.app i₀ ⁻¹ᵁ U) (cone_preimage_eq D c f U).ge t := by
  unfold stageMap
  rw [← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE]
  simp only [Cone.w]

theorem stageMap_comp {j j' j'' i₀ : I} (g : j' ⟶ j) (g' : j'' ⟶ j') (f : j ⟶ i₀) (f' : j' ⟶ i₀)
    (f'' : j'' ⟶ i₀) (hf : g ≫ f = f') (hf' : g' ≫ f' = f'') (hf'' : (g' ≫ g) ≫ f = f'')
    (U : (D.obj i₀).Opens) (t : Γ(D.obj j, D.map f ⁻¹ᵁ U)) :
    (stageMap D g' f' f'' hf' U).hom ((stageMap D g f f' hf U).hom t) =
      (stageMap D (g' ≫ g) f f'' hf'' U).hom t := by
  unfold stageMap
  rw [← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE]
  simp only [Functor.map_comp]

theorem appLE_res_res {X Y : Scheme.{u}} (f : X ⟶ Y) {U U' : Y.Opens} {V V' : X.Opens}
    (hU : U' ≤ U) (hV : V' ≤ V) (e : V ≤ f ⁻¹ᵁ U) (e' : V' ≤ f ⁻¹ᵁ U') (t : Γ(Y, U)) :
    f.appLE U' V' e' (Y.presheaf.map (homOfLE hU).op t) =
      X.presheaf.map (homOfLE hV).op (f.appLE U V e t) := by
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE,
    Scheme.Hom.appLE_map]

theorem stageMap_res {j j' i₀ : I} (g : j' ⟶ j) (f : j ⟶ i₀) (f' : j' ⟶ i₀) (hf : g ≫ f = f')
    {U U' : (D.obj i₀).Opens} (hU : U' ≤ U) (t : Γ(D.obj j, D.map f ⁻¹ᵁ U)) :
    (stageMap D g f f' hf U').hom ((D.obj j).presheaf.map
        (homOfLE (Scheme.Hom.preimage_mono _ hU)).op t) =
      (D.obj j').presheaf.map (homOfLE (Scheme.Hom.preimage_mono _ hU)).op
        ((stageMap D g f f' hf U).hom t) := by
  unfold stageMap
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE,
    Scheme.Hom.appLE_map]

theorem stageMap_appLE {j j' i₀ : I} (g : j' ⟶ j) (f : j ⟶ i₀) (f' : j' ⟶ i₀) (hf : g ≫ f = f')
    (U : (D.obj i₀).Opens) (x : Γ(D.obj i₀, U)) :
    (stageMap D g f f' hf U).hom ((D.map f).appLE U (D.map f ⁻¹ᵁ U) le_rfl x) =
      (D.map f').appLE U (D.map f' ⁻¹ᵁ U) le_rfl x := by
  unfold stageMap
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
  subst hf
  simp

theorem stageMap_congr {j j' i₀ : I} (g : j' ⟶ j) (f : j ⟶ i₀) (f' : j' ⟶ i₀) (hf : g ≫ f = f')
    (U : (D.obj i₀).Opens) (x y : Γ(D.obj j, D.map f ⁻¹ᵁ U))
    (h : (D.map g).app (D.map f ⁻¹ᵁ U) x = (D.map g).app (D.map f ⁻¹ᵁ U) y) :
    (stageMap D g f f' hf U).hom x = (stageMap D g f f' hf U).hom y := by
  unfold stageMap
  simp only [Scheme.Hom.appLE, CommRingCat.comp_apply]
  rw [h]

theorem appLE_inj_aux {X Y : Scheme.{u}} (f : X ⟶ Y) (O : Y.Opens) (V : X.Opens)
    (hV : f ⁻¹ᵁ O = V) (s t : Γ(Y, O))
    (h : f.appLE O V hV.ge s = f.appLE O V hV.ge t) : f.app O s = f.app O t := by
  subst hV
  simpa [Scheme.Hom.appLE] using h

include hc in
/-- **Finitely many equalities spread to a common stage.** -/
theorem exists_stage_eq_finite (hthin : ∀ {a b : I} (f g : a ⟶ b), f = g) {κ : Type*} [Finite κ]
    (i₀ : I) (U : κ → (D.obj i₀).Opens) (T : I) (h : T ⟶ i₀)
    (hUc : ∀ k, IsCompact ((D.map h ⁻¹ᵁ U k : (D.obj T).Opens) : Set (D.obj T)))
    (y z : ∀ k, Γ(D.obj T, D.map h ⁻¹ᵁ U k))
    (hyz : ∀ k, (c.π.app T).appLE (D.map h ⁻¹ᵁ U k) (c.π.app i₀ ⁻¹ᵁ U k)
        (cone_preimage_eq D c h (U k)).ge (y k) =
      (c.π.app T).appLE (D.map h ⁻¹ᵁ U k) (c.π.app i₀ ⁻¹ᵁ U k)
        (cone_preimage_eq D c h (U k)).ge (z k)) :
    ∃ (T' : I) (g : T' ⟶ T), ∀ k, (stageMap D g h (g ≫ h) rfl (U k)).hom (y k) =
      (stageMap D g h (g ≫ h) rfl (U k)).hom (z k) := by
  classical
  have := Fintype.ofFinite κ
  have key : ∀ s : Finset κ, ∃ (T' : I) (g : T' ⟶ T), ∀ k ∈ s,
      (stageMap D g h (g ≫ h) rfl (U k)).hom (y k) =
        (stageMap D g h (g ≫ h) rfl (U k)).hom (z k) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨T, 𝟙 _, by simp⟩
    | insert k₀ s hk₀ ih =>
      obtain ⟨T₁, g, hg⟩ := ih
      obtain ⟨j, f, hf⟩ := exists_app_map_eq_map_of_isLimit D c hc (i := T)
        (U := D.map h ⁻¹ᵁ U k₀) (hUc k₀) (y k₀) (z k₀)
        (appLE_inj_aux (c.π.app T) _ _ (cone_preimage_eq D c h (U k₀)) _ _ (hyz k₀))
      obtain ⟨T₂, g₁, g₂, -⟩ := IsCofilteredOrEmpty.cone_objs T₁ j
      refine ⟨T₂, g₂ ≫ f, fun k hk => ?_⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      · have h1 := stageMap_congr D f h (f ≫ h) rfl (U k) _ _ hf
        rw [← stageMap_comp D f g₂ h (f ≫ h) ((g₂ ≫ f) ≫ h) rfl (hthin _ _) (hthin _ _) (U k),
          ← stageMap_comp D f g₂ h (f ≫ h) ((g₂ ≫ f) ≫ h) rfl (hthin _ _) (hthin _ _) (U k), h1]
      · have e : g₂ ≫ f = g₁ ≫ g := hthin _ _
        rw [e, ← stageMap_comp D g g₁ h (g ≫ h) ((g₁ ≫ g) ≫ h) rfl (hthin _ _) (hthin _ _) (U k),
          ← stageMap_comp D g g₁ h (g ≫ h) ((g₁ ≫ g) ≫ h) rfl (hthin _ _) (hthin _ _) (U k),
          hg k hk]
  obtain ⟨T', g, hg⟩ := key Finset.univ
  exact ⟨T', g, fun k => hg k (Finset.mem_univ k)⟩

include hc in
/-- **Finitely many sections over affine opens spread to a common stage.** -/
theorem exists_stage_finite (hthin : ∀ {a b : I} (f g : a ⟶ b), f = g) {κ : Type*} [Finite κ]
    (i₀ : I) (U : κ → (D.obj i₀).Opens) (hU : ∀ k, IsAffineOpen (U k))
    (x : ∀ k, Γ(c.pt, c.π.app i₀ ⁻¹ᵁ U k)) :
    ∃ (T : I) (h : T ⟶ i₀) (y : ∀ k, Γ(D.obj T, D.map h ⁻¹ᵁ U k)), ∀ k,
      (c.π.app T).appLE (D.map h ⁻¹ᵁ U k) (c.π.app i₀ ⁻¹ᵁ U k)
        (cone_preimage_eq D c h (U k)).ge (y k) = x k := by
  classical
  have := Fintype.ofFinite κ
  have key : ∀ s : Finset κ, ∃ (T : I) (h : T ⟶ i₀), ∀ k ∈ s,
      ∃ y : Γ(D.obj T, D.map h ⁻¹ᵁ U k), (c.π.app T).appLE (D.map h ⁻¹ᵁ U k)
        (c.π.app i₀ ⁻¹ᵁ U k) (cone_preimage_eq D c h (U k)).ge y = x k := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨i₀, 𝟙 _, by simp⟩
    | insert k₀ s hk₀ ih =>
      obtain ⟨T, h, hT⟩ := ih
      obtain ⟨j, f, t, ht⟩ := exists_stage_section_of_affine D c hc i₀ (U k₀) (hU k₀) (x k₀)
      obtain ⟨T', g₁, g₂, -⟩ := IsCofilteredOrEmpty.cone_objs T j
      refine ⟨T', g₁ ≫ h, fun k hk => ?_⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      · refine ⟨(stageMap D g₂ f (g₁ ≫ h) (hthin _ _) (U k)).hom t, ?_⟩
        rw [appLE_stageMap D c g₂ f (g₁ ≫ h) (hthin _ _) (U k) t]
        exact ht
      · obtain ⟨y, hy⟩ := hT k hk
        refine ⟨(stageMap D g₁ h (g₁ ≫ h) rfl (U k)).hom y, ?_⟩
        rw [appLE_stageMap D c g₁ h (g₁ ≫ h) rfl (U k) y]
        exact hy
  obtain ⟨T, h, hT⟩ := key Finset.univ
  choose y hy using fun k => hT k (Finset.mem_univ k)
  exact ⟨T, h, y, hy⟩

end KLOS.Descent.Glue

end
