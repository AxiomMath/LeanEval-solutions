module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Graph

set_option maxSynthPendingDepth 3

/-!
# Ji (c): the kernel of `Cl(X') → Pic(C'_η)`

Proof of `kernel_generic_fibre` (statement (c) of `Graph.lean`), reduced to the comparison between
the generic fibre `C = q.fiber η` of `q : X' ⟶ Y` and `X'` itself (`C` is the localisation of `X'`
at the generic point `η` of `Y`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace KLOS.Ji

/-- The stalk maps of the inclusion of the generic fibre are isomorphisms (it is a localisation). -/
theorem isIso_residue_generic (Y : Scheme.{u}) [IsIntegral Y] :
    IsIso (Y.residue (genericPoint Y)) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨?_, IsLocalRing.residue_surjective⟩
  rw [injective_iff_map_eq_zero]
  intro a ha
  have : a ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk (genericPoint Y)) :=
    (IsLocalRing.residue_eq_zero_iff a).1 ha
  rw [IsLocalRing.maximalIdeal_eq_bot] at this
  simpa using this

theorem exists_lift_aux (Y : Scheme.{u}) [IsIntegral Y]
    (R : CommRingCat.{u}) (k : Spec R ⟶ Y) (z : Y) (hz : z = genericPoint Y)
    (φ : Y.presheaf.stalk z ⟶ R) (h : Spec.map φ ≫ Y.fromSpecStalk z = k) :
    ∃ g : Spec R ⟶ Spec (Y.residueField (genericPoint Y)),
      g ≫ Y.fromSpecResidueField (genericPoint Y) = k := by
  subst hz
  have := isIso_residue_generic Y
  refine ⟨Spec.map φ ≫ inv (Spec.map (Y.residue _)), ?_⟩
  rw [Scheme.fromSpecResidueField, Category.assoc, IsIso.inv_hom_id_assoc, h]

theorem exists_lift_fromSpecResidueField_generic (Y : Scheme.{u}) [IsIntegral Y]
    (R : CommRingCat.{u}) [IsLocalRing R] (k : Spec R ⟶ Y)
    (hk : k (IsLocalRing.closedPoint R) = genericPoint Y) :
    ∃ g : Spec R ⟶ Spec (Y.residueField (genericPoint Y)),
      g ≫ Y.fromSpecResidueField (genericPoint Y) = k :=
  exists_lift_aux Y R k _ hk _ (Scheme.Spec_stalkClosedPointTo_fromSpecStalk k)


theorem isIso_stalkMap_fiberι_generic {X' Y : Scheme.{u}} [IsIntegral Y] (q : X' ⟶ Y)
    (w : q.fiber (genericPoint Y)) :
    IsIso ((q.fiberι (genericPoint Y)).stalkMap w) := by
  have key : ∀ (R : CommRingCat.{u}) [IsLocalRing R] (g : Spec R ⟶ q.fiber (genericPoint Y)),
      Function.Injective (Scheme.stalkClosedPointTo (g ≫ q.fiberι (genericPoint Y))).hom →
      IsIso ((q.fiberι (genericPoint Y)).stalkMap (g (IsLocalRing.closedPoint R))) := by
    intro R _ g hinj
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨?_, (q.fiberι (genericPoint Y)).stalkMap_surjective _⟩
    rw [Scheme.stalkClosedPointTo_comp g (q.fiberι (genericPoint Y))] at hinj
    exact Function.Injective.of_comp (f := (Scheme.stalkClosedPointTo g).hom) hinj
  set x := q.fiberι (genericPoint Y) w with hxdef
  have hx : q x = genericPoint Y := by
    have : x ∈ Set.range (q.fiberι (genericPoint Y)) := ⟨w, rfl⟩
    rw [q.range_fiberι] at this
    exact this
  obtain ⟨g', hg'⟩ := exists_lift_fromSpecResidueField_generic Y (X'.presheaf.stalk x)
    (X'.fromSpecStalk x ≫ q) (by
      have := Scheme.fromSpecStalk_closedPoint (x := x)
      show q (X'.fromSpecStalk x (IsLocalRing.closedPoint (X'.presheaf.stalk x))) = _
      rw [this]; exact hx)
  let g : Spec (X'.presheaf.stalk x) ⟶ q.fiber (genericPoint Y) :=
    pullback.lift (X'.fromSpecStalk x) g' hg'.symm
  have hg : g ≫ q.fiberι (genericPoint Y) = X'.fromSpecStalk x := pullback.lift_fst _ _ _
  have hw : g (IsLocalRing.closedPoint (X'.presheaf.stalk x)) = w := by
    apply (q.fiberι (genericPoint Y)).isEmbedding.injective
    have h1 := Scheme.fromSpecStalk_closedPoint (x := x)
    have h2 : (q.fiberι (genericPoint Y)) (g (IsLocalRing.closedPoint (X'.presheaf.stalk x))) =
        X'.fromSpecStalk x (IsLocalRing.closedPoint (X'.presheaf.stalk x)) := by
      rw [← hg]; rfl
    rw [h2, h1]
  have hinj : Function.Injective (Scheme.stalkClosedPointTo
      (g ≫ q.fiberι (genericPoint Y))).hom := by
    rw [hg, Scheme.stalkClosedPointTo_fromSpecStalk]
    exact (ConcreteCategory.bijective_of_isIso _).1
  have := key _ g hinj
  rwa [hw] at this


open Order Classical KLOS.LeanEvalDefs

theorem ring_ord_equiv {A B : Type*} [CommRing A] [CommRing B] (f : A ≃+* B) (a : A) :
    Ring.ord B (f a) = Ring.ord A a := by
  letI : Algebra A B := f.toRingHom.toAlgebra
  have hs : Function.Surjective (algebraMap A B) := f.surjective
  have e : (A ⧸ Ideal.span {a}) ≃ₗ[A] (B ⧸ Ideal.span {f a}) := by
    let g : A ≃ₐ[A] B := AlgEquiv.ofRingEquiv (f := f) (fun x => rfl)
    exact (Ideal.quotientEquivAlg (Ideal.span {a}) (Ideal.span {f a}) g
      (by rw [Ideal.map_span]; simp [g]; rfl)).toLinearEquiv
  unfold Ring.ord
  rw [← Module.length_eq_of_surjective (S := A) (R := B) (M := B ⧸ Ideal.span {f a}) hs, e.length_eq]

theorem ring_ordFrac_equiv {A B K L : Type*} [CommRing A] [CommRing B] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L]
    [IsNoetherianRing A] [IsNoetherianRing B] [Ring.KrullDimLE 1 A] [Ring.KrullDimLE 1 B]
    [IsDomain A] [IsDomain B] (f : A ≃+* B) (ψ : L →+* K)
    (h : ∀ a, ψ (algebraMap B L (f a)) = algebraMap A K a) (y : L) :
    Ring.ordFrac B y = Ring.ordFrac A (ψ y) := by
  have hord : ∀ a : A, Ring.ordMonoidWithZeroHom B (f a) = Ring.ordMonoidWithZeroHom A a := by
    intro a
    by_cases ha : a ∈ nonZeroDivisors A
    · have hb : f a ∈ nonZeroDivisors B := by
        rw [mem_nonZeroDivisors_iff_ne_zero] at ha ⊢
        simpa using ha
      rw [Ring.ordMonoidWithZeroHom_eq_ord ha, Ring.ordMonoidWithZeroHom_eq_ord hb,
        ring_ord_equiv]
    · have hb : f a ∉ nonZeroDivisors B := by
        intro hb
        apply ha
        rw [mem_nonZeroDivisors_iff_ne_zero] at hb ⊢
        simpa using hb
      rw [Ring.ordMonoidWithZeroHom_eq_zero ha, Ring.ordMonoidWithZeroHom_eq_zero hb]
  have hel : ∀ a : A, Ring.ordFrac B (algebraMap B L (f a)) =
      Ring.ordFrac A (algebraMap A K a) := by
    intro a
    by_cases ha : a = 0
    · simp [ha]
    · have hb : f a ≠ 0 := by simpa using ha
      rw [Ring.ordFrac_eq_ord B hb, Ring.ordFrac_eq_ord A ha, hord]
  obtain ⟨b1, b2, hb2, rfl⟩ := IsFractionRing.div_surjective (A := B) y
  obtain ⟨a1, rfl⟩ := f.surjective b1
  obtain ⟨a2, rfl⟩ := f.surjective b2
  rw [map_div₀, map_div₀, map_div₀, hel, hel, h, h]

theorem exists_ord_of_stalkMap_iso {X' C : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X']
    [IsIntegral C] [IsLocallyNoetherian C] (ι : C ⟶ X') [∀ w, IsIso (ι.stalkMap w)]
    (hc : ∀ w : C, coheight (ι w) = coheight w) {g : C.functionField} (hg : g ≠ 0) :
    ∃ g' : X'.functionField, g' ≠ 0 ∧ ∀ w : C, X'.ord g' (ι w) = C.ord g w := by
  have hξ : genericPoint X' ⤳ ι (genericPoint C) := (genericPoint_spec X').specializes trivial
  let φ : C.functionField ⟶ X'.functionField :=
    inv (ι.stalkMap (genericPoint C)) ≫ X'.presheaf.stalkSpecializes hξ
  refine ⟨φ.hom g, (map_ne_zero_iff _ φ.hom.injective).2 hg, fun w => ?_⟩
  have hw : genericPoint C ⤳ w := (genericPoint_spec C).specializes trivial
  by_cases h1 : coheight w = 1
  · have h1' : coheight (ι w) = 1 := by rw [hc]; exact h1
    rw [Scheme.ord_eq_ordHom_of_coheight_eq_one h1', Scheme.ord_eq_ordHom_of_coheight_eq_one h1]
    haveI : Ring.KrullDimLE 1 (X'.presheaf.stalk (ι w)) := krullDimLE_of_coheight_le h1'.le
    haveI : Ring.KrullDimLE 1 (C.presheaf.stalk w) := krullDimLE_of_coheight_le h1.le
    have key := ring_ordFrac_equiv (A := X'.presheaf.stalk (ι w)) (B := C.presheaf.stalk w)
      (K := X'.functionField) (L := C.functionField)
      (asIso (ι.stalkMap w)).commRingCatIsoToRingEquiv φ.hom ?_ g
    · have e : X'.ordHom (ι w) h1' (φ.hom g) = C.ordHom w h1 g := key.symm
      rw [e]
    · intro a
      have H : ι.stalkMap w ≫ C.presheaf.stalkSpecializes hw ≫ φ =
          X'.presheaf.stalkSpecializes (hξ.trans (ι.base.hom.map_specializes hw)) := by
        have h2 := Scheme.Hom.stalkSpecializes_stalkMap ι (genericPoint C) w hw
        rw [← Category.assoc, ← h2]
        simp only [φ, Category.assoc, IsIso.hom_inv_id_assoc]
        exact (X'.presheaf.stalkSpecializes_comp _ _)
      have := ConcreteCategory.congr_hom H a
      exact this
  · have h1' : coheight (ι w) ≠ 1 := by rw [hc]; exact h1
    simp [h1, h1']

section Comparison

variable {X' Y : Scheme.{u}} [IsIntegral Y] (q : X' ⟶ Y) [IsIntegral X'] [IsLocallyNoetherian X']
  [IsIntegral (q.fiber (genericPoint Y))] [IsLocallyNoetherian (q.fiber (genericPoint Y))]

/-- Every point of `X'` over the generic point `η` of `Y` comes from a point of the generic fibre. -/
theorem exists_fiberι_eq {x : X'} (hx : q x = genericPoint Y) :
    ∃ w : q.fiber (genericPoint Y), q.fiberι (genericPoint Y) w = x := by
  have : x ∈ Set.range (q.fiberι (genericPoint Y)) := by
    rw [Scheme.Hom.range_fiberι]; exact hx
  obtain ⟨w, hw⟩ := this
  exact ⟨w, hw⟩

/-- The generic fibre is a localisation of `X'`: local rings, hence codimensions, agree. -/
theorem coheight_fiberι (w : q.fiber (genericPoint Y)) :
    coheight (q.fiberι (genericPoint Y) w) = coheight w := by
  have := isIso_stalkMap_fiberι_generic q w
  have h := ringKrullDim_eq_of_ringEquiv
    (asIso ((q.fiberι (genericPoint Y)).stalkMap w)).commRingCatIsoToRingEquiv
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight] at h
  exact_mod_cast h

/-- The function fields of `C = q.fiber η` and `X'` are identified compatibly with all orders of
vanishing: a rational function on `C` is a rational function on `X'`, with the same order along every
point of `C`. -/
theorem exists_ord_fiberι_eq {g : (q.fiber (genericPoint Y)).functionField} (hg : g ≠ 0) :
    ∃ g' : X'.functionField, g' ≠ 0 ∧ ∀ w : q.fiber (genericPoint Y),
      X'.ord g' (q.fiberι (genericPoint Y) w) = (q.fiber (genericPoint Y)).ord g w := by
  haveI := isIso_stalkMap_fiberι_generic q
  exact exists_ord_of_stalkMap_iso (q.fiberι (genericPoint Y)) (coheight_fiberι q) hg

end Comparison

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  {m : ℕ} (σ : Fin (m + 1) → Γ(L, ⊤))
  [Stacks.Ample.IsInvertibleModule X L]
  {X' : Scheme.{u}} {p : X' ⟶ X}
  {q : X' ⟶ projectiveSpaceOver m (Spec (.of k))}

theorem kernel_generic_fibre' [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral X']
    [IsLocallyNoetherian X'] (hX : NPVar X k f) (hG : IsGraphClosure σ f X' p q)
    (hB : IsCodimTwo (baseLocus σ)) [IsIntegral (q.fiber (genericPoint _))]
    [IsLocallyNoetherian (q.fiber (genericPoint _))] (D : Div X')
    (hD : IsPrincipal (q.fiber (genericPoint _)) (restrictGeneric q D)) :
    ∃ F : Div X', (∀ i', F i' ≠ 0 → IsExceptional σ p i' ∨ q i'.1 ≠ genericPoint _) ∧
      IsPrincipal X' (D - F) := by
  obtain ⟨g, hg0, hg⟩ := hD
  obtain ⟨g', hg'0, hg'⟩ := exists_ord_fiberι_eq q hg0
  refine ⟨fun i' => D i' - X'.ord g' i'.1, ?_, g', hg'0, fun x => ?_⟩
  · intro i' hF
    right
    intro hq
    apply hF
    obtain ⟨w, hw⟩ := exists_fiberι_eq q hq
    have hc : coheight w = 1 := by rw [← coheight_fiberι q w, hw]; exact i'.2
    have h1 := hg ⟨w, hc⟩
    have h2 : coheight (q.fiberι (genericPoint _) w) = 1 := by rw [hw]; exact i'.2
    simp only [restrictGeneric, dif_pos h2] at h1
    have h3 : (⟨_, h2⟩ : CodimOne X') = i' := Subtype.ext hw
    rw [h3] at h1
    have h4 : X'.ord g' i'.1 = (q.fiber (genericPoint _)).ord g w := by rw [← hw]; exact hg' w
    show D i' - X'.ord g' i'.1 = 0
    omega
  · simp

end KLOS.Ji

end
