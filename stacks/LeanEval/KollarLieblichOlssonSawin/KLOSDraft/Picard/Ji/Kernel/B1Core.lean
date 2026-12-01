module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Kernel.B1Basic

set_option maxSynthPendingDepth 3

/-!
# Ji, (b1): the core comparison along a fibre
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits KLOS.Lsim.CiR

universe u

namespace KLOS.Ji.B1

section ZSide

variable {X Z : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
  [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] (ι : Z ⟶ X) [IsClosedImmersion ι]

/-- If `D|_Z = div h` and `f` is a local equation of `D` at `ι z`, then `h` divided by the pull-back
of `f` is a unit at `z`. -/
theorem exists_unit_div_pullback (D : Div X) {h : Z.functionField} (h0 : h ≠ 0)
    (hh : ∀ z' : CodimOne Z, Z.ord h z'.1 = restrictDiv ι D z') (z : Z)
    {gf : X.presheaf.stalk (ι (genericPoint Z))} (hgf : IsUnit gf)
    (hf : ∀ c : CodimOne X, ι z ∈ closure {c.1} → X.ord (stalkToFunctionField _ gf) c.1 = D c) :
    ∃ a : Z.presheaf.stalk z, IsUnit a ∧
      stalkToFunctionField z a = h / ((ι.stalkMap (genericPoint Z)).hom gf) := by
  have hG0 : ((ι.stalkMap (genericPoint Z)).hom gf : Z.functionField) ≠ 0 := img_ne_zero ι hgf
  refine exists_unit_stalk_of_ord_eq_zero z (div_ne_zero h0 hG0) fun c hc => ?_
  have hloc : IsLocEq ι D c.1 gf := ⟨hgf, fun y₀ hy₀ => hf y₀ ?_⟩
  · rw [div_eq_mul_inv, Scheme.ord_mul h0 (inv_ne_zero hG0), KLOS.ord_inv hG0, hh c,
      restrictDiv_eq ι D c hloc]
    change vz ι c.1 gf + -vz ι c.1 gf = 0
    ring
  · have hcz : ι z ∈ closure {ι c.1} := by
      have := (specializes_iff_mem_closure.2 hc).map ι.continuous
      exact specializes_iff_mem_closure.1 this
    exact closure_minimal (Set.singleton_subset_iff.2 hy₀) isClosed_closure hcz

end ZSide

section Transport

/-- Equal morphisms induce the same stalk maps on elements with the same function-field image. -/
theorem stalkMap_eq_of_stf_eq {A B : Scheme.{u}} [IsIntegral B] [IsIntegral A] {f f' : A ⟶ B}
    (hf : f = f') (x : A) {a : B.presheaf.stalk (f x)} {a' : B.presheaf.stalk (f' x)}
    (h : stalkToFunctionField _ a = stalkToFunctionField _ a') :
    (f.stalkMap x).hom a = (f'.stalkMap x).hom a' := by
  subst hf
  have : a = a' := stf_injective _ h
  rw [this]

end Transport

section Main

variable {X X' C Z : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
  [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
  [IsIntegral C] [IsLocallyNoetherian C] [IsNormal C]
  [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z]
  (p : X' ⟶ X) (U : X.Opens) [Nonempty U] [IsIso (p ∣_ U)]

theorem exists_lift_principal_restrict
    (hB : ∀ x : X, x ∉ U → 2 ≤ coheight x) (hreg : ∀ x : X, x ∉ U → KLOS.IsRegPt x)
    (ιC : C ⟶ X') [IsClosedImmersion ιC] (hCreg : ∀ c : C, KLOS.IsRegPt (p (ιC c)))
    (ι : Z ⟶ X) [IsClosedImmersion ι] (g : C ⟶ Z) (hg : g ≫ ι = ιC ≫ p)
    (D : Div X) (hDfin : D.IsFin) (hξ : ι (genericPoint Z) ∉ D.supp)
    (hD : IsPrincipal Z (restrictDiv ι D)) :
    ∃ D' : Div X', IsPrincipal X (pushDiv p D' - D) ∧ D'.IsFin ∧
      ιC (genericPoint C) ∉ D'.supp ∧ IsPrincipal C (restrictDiv ιC D') := by
  have hpt : ∀ c : C, ι (g c) = p (ιC c) := fun c => by
    simpa [Scheme.Hom.comp_apply] using congrArg (fun f : C ⟶ X => f.base c) hg
  set ξ := genericPoint C with hξdef
  have hregy : KLOS.IsRegPt (ι (g ξ)) := by rw [hpt]; exact hCreg ξ
  obtain ⟨f0, hf00, hf0⟩ := isCartierAt_of_isRegPt hDfin hregy
  set D1 : Div X := D - divisorOf f0 with hD1def
  have hdivfin : {x : CodimOne X | divisorOf f0 x ≠ 0}.Finite :=
    IsPrincipal.finite_support ⟨f0, hf00, fun x => rfl⟩
  have hD1fin : D1.IsFin := by
    refine (hDfin.union hdivfin).subset fun x hx => ?_
    by_contra hcon
    simp only [Set.mem_union, Function.mem_support, Set.mem_setOf_eq, not_or, not_not] at hcon hx
    exact hx (by simp only [hD1def, Pi.sub_apply, hcon.1, hcon.2, sub_zero])
  have hD1y : ∀ c : CodimOne X, ι (g ξ) ∈ closure {c.1} → D1 c = 0 := by
    intro c hc
    show D c - X.ord f0 c.1 = 0
    rw [hf0 c hc]; ring
  refine ⟨liftDiv p U hreg hD1fin, ?_, isFin_liftDiv p U hreg hD1fin,
    not_mem_supp_liftDiv p U hreg hD1fin (ιC ξ) (fun c hc => hD1y c (by rw [hpt]; exact hc)), ?_⟩
  · rw [pushDiv_liftDiv p U hreg hD1fin hB]
    have : D1 - D = -divisorOf f0 := by
      funext x; simp only [hD1def, Pi.sub_apply, Pi.neg_apply]; ring
    rw [this]
    exact IsPrincipal.neg ⟨f0, hf00, fun x => rfl⟩
  · obtain ⟨h, h0, hh⟩ := hD
    obtain ⟨gf0, hgf0u, hgf0⟩ := exists_unit_of_orders ι D hξ (g ξ) f0 hf00 hf0
    obtain ⟨a₀, ha₀u, ha₀⟩ := exists_unit_div_pullback ι D h0 hh (g ξ) hgf0u
      (by rw [hgf0]; exact hf0)
    refine ⟨(g.stalkMap ξ).hom a₀, (ha₀u.map _).ne_zero, fun w => ?_⟩
    obtain ⟨FX, hFX0, hFX⟩ := isCartierAt_of_isRegPt hD1fin (hCreg w.1)
    have hz : ι (g w.1) = p (ιC w.1) := hpt w.1
    have hFXD : ∀ c : CodimOne X, ι (g w.1) ∈ closure {c.1} → X.ord (FX * f0) c.1 = D c := by
      intro c hc
      rw [hz] at hc
      rw [Scheme.ord_mul hFX0 hf00, hFX c hc]
      show D c - X.ord f0 c.1 + X.ord f0 c.1 = D c
      ring
    obtain ⟨gw, hgwu, hgw⟩ := exists_unit_of_orders ι D hξ (g w.1) (FX * f0)
      (mul_ne_zero hFX0 hf00) hFXD
    obtain ⟨a, hau, ha⟩ := exists_unit_div_pullback ι D h0 hh (g w.1) hgwu
      (by rw [hgw]; exact hFXD)
    have hsp : g ξ ⤳ g w.1 := (genericPoint_specializes w.1).map g.continuous
    have hFXy : ∀ c : CodimOne X, ι (g ξ) ∈ closure {c.1} → X.ord FX c.1 = 0 := by
      intro c hc
      have hsp' : ι (g ξ) ⤳ ι (g w.1) := hsp.map ι.continuous
      have hx : p (ιC w.1) ∈ closure {c.1} := by
        rw [← hz]
        exact closure_minimal (Set.singleton_subset_iff.2 hc) isClosed_closure
          (specializes_iff_mem_closure.1 hsp')
      rw [hFX c hx]; exact hD1y c hc
    obtain ⟨gFy, hgFyu, hgFy⟩ := exists_unit_stalk_of_ord_eq_zero (Y := X) (ι (g ξ)) hFX0 hFXy
    obtain ⟨gFy', hgFyu', hgFy'⟩ := exists_unit_stalk_of_ord_eq_zero (Y := X) (p (ιC ξ)) hFX0
      (fun c hc => hFXy c (by rw [hpt]; exact hc))
    -- the local equation on `X'`
    have hg'u : IsUnit ((p.stalkMap (ιC ξ)).hom gFy') := hgFyu'.map _
    have hloc : IsLocEq ιC (liftDiv p U hreg hD1fin) w.1 ((p.stalkMap (ιC ξ)).hom gFy') := by
      refine ⟨hg'u, fun c' hc' => ?_⟩
      rw [stf_stalkMap_eq_fieldEquiv p U (ιC ξ) gFy', hgFy']
      exact ord_fieldEquiv_liftDiv p U hreg hD1fin (ιC w.1) hFX0 hFX c' hc'
    rw [restrictDiv_eq ιC _ w hloc]
    set a' := (Z.presheaf.stalkSpecializes hsp).hom a with ha'def
    have ha'u : IsUnit a' := hau.map _
    have ha'stf : stalkToFunctionField (g ξ) a' = stalkToFunctionField (g w.1) a :=
      stf_specializes hsp a
    set Q := (ι.stalkMap (g ξ)).hom gFy with hQdef
    have hQu : IsUnit Q := hgFyu.map _
    -- `a₀ = a' * Q`
    have hQ : a₀ = a' * Q := by
      apply stf_injective (g ξ)
      set sp := (X.presheaf.stalkSpecializes (ξ_specializes ι (g ξ))).hom gFy with hspdef
      have hspstf : stalkToFunctionField (ι (genericPoint Z)) sp = FX := by
        rw [hspdef, stf_specializes, hgFy]
      have hgweq : gw = sp * gf0 := by
        apply stf_injective (ι (genericPoint Z))
        rw [hgw, map_mul, hspstf, hgf0]
      have hspu : IsUnit sp := hgFyu.map _
      have hPne : ((ι.stalkMap (genericPoint Z)).hom sp : Z.functionField) ≠ 0 := img_ne_zero ι hspu
      have hG0 : ((ι.stalkMap (genericPoint Z)).hom gf0 : Z.functionField) ≠ 0 := img_ne_zero ι hgf0u
      have hQstf : stalkToFunctionField (g ξ) Q = (ι.stalkMap (genericPoint Z)).hom sp := by
        rw [hspdef, img_spec ι (g ξ) gFy]; rfl
      rw [map_mul, ha₀, ha'stf, ha, hQstf, hgweq, map_mul]
      field_simp
    have hg'ne : ∀ {b : Z.presheaf.stalk (g ξ)}, IsUnit b → (g.stalkMap ξ).hom b ≠ 0 :=
      fun hb => (hb.map _).ne_zero
    -- orders
    have hord1 : C.ord ((g.stalkMap ξ).hom a') w.1 = 0 := by
      have hnat := congrArg (fun m : Z.presheaf.stalk (g w.1) ⟶ C.presheaf.stalk ξ => m a)
        (Scheme.Hom.stalkSpecializes_stalkMap g ξ w.1 (genericPoint_specializes w.1))
      simp only [CommRingCat.comp_apply] at hnat
      have hunit : IsUnit ((g.stalkMap w.1).hom a) := hau.map _
      have : (g.stalkMap ξ).hom a' = stalkToFunctionField w.1 ((g.stalkMap w.1).hom a) := hnat
      rw [this]
      exact (ord_stalk_eq_zero_iff w.2 hunit.ne_zero).2 hunit
    have hQC : (g.stalkMap ξ).hom Q = (ιC.stalkMap ξ).hom ((p.stalkMap (ιC ξ)).hom gFy') := by
      have h1 : (g.stalkMap ξ).hom Q = ((g ≫ ι).stalkMap ξ).hom gFy := by
        rw [Scheme.Hom.stalkMap_comp]; rfl
      have h2 : ((ιC ≫ p).stalkMap ξ).hom gFy' = (ιC.stalkMap ξ).hom ((p.stalkMap (ιC ξ)).hom gFy') := by
        rw [Scheme.Hom.stalkMap_comp]; rfl
      rw [h1, ← h2]
      exact stalkMap_eq_of_stf_eq hg ξ (hgFy.trans hgFy'.symm)
    rw [hQ, map_mul, Scheme.ord_mul (hg'ne ha'u) (hg'ne hQu), hord1, zero_add, hQC]
    rfl

end Main

end KLOS.Ji.B1

end
