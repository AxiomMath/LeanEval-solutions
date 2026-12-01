module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Graph
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.GraphCl
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelCart
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.CiRestrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines

set_option maxSynthPendingDepth 3

/-!
# Ji, (b1): local algebra for the lift of a divisor to the graph closure
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Ji.B1

section Normal

variable {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]

/-- (N) On a normal scheme, a rational function of order `0` at every codimension-one point
generalizing `x` is the image of a unit of the local ring at `x`. -/
theorem exists_unit_stalk_of_ord_eq_zero (x : Y) {f : Y.functionField} (hf : f ≠ 0)
    (h : ∀ c : CodimOne Y, x ∈ closure {c.1} → Y.ord f c.1 = 0) :
    ∃ r : Y.presheaf.stalk x, IsUnit r ∧ stalkToFunctionField x r = f := by
  have hmem : ∀ z : Y.functionField, z ≠ 0 → (∀ c : CodimOne Y, x ∈ closure {c.1} → 0 ≤ Y.ord z c.1) →
      z ∈ (algebraMap (Y.presheaf.stalk x) Y.functionField).range := by
    intro z hz H
    refine Scheme.mem_range_algebraMap_stalk_of_forall_coheight_eq_one _ fun y hy hyx => ?_
    exact (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hy hz).2
      (H ⟨y, hy⟩ (specializes_iff_mem_closure.1 hyx))
  obtain ⟨g1, hg1⟩ := hmem f hf fun c hc => (h c hc).ge
  obtain ⟨g2, hg2⟩ := hmem f⁻¹ (inv_ne_zero hf) fun c hc => by
    rw [KLOS.ord_inv hf, h c hc]; simp
  have hmul : g1 * g2 = 1 := by
    apply (IsFractionRing.injective (Y.presheaf.stalk x) Y.functionField)
    rw [map_mul, map_one]
    change algebraMap _ _ g1 * algebraMap _ _ g2 = 1
    rw [hg1, hg2, mul_inv_cancel₀ hf]
  exact ⟨g1, ⟨⟨g1, g2, hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩, hg1⟩

end Normal

theorem stf_stalkMap_dominant {A B : Scheme.{u}} [IsIntegral A] [IsIntegral B] (f : A ⟶ B)
    [IsDominant f] (x : A) (a : B.presheaf.stalk (f x)) :
    stalkToFunctionField x (f.stalkMap x a) =
      dominantFunctionFieldMap f (stalkToFunctionField (f x) a) := by
  have hη : f.base (genericPoint A) = genericPoint B :=
    ((tfae_isDominant_of_isIntegral f).out 1 2).mp (inferInstance : IsDominant f)
  have hgen := genericPoint_specializes x
  have hgenX : genericPoint B ⤳ f.base x := by
    rw [← hη]; exact hgen.map f.continuous
  have hfieldMap (b : B.presheaf.stalk (genericPoint B)) :
      dominantFunctionFieldMap f b =
        (f.stalkMap (genericPoint A)).hom
          ((eqToHom (congrArg B.presheaf.stalk hη.symm)).hom b) := by
    show (hη ▸ f.stalkMap (genericPoint A)).hom b = _
    rw [Stacks.Chow.stalkMap_cast_target f (genericPoint A) hη,
      Stacks.Chow.eqToHom_stalkCongr B.presheaf hη.symm,
      Stacks.Chow.stalkCongr_inv_hom B.presheaf hη]
    rfl
  show (A.presheaf.stalkSpecializes hgen).hom ((f.stalkMap x).hom a) =
    dominantFunctionFieldMap f ((B.presheaf.stalkSpecializes hgenX).hom a)
  have hmap := f.base.hom.map_specializes hgen
  have hstalkHom :
      B.presheaf.stalkSpecializes hgenX ≫ eqToHom (congrArg B.presheaf.stalk hη.symm) =
        B.presheaf.stalkSpecializes hmap := by
    rw [Stacks.Chow.eqToHom_stalkCongr B.presheaf hη.symm, TopCat.Presheaf.stalkCongr_inv,
      TopCat.Presheaf.stalkSpecializes_comp B.presheaf (Inseparable.of_eq hη).le hgenX]
  have hc := congrArg (fun g : B.presheaf.stalk (f.base x) ⟶ A.presheaf.stalk (genericPoint A) ↦
    g a) (Scheme.Hom.stalkSpecializes_stalkMap f (genericPoint A) x hgen)
  rw [hfieldMap]
  have := congrArg (fun g ↦ g a) hstalkHom
  simp only at this
  rw [show (eqToHom (congrArg B.presheaf.stalk hη.symm)).hom ((B.presheaf.stalkSpecializes hgenX).hom a)
    = (B.presheaf.stalkSpecializes hmap).hom a from this]
  simpa only [CommRingCat.comp_apply] using hc.symm

section Lift

variable {X X' : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral X']
  [IsLocallyNoetherian X'] (p : X' ⟶ X) (U : X.Opens) [Nonempty U] [IsIso (p ∣_ U)]

include U in
theorem isDominant_of_isIso_restrict : IsDominant p := by
  have h : (p ⁻¹ᵁ U).ι ≫ p = (p ∣_ U) ≫ U.ι := (morphismRestrict_ι p U).symm
  have h1 : IsDominant ((p ∣_ U) ≫ U.ι) := inferInstance
  rw [← h] at h1
  refine ⟨?_⟩
  have := h1.denseRange
  rw [Scheme.Hom.comp_base] at this
  exact DenseRange.of_comp (f := p.base) (g := (p ⁻¹ᵁ U).ι.base) this

theorem fieldEquiv_eq_dominantFunctionFieldMap [IsDominant p] (g : X.functionField) :
    GraphCl.fieldEquiv p U g = dominantFunctionFieldMap p g := by
  have h : (p ⁻¹ᵁ U).ι ≫ p = (p ∣_ U) ≫ U.ι := (morphismRestrict_ι p U).symm
  have h1 := Stacks.Chow.dominantFunctionFieldMap_comp (p ⁻¹ᵁ U).ι p
  have h2 := Stacks.Chow.dominantFunctionFieldMap_comp (p ∣_ U) U.ι
  have h3 : dominantFunctionFieldMap ((p ⁻¹ᵁ U).ι ≫ p) =
      dominantFunctionFieldMap ((p ∣_ U) ≫ U.ι) := by
    congr 1 <;> simp [h]
  have key : Stacks.Chow.functionFieldEquiv_openImmersion (p ⁻¹ᵁ U).ι (GraphCl.fieldEquiv p U g) =
      Stacks.Chow.functionFieldEquiv_openImmersion (p ⁻¹ᵁ U).ι (dominantFunctionFieldMap p g) := by
    have e : Stacks.Chow.functionFieldEquiv_openImmersion (p ⁻¹ᵁ U).ι (GraphCl.fieldEquiv p U g) =
        Stacks.Chow.functionFieldEquiv_openImmersion (p ∣_ U)
          (Stacks.Chow.functionFieldEquiv_openImmersion U.ι g) := by
      simp [GraphCl.fieldEquiv]
    rw [e]
    change dominantFunctionFieldMap (p ∣_ U) (dominantFunctionFieldMap U.ι g) = dominantFunctionFieldMap (p ⁻¹ᵁ U).ι (dominantFunctionFieldMap p g)
    exact (congrArg (fun φ => φ g) (h1.symm.trans (h3.trans h2))).symm
  exact (Stacks.Chow.functionFieldEquiv_openImmersion (p ⁻¹ᵁ U).ι).injective key

/-- (K2) The identification `K(X) ≅ K(X')` of `GraphCl.fieldEquiv` is compatible with the stalk
maps of `p`. -/
theorem stf_stalkMap_eq_fieldEquiv (x' : X') (a : X.presheaf.stalk (p x')) :
    stalkToFunctionField x' ((p.stalkMap x').hom a) =
      GraphCl.fieldEquiv p U (stalkToFunctionField (p x') a) := by
  haveI := isDominant_of_isIso_restrict p U
  rw [fieldEquiv_eq_dominantFunctionFieldMap]
  exact stf_stalkMap_dominant p x' a

theorem coheight_eq_one_of_mem (i' : CodimOne X') (h : p i'.1 ∈ U) : coheight (p i'.1) = 1 := by
  rw [GraphCl.coheight_eq p U _ h]; exact i'.2

variable [IsNormal X] (hreg : ∀ x : X, x ∉ U → KLOS.IsRegPt x)

/-- The lift of a finite divisor `D₁` of `X` to `X'`: the pull-back on `p ⁻¹ U`, and on the
exceptional prime divisors the order of a local equation of `D₁` at the (regular) image point. -/
def liftDiv {D₁ : Div X} (hfin : D₁.IsFin) : Div X' := fun i' =>
  if h : p i'.1 ∈ U then D₁ ⟨p i'.1, coheight_eq_one_of_mem p U i' h⟩ else
    X'.ord (GraphCl.fieldEquiv p U
      (Classical.choose (isCartierAt_of_isRegPt hfin (hreg _ h)))) i'.1

variable {D₁ : Div X} (hfin : D₁.IsFin)

theorem liftDiv_of_mem (i' : CodimOne X') (h : p i'.1 ∈ U) :
    liftDiv p U hreg hfin i' = D₁ ⟨p i'.1, coheight_eq_one_of_mem p U i' h⟩ := by
  simp only [liftDiv, dif_pos h]

variable [IsNormal X']

/-- Local equations of `D₁` at a point `x'` of `X'` transport to local equations of the lift. -/
theorem ord_fieldEquiv_liftDiv (x' : X') {F : X.functionField} (hF0 : F ≠ 0)
    (hF : ∀ c : CodimOne X, p x' ∈ closure {c.1} → X.ord F c.1 = D₁ c)
    (i' : CodimOne X') (hi : x' ∈ closure {i'.1}) :
    X'.ord (GraphCl.fieldEquiv p U F) i'.1 = liftDiv p U hreg hfin i' := by
  have hsp : p i'.1 ⤳ p x' := (specializes_iff_mem_closure.2 hi).map p.continuous
  have hcl : p x' ∈ closure {p i'.1} := specializes_iff_mem_closure.1 hsp
  by_cases h : p i'.1 ∈ U
  · rw [liftDiv_of_mem p U hreg hfin i' h, GraphCl.ord_fieldEquiv p U F i'.1 h]
    exact hF ⟨p i'.1, coheight_eq_one_of_mem p U i' h⟩ hcl
  · have hdef : liftDiv p U hreg hfin i' = X'.ord (GraphCl.fieldEquiv p U
        (Classical.choose (isCartierAt_of_isRegPt hfin (hreg _ h)))) i'.1 := by
      simp only [liftDiv, dif_neg h]
    obtain ⟨hF₀0, hF₀⟩ := Classical.choose_spec (isCartierAt_of_isRegPt hfin (hreg _ h))
    set F₀ := Classical.choose (isCartierAt_of_isRegPt hfin (hreg _ h)) with hF₀def
    have hR0 : F / F₀ ≠ 0 := div_ne_zero hF0 hF₀0
    have hRord : ∀ c : CodimOne X, p i'.1 ∈ closure {c.1} → X.ord (F / F₀) c.1 = 0 := by
      intro c hc
      have hc' : p x' ∈ closure {c.1} :=
        closure_minimal (Set.singleton_subset_iff.2 hc) isClosed_closure hcl
      rw [div_eq_mul_inv, Scheme.ord_mul hF0 (inv_ne_zero hF₀0), KLOS.ord_inv hF₀0, hF c hc',
        hF₀ c hc]
      ring
    obtain ⟨r, hr, hrF⟩ := exists_unit_stalk_of_ord_eq_zero (Y := X) (p i'.1) hR0 hRord
    have hK2 := stf_stalkMap_eq_fieldEquiv p U i'.1 r
    rw [hrF] at hK2
    have hu : IsUnit ((p.stalkMap i'.1).hom r) := hr.map _
    have h0 : X'.ord (GraphCl.fieldEquiv p U (F / F₀)) i'.1 = 0 := by
      rw [← hK2]
      exact (KLOS.Lsim.CiR.ord_stalk_eq_zero_iff i'.2 hu.ne_zero).2 hu
    have hFeq : GraphCl.fieldEquiv p U F =
        GraphCl.fieldEquiv p U (F / F₀) * GraphCl.fieldEquiv p U F₀ := by
      rw [← map_mul, div_mul_cancel₀ _ hF₀0]
    rw [hdef, hFeq, Scheme.ord_mul (GraphCl.fieldEquiv_ne_zero p U hR0)
      (GraphCl.fieldEquiv_ne_zero p U hF₀0), h0, zero_add]

/-- The lift pushes forward to `D₁`. -/
theorem pushDiv_liftDiv (hB : ∀ x : X, x ∉ U → 2 ≤ coheight x) :
    pushDiv p (liftDiv p U hreg hfin) = D₁ := by
  funext i
  have hiU : i.1 ∈ U := by
    by_contra h
    have := hB i.1 h
    rw [i.2] at this
    exact absurd this (by decide)
  obtain ⟨x', hx'⟩ := GraphCl.exists_preimage p U i.1 hiU
  have hc : coheight x' = 1 := by
    rw [← GraphCl.coheight_eq p U x' (by rw [hx']; exact hiU), hx']; exact i.2
  have h : ∃ i'' : CodimOne X', p i''.1 = i.1 := ⟨⟨x', hc⟩, hx'⟩
  unfold pushDiv
  rw [dif_pos h]
  have hp : p h.choose.1 ∈ U := by rw [h.choose_spec]; exact hiU
  rw [liftDiv_of_mem p U hreg hfin _ hp]
  congr 1
  exact Subtype.ext h.choose_spec

theorem coheight_eq_zero_of_specializes_ne {Y : Scheme.{u}} {g i : Y} (h : g ⤳ i) (hne : g ≠ i)
    (hi : coheight i = 1) : coheight g = 0 := by
  have hlt : i < g := lt_of_le_not_ge h (fun h' => hne (Specializes.antisymm h h').eq)
  have h1 : coheight g ≤ coheight i := Order.coheight_anti hlt.le
  rw [hi] at h1
  have h2 := Order.coheight_strictAnti hlt (lt_of_le_of_lt h1 (by simp))
  rw [hi] at h2
  exact ENat.lt_one_iff_eq_zero.mp h2

theorem eq_genericPoint_of_coheight_eq_zero {Y : Scheme.{u}} [IsIntegral Y] {g : Y}
    (hg : coheight g = 0) : g = genericPoint Y := by
  by_contra h
  have hle : g ≤ genericPoint Y := genericPoint_specializes g
  have hlt : g < genericPoint Y := lt_of_le_not_ge hle fun h' =>
    h (Specializes.antisymm (genericPoint_specializes g) h').eq.symm
  have h1 : coheight (genericPoint Y) ≤ coheight g := Order.coheight_anti hle
  have h2 := Order.coheight_strictAnti hlt (lt_of_le_of_lt h1 (by rw [hg]; simp))
  rw [hg] at h2
  exact absurd h2 (by simp)

theorem genericPoint_mem_preimage : genericPoint X' ∈ p ⁻¹ᵁ U := by
  have hne : Nonempty (p ⁻¹ᵁ U : X'.Opens) := GraphCl.nonempty_preimage p U
  exact (genericPoint_spec X').mem_open_set_iff (p ⁻¹ᵁ U).isOpen |>.2
    (by simpa using hne)

/-- There are finitely many exceptional prime divisors. -/
theorem finite_exceptional [CompactSpace X'] : {i' : CodimOne X' | p i'.1 ∉ U}.Finite := by
  haveI : IsNoetherian X' := { }
  obtain ⟨T, hTS, hTc⟩ := exists_finset_generic_cover (X := X') ((p ⁻¹' (U : Set X))ᶜ)
    (by
      have : IsOpen (p ⁻¹' (U : Set X)) := U.isOpen.preimage p.continuous
      exact this.isClosed_compl)
  refine (T.finite_toSet.preimage (f := fun i' : CodimOne X' => i'.1) Subtype.val_injective.injOn).subset ?_
  intro i' hi'
  obtain ⟨η, hηT, hη⟩ := hTc i'.1 hi'
  by_cases heq : η = i'.1
  · show i'.1 ∈ T
    rw [← heq]; exact hηT
  · exfalso
    have h0 := coheight_eq_zero_of_specializes_ne hη heq i'.2
    have hηgen : η = genericPoint X' := eq_genericPoint_of_coheight_eq_zero h0
    have := hTS η hηT
    rw [hηgen] at this
    exact this (genericPoint_mem_preimage p U)

theorem isFin_liftDiv [CompactSpace X'] : (liftDiv p U hreg hfin).IsFin := by
  have hex := finite_exceptional p U
  have hD1 : (Subtype.val '' Function.support D₁ : Set X).Finite := hfin.image _
  have hA : {i' : CodimOne X' | p i'.1 ∈ U ∧
      p i'.1 ∈ Subtype.val '' Function.support D₁}.Finite :=
    Set.Finite.of_injOn (f := fun i' : CodimOne X' => p i'.1)
      (t := Subtype.val '' Function.support D₁) (fun i' hi' => hi'.2)
      (fun a ha b hb hab => Subtype.ext (GraphCl.injOn p U a.1 b.1 ha.1 hb.1 hab)) hD1
  refine (hex.union hA).subset fun i' hi' => ?_
  by_cases h : p i'.1 ∈ U
  · right
    refine ⟨h, ?_⟩
    rw [Function.mem_support, liftDiv_of_mem p U hreg hfin i' h] at hi'
    exact ⟨_, hi', rfl⟩
  · left; exact h

/-- The lift misses a point `x'` over a point `p x'` that `D₁` misses. -/
theorem not_mem_supp_liftDiv (x' : X')
    (hy : ∀ c : CodimOne X, p x' ∈ closure {c.1} → D₁ c = 0) :
    x' ∉ (liftDiv p U hreg hfin).supp := by
  intro hmem
  obtain ⟨i', hne, hcl⟩ := (KLOS.Lsim.CiR.mem_supp_iff _ _).1 hmem
  have := ord_fieldEquiv_liftDiv p U hreg hfin x' (F := 1) one_ne_zero
    (fun c hc => by rw [KLOS.ord_one]; exact (hy c hc).symm) i' hcl
  rw [map_one, KLOS.ord_one] at this
  exact hne this.symm

end Lift

end KLOS.Ji.B1

end
