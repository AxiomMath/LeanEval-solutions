module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.Zeros

set_option maxSynthPendingDepth 3

/-!
# Generic minimality of true members (book 6.5.1 Fact), degree computation
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.TrueMembers

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

section Members

variable [Algebra k X.functionField]

/-- The member of `algTPencil F` through the vertical divisor `y`. -/
def memberOf (F : IntermediateField k X.functionField) (y : CodimOne X) : Set (CodimOne X) :=
  {y' | IsVertical F y' ∧ pencilRing F y'.1 = pencilRing F y.1 ∧
    connectedComponentIn (pencilFibre F y \ pencilBase F) y'.1 =
      connectedComponentIn (pencilFibre F y \ pencilBase F) y.1}

theorem mem_algTPencil_iff (F : IntermediateField k X.functionField) (D : Set (CodimOne X)) :
    D ∈ algTPencil F ↔ ∃ y, IsVertical F y ∧ D = memberOf F y := Iff.rfl

theorem memberOf_subset_comps (F : IntermediateField k X.functionField) (y : CodimOne X) :
    memberOf F y ⊆ comps F y := fun _ h => ⟨h.1, h.2.1⟩

theorem self_mem_memberOf {F : IntermediateField k X.functionField} {y : CodimOne X}
    (hy : IsVertical F y) : y ∈ memberOf F y := ⟨hy, rfl, rfl⟩

theorem self_mem_comps {F : IntermediateField k X.functionField} {y : CodimOne X}
    (hy : IsVertical F y) : y ∈ comps F y := ⟨hy, rfl⟩

theorem memberOf_eq_singleton {F : IntermediateField k X.functionField} {y : CodimOne X}
    (hy : IsVertical F y) (hc : (comps F y).Subsingleton) : memberOf F y = {y} := by
  ext y'
  constructor
  · intro h
    exact hc (memberOf_subset_comps F y h) (self_mem_comps hy)
  · rintro rfl
    exact self_mem_memberOf hy

theorem comps_eq_singleton {F : IntermediateField k X.functionField} {y : CodimOne X}
    (hy : IsVertical F y) (hc : (comps F y).Subsingleton) : comps F y = {y} := by
  ext y'
  constructor
  · intro h
    exact hc h (self_mem_comps hy)
  · rintro rfl
    exact self_mem_comps hy

end Members

/-- The set of "bad" vertical divisors: reducible fibre or not generically reduced. -/
theorem finite_bad (hX : NPVar X k f) :
    letI := functionFieldAlgebra f
    ∀ {F : IntermediateField k X.functionField}, Algebra.trdeg k F = 1 → IsNonComposite F →
      {y : CodimOne X | IsVertical F y ∧ (¬ (comps F y).Subsingleton ∨ ¬ IsGenReduced F y)}.Finite := by
  letI := functionFieldAlgebra f
  intro F hF hnc
  have h1 : {y : CodimOne X | IsVertical F y ∧ ¬ (comps F y).Subsingleton}.Finite :=
    finite_reducible hX F hF hnc
  have h2 := finite_not_genReduced hX F hF hnc
  refine (h1.union h2).subset fun y hy => ?_
  rcases hy with ⟨hv, h | h⟩
  · exact Or.inl ⟨hv, h⟩
  · exact Or.inr ⟨hv, h⟩

theorem finite_lt (hX : NPVar X k f) (d : ℕ) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) :
    letI := functionFieldAlgebra f
    ∀ {t : X.functionField}, Transcendental k t →
      Algebra.trdeg k (IntermediateField.adjoin k {t}) = 1 →
      IsNonComposite (IntermediateField.adjoin k {t}) →
      {D | D ∈ algTPencil (IntermediateField.adjoin k {t}) ∧
        setDeg (degree k f d L) D < poleDeg k f d L t}.Finite := by
  letI := functionFieldAlgebra f
  intro t ht hF hnc
  have hbad := finite_bad hX hF hnc
  refine (hbad.image (memberOf (IntermediateField.adjoin k {t}))).subset ?_
  rintro D ⟨hD, hlt⟩
  obtain ⟨y, hy, rfl⟩ := (mem_algTPencil_iff _ _).1 hD
  by_contra hno
  have hyn : ¬ (IsVertical (IntermediateField.adjoin k {t}) y ∧
      (¬ (comps (IntermediateField.adjoin k {t}) y).Subsingleton ∨
        ¬ IsGenReduced (IntermediateField.adjoin k {t}) y)) := fun h => hno ⟨y, h, rfl⟩
  push Not at hyn
  obtain ⟨hsub, hgr⟩ := hyn hy
  have hc := comps_eq_singleton hy hsub
  have hM := memberOf_eq_singleton hy hsub
  obtain ⟨m, hm1, hmeq⟩ := setDeg_comps_eq hX d hdX L ht y hy (fun y' hy' => by
    rw [hc] at hy'; rw [Set.mem_singleton_iff.1 hy']; exact hgr)
  rw [hM, ← hc, hmeq] at hlt
  have he := poleDeg_nonneg hX d hdX L hL t
  nlinarith

theorem infinite_eq (hX : NPVar X k f) (d : ℕ) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) :
    letI := functionFieldAlgebra f
    ∀ {t : X.functionField}, Transcendental k t →
      Algebra.trdeg k (IntermediateField.adjoin k {t}) = 1 →
      IsNonComposite (IntermediateField.adjoin k {t}) →
      {D | D ∈ algTPencil (IntermediateField.adjoin k {t}) ∧
        setDeg (degree k f d L) D = poleDeg k f d L t}.Infinite := by
  letI := functionFieldAlgebra f
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  have hconst := algebraMap_mem_range_stalk (f := f)
  intro t ht hF hnc
  haveI : Infinite k := haveI := hX.charZero; Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  have htF : t ∈ IntermediateField.adjoin k {t} := IntermediateField.mem_adjoin_simple_self k t
  choose Y hY using exists_zero hX d hdX L hL ht
  have hne : ∀ a : k, t - algebraMap k X.functionField a ≠ 0 := ne_alg_of_transcendental ht
  have hvert : ∀ a, IsVertical (IntermediateField.adjoin k {t}) (Y a) := fun a => by
    rw [isVertical_iff]
    refine ⟨(t - algebraMap k X.functionField a)⁻¹,
      inv_mem (sub_mem htF (IntermediateField.algebraMap_mem _ a)), inv_ne_zero (hne a), ?_⟩
    show X.ord _ (Y a).1 < 0
    rw [KLOS.ord_inv (hne a)]
    have := hY a
    omega
  have hinj : Function.Injective Y := by
    intro a b hab
    by_contra hne'
    have ha := hY a
    have hb := hY b
    rw [← hab] at hb
    have hv := isOrd_ord hconst (Y a)
    have hdiff : (t - algebraMap k X.functionField b) + -(t - algebraMap k X.functionField a) =
        algebraMap k X.functionField (a - b) := by
      rw [map_sub]; ring
    have hcne : algebraMap k X.functionField (a - b) ≠ 0 := by
      simpa [sub_eq_zero] using hne'
    have h1 := hv.add (hne b) (neg_ne_zero.2 (hne a)) (by rw [hdiff]; exact hcne)
    rw [hdiff, hv.const _ (sub_ne_zero.2 hne')] at h1
    have h2 : (fun g : X.functionField => X.ord g (Y a).1) (-(t - algebraMap k X.functionField a)) =
        X.ord (t - algebraMap k X.functionField a) (Y a).1 := hv.neg (hne a)
    simp only at h2 h1
    rw [h2] at h1
    have := lt_min hb ha
    omega
  have hbad := finite_bad hX hF hnc
  have hA : (Y ⁻¹' {y : CodimOne X | IsVertical (IntermediateField.adjoin k {t}) y ∧
      (¬ (comps (IntermediateField.adjoin k {t}) y).Subsingleton ∨
        ¬ IsGenReduced (IntermediateField.adjoin k {t}) y)})ᶜ.Infinite :=
    (hbad.preimage hinj.injOn).infinite_compl
  have hsingle : ∀ a ∈ (Y ⁻¹' {y : CodimOne X | IsVertical (IntermediateField.adjoin k {t}) y ∧
      (¬ (comps (IntermediateField.adjoin k {t}) y).Subsingleton ∨
        ¬ IsGenReduced (IntermediateField.adjoin k {t}) y)})ᶜ,
      comps (IntermediateField.adjoin k {t}) (Y a) = {Y a} ∧
      IsGenReduced (IntermediateField.adjoin k {t}) (Y a) := by
    intro a ha
    have hnb : ¬ (IsVertical (IntermediateField.adjoin k {t}) (Y a) ∧
      (¬ (comps (IntermediateField.adjoin k {t}) (Y a)).Subsingleton ∨
        ¬ IsGenReduced (IntermediateField.adjoin k {t}) (Y a))) := ha
    push Not at hnb
    obtain ⟨hsub, hgr⟩ := hnb (hvert a)
    exact ⟨comps_eq_singleton (hvert a) hsub, hgr⟩
  have hmem : ∀ a ∈ (Y ⁻¹' {y : CodimOne X | IsVertical (IntermediateField.adjoin k {t}) y ∧
      (¬ (comps (IntermediateField.adjoin k {t}) y).Subsingleton ∨
        ¬ IsGenReduced (IntermediateField.adjoin k {t}) y)})ᶜ,
      memberOf (IntermediateField.adjoin k {t}) (Y a) = {Y a} := fun a ha =>
    memberOf_eq_singleton (hvert a) (by rw [(hsingle a ha).1]; exact Set.subsingleton_singleton)
  refine Set.Infinite.mono ?_ (hA.image (f := fun a => memberOf (IntermediateField.adjoin k {t}) (Y a)) ?_)
  · rintro _ ⟨a, ha, rfl⟩
    refine ⟨(mem_algTPencil_iff _ _).2 ⟨Y a, hvert a, rfl⟩, ?_⟩
    obtain ⟨hc, hgr⟩ := hsingle a ha
    show setDeg _ (memberOf _ (Y a)) = _
    rw [hmem a ha, ← hc]
    rw [setDeg_comps_eq_poly hX d hdX L ht (Y a) (Polynomial.X - Polynomial.C a)
      (Polynomial.irreducible_X_sub_C a) (by simpa using hY a)
      (fun y' hy' => by rw [hc] at hy'; rw [Set.mem_singleton_iff.1 hy']; exact hgr)]
    simp [Polynomial.natDegree_X_sub_C]
  · intro a ha b hb hab
    simp only at hab
    rw [hmem a ha, hmem b hb, Set.singleton_eq_singleton_iff] at hab
    exact hinj hab

/-- `genmin` of the degrees of the members of the linear pencil `k(t)` is `e_t`. -/
theorem pencilGenmin_eq (hX : NPVar X k f) (d : ℕ) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) :
    letI := functionFieldAlgebra f
    ∀ {t : X.functionField}, Transcendental k t →
      Algebra.trdeg k (IntermediateField.adjoin k {t}) = 1 →
      IsNonComposite (IntermediateField.adjoin k {t}) →
      pencilGenmin (degree k f d L) (algTPencil (IntermediateField.adjoin k {t})) =
        (((poleDeg k f d L t : ℤ) : ℝ) : EReal) := by
  letI := functionFieldAlgebra f
  intro t ht hF hnc
  have hfin := finite_lt hX d hdX L hL ht hF hnc
  have hinf := infinite_eq hX d hdX L hL ht hF hnc
  unfold pencilGenmin genmin
  apply le_antisymm
  · apply sSup_le
    intro c hc
    by_contra hlt
    push Not at hlt
    apply hinf
    refine ((hc.image Subtype.val)).subset ?_
    rintro D ⟨hD, hDe⟩
    refine ⟨⟨D, hD⟩, ?_, rfl⟩
    show (((setDeg (degree k f d L) D : ℤ) : ℝ) : EReal) < c
    rw [hDe]; exact hlt
  · apply le_sSup
    show {i : algTPencil (IntermediateField.adjoin k {t}) |
      ((((setDeg (degree k f d L) i : ℤ) : ℝ) : EReal)) < (((poleDeg k f d L t : ℤ) : ℝ) : EReal)}.Finite
    refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
    intro i hi
    refine ⟨i.2, ?_⟩
    have := EReal.coe_lt_coe_iff.1 hi
    exact_mod_cast this

end KLOS.TrueMembers

end
