module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Fibres
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresB.Fg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.Geom.Places
public import StacksFrontier.AlgebraicGeometry.AmpleDimensionOne.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Leaf.ParamCurve.Local
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Leaf.ParamCurve.CurveOfField

set_option maxSynthPendingDepth 3

/-!
# The parameter curve `Γ` of a pencil field and its places (book 6.1.7, 6.1.11)

Generic, reusable API (independent of `TDeg.PencilCurve`).  For `F ⊂ K(X)` with `trdeg_k F = 1`
(`F : PencilField f`, `X` an `NPVar`):

* `Model f F` : a proper regular (normal, integral, dimension one) curve `Γ` over `k` together
  with a `k`-embedding `ι : K(Γ) → K(X)` with image `F`;
* `placeRing M s = ι(𝒪_{Γ,s}) ⊂ K(X)` for `s ∈ Γ`;
* the closed points of `Γ` (`CodimOne Γ`) are exactly the places of `F/k` (valuation subrings);
* the morphism `g : X \ pBase ⟶ Γ`, with `placeRing (g x) = F ∩ 𝒪_{X,x}` for `x ∉ pBase`.

All declarations below are proved (formerly EXTERNAL leaves); docstrings give the plan.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Pencil.ParamCurve

open KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)} [IsProper f]

/-- A model of the pencil field `F`: a proper regular integral curve `Γ/k` with an embedding of its
function field into `K(X)` with image `F`. -/
structure Model (f : X ⟶ Spec (.of k)) (F : PencilField f) where
  Γ : Scheme.{u}
  [isIntegral : IsIntegral Γ]
  [isLocallyNoetherian : IsLocallyNoetherian Γ]
  [isNormal : IsNormal Γ]
  gΓ : Γ ⟶ Spec (.of k)
  [isProper : IsProper gΓ]
  dim_eq : topologicalKrullDim Γ = 1
  ι : @AlgHom k Γ.functionField X.functionField _ _ _ (KLOS.functionFieldAlgebra gΓ)
    (KLOS.functionFieldAlgebra f)
  range_ι : letI := KLOS.functionFieldAlgebra gΓ
    letI := KLOS.functionFieldAlgebra f
    ι.range = F.toSubalgebra

attribute [instance] Model.isIntegral Model.isLocallyNoetherian Model.isNormal Model.isProper

/-- The embedding `K(Γ) → K(X)` as a ring homomorphism. -/
def Model.ιRing {F : PencilField f} (M : Model f F) : M.Γ.functionField →+* X.functionField :=
  @AlgHom.toRingHom k _ _ _ _ _ (KLOS.functionFieldAlgebra M.gΓ) (KLOS.functionFieldAlgebra f) M.ι

instance Model.compactSpace {F : PencilField f} (M : Model f F) : CompactSpace M.Γ :=
  QuasiCompact.compactSpace_of_compactSpace M.gΓ

variable (f)

/-- `ι(𝒪_{Γ,s}) ⊂ K(X)`: the subring of `F` of the point `s` of `Γ`. -/
def placeRing {F : PencilField f} (M : Model f F) (s : M.Γ) : Subring X.functionField :=
  (RingHom.range (algebraMap (M.Γ.presheaf.stalk s) M.Γ.functionField)).map M.ιRing

variable {f}

theorem Model.ιRing_mem {F : PencilField f} (M : Model f F) (b : M.Γ.functionField) :
    M.ιRing b ∈ (letI := KLOS.functionFieldAlgebra f; F.toSubalgebra) := by
  letI := KLOS.functionFieldAlgebra f
  letI := KLOS.functionFieldAlgebra M.gΓ
  have hb : M.ι b ∈ M.ι.range := ⟨b, rfl⟩
  rw [M.range_ι] at hb
  exact hb

theorem Model.ιRing_apply {F : PencilField f} (M : Model f F) (b : M.Γ.functionField) :
    M.ιRing b = (letI := KLOS.functionFieldAlgebra f; letI := KLOS.functionFieldAlgebra M.gΓ;
      M.ι b) := rfl

/-- `K(Γ) ≃+* F`. -/
def Model.ιEquiv {F : PencilField f} (M : Model f F) : M.Γ.functionField ≃+* F :=
  letI := KLOS.functionFieldAlgebra f
  RingEquiv.ofBijective (M.ιRing.codRestrict F M.ιRing_mem)
    ⟨fun a b h => M.ιRing.injective (congrArg Subtype.val h), fun a => by
      letI := KLOS.functionFieldAlgebra M.gΓ
      have ha : (a : X.functionField) ∈ M.ι.range := by rw [M.range_ι]; exact a.2
      obtain ⟨b, hb⟩ := ha
      exact ⟨b, Subtype.ext hb⟩⟩

theorem Model.coe_ιEquiv {F : PencilField f} (M : Model f F) (b : M.Γ.functionField) :
    ((M.ιEquiv b : F) : X.functionField) = M.ιRing b := rfl

theorem Model.ιEquiv_algebraMap {F : PencilField f} (M : Model f F) (c : k) :
    letI := KLOS.functionFieldAlgebra f
    letI := KLOS.functionFieldAlgebra M.gΓ
    M.ιEquiv (algebraMap k M.Γ.functionField c) = algebraMap k F c := by
  letI := KLOS.functionFieldAlgebra f
  letI := KLOS.functionFieldAlgebra M.gΓ
  apply Subtype.ext
  exact M.ι.commutes c

section Model

variable (hX : NPVar X k f) (F : PencilField f) (hF : F.IsPencil f)

include hX hF

/-- The smooth projective model of the finitely generated extension `F/k` of transcendence degree
one (`F` is f.g. by `FibresB.essFiniteType_pencilField`): `Model f F` is nonempty
(`exists_normalProjectiveCurve`, Stacks 0BY1). -/
theorem exists_model : Nonempty (Model f F) := by
  letI := KLOS.functionFieldAlgebra f
  haveI : Algebra.EssFiniteType k F := FibresB.essFiniteType_pencilField hX F hF
  obtain ⟨Γ, p, hc, hproj, hnorm, ⟨e⟩⟩ := exists_normalProjectiveCurve k F inferInstance hF
  haveI := hc
  haveI : IsIntegral Γ := hc.toIsVariety.toIsIntegral
  haveI : IsLocallyNoetherian Γ := LocallyOfFiniteType.isLocallyNoetherian p
  haveI : IsProper p := isProper_of_isProjectiveMorphism p hproj
  have hA : KLOS.functionFieldAlgebra p = AlgebraicGeometry.functionFieldAlgebra k p := rfl
  haveI := hnorm
  letI := KLOS.functionFieldAlgebra p
  let e' : Γ.functionField ≃ₐ[k] F := e
  refine ⟨⟨Γ, p, hc.topologicalKrullDim_eq_one, F.val.comp e'.toAlgHom, ?_⟩⟩
  ext x
  constructor
  · rintro ⟨b, rfl⟩
    exact (e' b).2
  · intro hx
    exact ⟨e'.symm ⟨x, hx⟩, by simp⟩

variable {F}
variable (M : Model f F)

/-- The place of a closed point: `ι 𝒪_{Γ,t}` is `V.map` for a place `V` of `F/k` (a DVR of `F`
containing `k`, `≠ F`). -/
theorem place_of_closed (t : CodimOne M.Γ) :
    letI := KLOS.functionFieldAlgebra f
    ∃ V : ValuationSubring F, Rat.IsPlace F V ∧
        V.toSubring.map (algebraMap F X.functionField) = placeRing f M t.1 := by
  letI := KLOS.functionFieldAlgebra f
  letI := KLOS.functionFieldAlgebra M.gΓ
  haveI := isDVR_stalk_of_coheight_one t.2
  let W : ValuationSubring M.Γ.functionField :=
    Stacks.BombieriStepanov.stalkValuationSubring t.1
  let V : ValuationSubring F := W.comap (M.ιEquiv.symm : F →+* M.Γ.functionField)
  have hV : ∀ a : F, a ∈ V ↔
      M.ιEquiv.symm a ∈ RingHom.range (algebraMap (M.Γ.presheaf.stalk t.1) M.Γ.functionField) :=
    fun a => Iff.rfl
  refine ⟨V, ⟨?_, ?_⟩, ?_⟩
  · intro h
    apply range_stalk_ne_top t
    rw [eq_top_iff]
    intro g _
    have : M.ιEquiv g ∈ V := by rw [h]; trivial
    have := (hV _).1 this
    simpa using this
  · rintro _ ⟨c, rfl⟩
    show M.ιEquiv.symm (algebraMap k F c) ∈ W
    have : M.ιEquiv.symm (algebraMap k F c) = algebraMap k M.Γ.functionField c := by
      rw [RingEquiv.symm_apply_eq]
      exact (M.ιEquiv_algebraMap c).symm
    rw [this]
    exact algebraMap_mem_range M.gΓ t.1 c
  · ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨b, hb⟩ := (hV a).1 ha
      refine ⟨algebraMap _ _ b, ⟨b, rfl⟩, ?_⟩
      rw [hb]
      exact congrArg Subtype.val (M.ιEquiv.apply_symm_apply a)
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
      refine ⟨M.ιEquiv (algebraMap _ _ b), ?_, rfl⟩
      exact (hV _).2 (by rw [RingEquiv.symm_apply_apply]; exact ⟨b, rfl⟩)

/-- Every place of `F/k` is the local ring of a closed point of `Γ` (valuative criterion for
the proper curve `Γ`, `Local.exists_closed_of_valuationSubring`). -/
theorem closed_of_place :
    letI := KLOS.functionFieldAlgebra f
    ∀ V : ValuationSubring F, Rat.IsPlace F V →
      ∃ t : CodimOne M.Γ, V.toSubring.map (algebraMap F X.functionField) = placeRing f M t.1 := by
  letI := KLOS.functionFieldAlgebra f
  letI := KLOS.functionFieldAlgebra M.gΓ
  intro V hV
  let W : ValuationSubring M.Γ.functionField := V.comap (M.ιEquiv : _ →+* F)
  have hW : ∀ g, g ∈ W ↔ M.ιEquiv g ∈ V := fun g => Iff.rfl
  have hk : ∀ c : k, (fieldToStalk M.gΓ (genericPoint M.Γ)).hom c ∈ W := by
    intro c
    rw [hW]
    have : (fieldToStalk M.gΓ (genericPoint M.Γ)).hom c = algebraMap k M.Γ.functionField c := rfl
    rw [this, M.ιEquiv_algebraMap c]
    exact hV.2 ⟨c, rfl⟩
  have hne : W ≠ ⊤ := by
    intro h
    apply hV.1
    rw [eq_top_iff]
    intro a _
    have : M.ιEquiv.symm a ∈ W := by rw [h]; trivial
    simpa [hW] using this
  obtain ⟨P, hP⟩ := exists_closed_of_valuationSubring M.gΓ M.dim_eq W hk hne
  refine ⟨P, ?_⟩
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hy : M.ιEquiv.symm a ∈ W := by rw [hW]; simpa using ha
    refine ⟨M.ιEquiv.symm a, (hP _).1 hy, ?_⟩
    exact congrArg Subtype.val (M.ιEquiv.apply_symm_apply a)
  · rintro ⟨y, hy, rfl⟩
    exact ⟨M.ιEquiv y, (hW y).1 ((hP y).2 hy), rfl⟩

include hX hF in
/-- The generic point of `Γ` has local ring `F`. -/
theorem placeRing_generic :
    placeRing f M (genericPoint M.Γ) =
      (letI := KLOS.functionFieldAlgebra f; F.toSubalgebra.toSubring) := by
  letI := KLOS.functionFieldAlgebra f
  letI := KLOS.functionFieldAlgebra M.gΓ
  have h1 : ∀ s : M.Γ, s = genericPoint M.Γ →
      RingHom.range (algebraMap (M.Γ.presheaf.stalk s) M.Γ.functionField) = ⊤ := by
    rintro s rfl
    rw [eq_top_iff]
    intro a _
    refine ⟨a, ?_⟩
    first
    | rfl
    | (simp [Scheme.functionField]; done)
    | (show (M.Γ.presheaf.stalkSpecializes _).hom a = a; simp; done)
    | (exact (Algebra.algebraMap_self_apply a) )
    | (simp [Algebra.algebraMap_eq_smul_one]; done)
  unfold placeRing
  rw [h1 _ rfl]
  ext a
  have := M.range_ι
  constructor
  · rintro ⟨b, -, rfl⟩
    have hb : M.ι b ∈ M.ι.range := ⟨b, rfl⟩
    rw [this] at hb
    exact hb
  · intro ha
    have ha' : a ∈ M.ι.range := by rw [this]; exact ha
    obtain ⟨b, hb⟩ := ha'
    exact ⟨b, trivial, hb⟩

include hX hF in
/-- A closed point's ring is a proper subring of `F`. -/
theorem placeRing_closed_ne (t : CodimOne M.Γ) :
    placeRing f M t.1 ≠ (letI := KLOS.functionFieldAlgebra f; F.toSubalgebra.toSubring) := by
  letI := KLOS.functionFieldAlgebra f
  obtain ⟨V, hV, hVt⟩ := place_of_closed hX hF M t
  intro h
  rw [← hVt] at h
  apply hV.1
  rw [eq_top_iff]
  intro a _
  have ha : algebraMap F X.functionField a ∈ V.toSubring.map (algebraMap F X.functionField) := by
    rw [h]; exact a.2
  obtain ⟨b, hb, hba⟩ := ha
  have : b = a := (algebraMap F X.functionField).injective hba
  exact this ▸ hb

include hX hF in
theorem coheight_eq_one_of_ne_generic {s : M.Γ} (hs : s ≠ genericPoint M.Γ) :
    Order.coheight s = 1 := by
  have hup : (Order.coheight s : WithBot ℕ∞) ≤ 1 :=
    calc (Order.coheight s : WithBot ℕ∞) ≤ Order.krullDim M.Γ := by
          letI := specializationOrder M.Γ
          exact Order.coheight_le_krullDim s
      _ = topologicalKrullDim M.Γ :=
          Stacks.AlgebraicGeometry.AmpleDimensionOne.krullDim_eq_topologicalKrullDim M.Γ
      _ ≤ 1 := M.dim_eq.le
  have hlow : (1 : ℕ∞) ≤ Order.coheight s := by
    letI := specializationOrder M.Γ
    simpa [show genericPoint M.Γ = (⊤ : M.Γ) from rfl, Order.coheight_top] using
      Order.coheight_add_one_le (lt_of_le_of_ne le_top hs)
  exact le_antisymm (by exact_mod_cast hup) hlow

include hX hF in
/-- For a closed point `t`, the points `s` with `ι𝒪_{Γ,s} ⊆ ι𝒪_{Γ,t}` are only `t` (`s` generic:
`F ⊄ 𝒪_t`; `s` closed: places are pairwise incomparable (`Rat.place_le_place`), and distinct
closed points of the separated `Γ` have distinct local rings (`Local.eq_of_range_eq`)). -/
theorem eq_of_placeRing_le {s : M.Γ} {t : CodimOne M.Γ}
    (h : placeRing f M s ≤ placeRing f M t.1) : s = t.1 := by
  letI := KLOS.functionFieldAlgebra f
  letI := KLOS.functionFieldAlgebra M.gΓ
  by_cases hs : s = genericPoint M.Γ
  · exfalso
    refine placeRing_closed_ne hX hF M t (le_antisymm ?_ ?_)
    · intro x hx
      obtain ⟨y, -, rfl⟩ := hx
      exact M.ιRing_mem y
    · rw [← placeRing_generic hX hF M, ← hs]; exact h
  · have hs1 : Order.coheight s = 1 := coheight_eq_one_of_ne_generic hX hF M hs
    let s' : CodimOne M.Γ := ⟨s, hs1⟩
    obtain ⟨Vs, hVs, hVsm⟩ := place_of_closed hX hF M s'
    obtain ⟨Vt, hVt, hVtm⟩ := place_of_closed hX hF M t
    have hle : Vs.toSubring ≤ Vt.toSubring := by
      intro a ha
      have h1 : algebraMap F X.functionField a ∈ placeRing f M s := by
        rw [← hVsm]; exact ⟨a, ha, rfl⟩
      have h2 := h h1
      rw [← hVtm] at h2
      obtain ⟨b, hb, hba⟩ := h2
      have : b = a := (algebraMap F X.functionField).injective hba
      exact this ▸ hb
    have heq : Vs = Vt := Rat.place_le_place F hF hVs hVt hle
    have hring : placeRing f M s = placeRing f M t.1 := by
      rw [← hVsm, ← hVtm, heq]
    have hrange : RingHom.range (algebraMap (M.Γ.presheaf.stalk s) M.Γ.functionField) =
        RingHom.range (algebraMap (M.Γ.presheaf.stalk t.1) M.Γ.functionField) :=
      by
        ext x
        have hx := SetLike.ext_iff.1 hring (M.ιRing x)
        constructor
        · intro h
          obtain ⟨y, hy, hyx⟩ := hx.1 ⟨x, h, rfl⟩
          exact (M.ιRing.injective hyx) ▸ hy
        · intro h
          obtain ⟨y, hy, hyx⟩ := hx.2 ⟨x, h, rfl⟩
          exact (M.ιRing.injective hyx) ▸ hy
    exact congrArg Subtype.val (eq_of_range_eq M.gΓ (s := s') (t := t) hrange)

include hX hF in
theorem placeRing_injective : Function.Injective (placeRing f M) := by
  letI := KLOS.functionFieldAlgebra f
  have hg := placeRing_generic hX hF M
  intro s s' h
  by_cases hs : s = genericPoint M.Γ <;> by_cases hs' : s' = genericPoint M.Γ
  · rw [hs, hs']
  · exfalso
    refine placeRing_closed_ne hX hF M ⟨s', coheight_eq_one_of_ne_generic hX hF M hs'⟩ ?_
    rw [← h, hs]; exact hg
  · exfalso
    refine placeRing_closed_ne hX hF M ⟨s, coheight_eq_one_of_ne_generic hX hF M hs⟩ ?_
    rw [h, hs']; exact hg
  · exact eq_of_placeRing_le hX hF M (t := ⟨s', coheight_eq_one_of_ne_generic hX hF M hs'⟩) h.le

end Model

end KLOS.Pencil.ParamCurve

end
