module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Leaf.ParamCurve.Divisor
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Leaf.ParamCurve.Morphism
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Leaf.ParamCurve.ODIso

set_option maxSynthPendingDepth 3

/-!
# `exists_pencilCurve` from the generic `ParamCurve` API

`exists_pencilCurve_proof` has the exact statement of `TDeg.Leaves.exists_pencilCurve` and is
deduced from the leaves of `Leaf/ParamCurve/{Model,Map,Divisor}.lean` (namespace
`KLOS.Pencil.ParamCurve`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.P648.TDeg.Leaf

open KLOS KLOS.Pencil.ParamCurve

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)} [IsProper f]

theorem exists_pencilCurve_proof (hX : NPVar X k f) (F : PencilField f) (hF : F.IsPencil f) :
    Nonempty (PencilCurve f F) := by
  obtain ⟨M⟩ := exists_model hX F hF
  obtain ⟨g, hg⟩ := exists_morphism_off_base M hX hF
  obtain ⟨hg1, hg2, hg3⟩ := hg
  obtain ⟨y1, y2, hv1, hv2, hne⟩ := exists_two_places hX F hF
  obtain ⟨t0, _⟩ := exists_closed_of_vertical hX hF M hv1
  let pl : CodimOne X → CodimOne M.Γ := fun y =>
    if h : pVertical f F y then Classical.choose (exists_closed_of_vertical hX hF M h) else t0
  have hpl : ∀ y, (h : pVertical f F y) → placeRing f M (pl y).1 = pRing f F y.1 := fun y h => by
    simp only [pl, dif_pos h]
    exact Classical.choose_spec (exists_closed_of_vertical hX hF M h)
  have hinj : ∀ s t : CodimOne M.Γ, placeRing f M s.1 = placeRing f M t.1 → s = t := fun s t h =>
    Subtype.ext (placeRing_injective hX hF M h)
  have hle : ∀ (x : X) (y : CodimOne X) (h : pVertical f F y) (s : M.Γ),
      placeRing f M s = pRing f F x → (pRing f F x ≤ pRing f F y.1 ↔ s = (pl y).1) := by
    intro x y h s hs
    rw [← hs, ← hpl y h]
    exact ⟨fun hh => eq_of_placeRing_le hX hF M (t := pl y) hh, fun e => e ▸ le_rfl⟩
  have hlift : ∀ (c : X) (_ : Disjoint (closure {c}) (pBase f F)),
      ∃ j : curveSch c ⟶ (Uopen hX F hF).toScheme, j ≫ (Uopen hX F hF).ι = curveι c := by
    intro c hcB
    haveI : IsOpenImmersion (Uopen hX F hF).ι := inferInstance
    refine ⟨IsOpenImmersion.lift (Uopen hX F hF).ι (curveι c) ?_, IsOpenImmersion.lift_fac _ _ _⟩
    rw [Scheme.Opens.range_ι, Scheme.IdealSheafData.range_subschemeι,
      Stacks.Chow.coe_support_integralComponentAt]
    intro x hx
    exact Set.disjoint_left.1 hcB hx
  choose jj hjj using hlift
  refine ⟨⟨M.Γ, M.gΓ, M.dim_eq, pl, ?_, ?_, fun c _ hcB => jj c hcB ≫ g, ?_, ?_, ?_⟩⟩
  · intro y y' hy hy'
    rw [← hpl y hy, ← hpl y' hy']
    exact ⟨fun h => by rw [h], fun h => hinj _ _ h⟩
  · intro t
    obtain ⟨y, hy, hyt⟩ := exists_vertical_of_closed hX hF M t
    exact ⟨y, hy, hinj _ _ ((hpl y hy).trans hyt.symm)⟩
  · intro c hc hcB
    rw [Category.assoc, hg1, ← Category.assoc, hjj]
  · intro c hc hcB y hy z
    have h1 : (curveι c).base z = (Uopen hX F hF).ι ((jj c hcB).base z) := by
      rw [← hjj c hcB]; rfl
    show pRing f F ((curveι c).base z) ≤ pRing f F y.1 ↔ _
    rw [h1]
    exact hle _ y hy _ (hg2 _)
  · intro c hc hcB y hy m hloc
    have hΓ := isLocPrincipal_single M.dim_eq (pl y) m
    obtain ⟨e⟩ := OD_pullback_iso hX hF M g ⟨hg1, hg2, hg3⟩ hy (pl y) (hpl y hy) m hloc hΓ
    refine ⟨hΓ, ⟨?_⟩⟩
    exact ((Scheme.Modules.pullbackCongr (hjj c hcB).symm).app _) ≪≫
      ((Scheme.Modules.pullbackComp (jj c hcB) (Uopen hX F hF).ι).app _).symm ≪≫
      (Scheme.Modules.pullback (jj c hcB)).mapIso e ≪≫
      ((Scheme.Modules.pullbackComp (jj c hcB) g).app _)

end KLOS.P648.TDeg.Leaf

end
