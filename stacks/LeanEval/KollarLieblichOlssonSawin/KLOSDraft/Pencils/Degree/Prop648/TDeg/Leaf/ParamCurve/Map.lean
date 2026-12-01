module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Leaf.ParamCurve.Model

set_option maxSynthPendingDepth 3

/-!
# The rational map `X ⇢ Γ` is a morphism on `X \ pBase`, and the places over closed points
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Pencil.ParamCurve

open KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)} [IsProper f]

section

variable (hX : NPVar X k f) (F : PencilField f) (hF : F.IsPencil f)

include hX hF in
/-- The base locus is closed (it is an intersection of the closed fibres). -/
theorem isClosed_pBase : IsClosed (pBase f F) := by
  unfold pBase pencilBase
  refine isClosed_biInter fun y hy => ?_
  change IsClosed (pFibre f F y)
  rw [pFibre_eq_iUnion hX F hF hy]
  exact (finite_pComponents hX F hF hy).isClosed_biUnion fun _ _ => isClosed_closure

/-- The open set `X \ B` on which `X ⇢ Γ` is a morphism. -/
def Uopen : X.Opens := ⟨(pBase f F)ᶜ, (isClosed_pBase hX F hF).isOpen_compl⟩

variable {F}
variable (M : Model f F)

include hX hF in
/-- **(rational map defined off `B`, pointwise form).**  For `x ∉ B`, `F ∩ 𝒪_{X,x}` is `ι 𝒪_{Γ,s}`
for a (unique) point `s` of `Γ` (generic point if `F ⊂ 𝒪_{X,x}`; otherwise `F ∩ 𝒪_{X,x}` is a
valuation ring `≠ F` of `F` (`FibresA.val_of_transcendental`), hence a place, hence
`closed_of_place`). -/
theorem exists_placeRing_eq {x : X} (hx : x ∉ pBase f F) :
    ∃ s : M.Γ, placeRing f M s = pRing f F x := by
  letI := KLOS.functionFieldAlgebra f
  have hnA : ¬ Alg f F x := fun h => hx ((mem_pBase_iff hX F hF x).2 h)
  rcases (notAlg_iff hX F hF x).1 hnA with h | ⟨z, hz, hzO, hzi⟩
  · refine ⟨genericPoint M.Γ, ?_⟩
    rw [placeRing_generic hX hF M]
    ext a
    exact ⟨fun ha => ⟨ha, h a ha⟩, fun ha => ha.1⟩
  · obtain ⟨r, hrF, hrt⟩ : ∃ r ∈ pRing f F x, Transcendental k r := by
      by_contra hcon
      push Not at hcon
      exact hnA fun r hr => by
        by_contra hr'
        exact hcon r hr hr'
    have hval := val_of_transcendental hX F hF hrF hrt
    let S : Subring F := (Pencils.Ox X x).comap (algebraMap F X.functionField)
    let Vx : ValuationSubring F :=
      { toSubring := S
        mem_or_inv_mem' := fun a => by
          rcases hval a a.2 with h | h
          · exact Or.inl h
          · exact Or.inr (by simpa [S] using h) }
    have hk : ∀ c : k, algebraMap k F c ∈ Vx := fun c =>
      Pencils.functionFieldAlgebra_mem_Ox f x c
    have hne : Vx ≠ ⊤ := fun h => hzO (by
      have : (⟨z, hz⟩ : F) ∈ Vx := by rw [h]; trivial
      exact this)
    have hV : Rat.IsPlace F Vx := ⟨hne, by rintro _ ⟨c, rfl⟩; exact hk c⟩
    obtain ⟨t, ht⟩ := closed_of_place hX hF M Vx hV
    refine ⟨t.1, ht.symm.trans ?_⟩
    ext a
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b.2, hb⟩
    · rintro ⟨haF, hao⟩
      exact ⟨⟨a, haF⟩, hao, rfl⟩

include hX hF in
/-- `g : X \ B ⟶ Γ` is a morphism extending `X ⇢ Γ`: over `k`, with `ι 𝒪_{Γ,g x} = F ∩ 𝒪_{X,x}`, and
for every `x ∈ U` the stalk map is the inclusion `ι` of local rings:
there is a ring map `ρ : 𝒪_{Γ,g x} → 𝒪_{X,x}` over `ι` (an equality of maps to `K(X)`) with
`Spec 𝒪_{X,x} → U → Γ` equal to `Spec ρ` followed by `Spec 𝒪_{Γ,g x} → Γ`. -/
def IsExtension (g : (Uopen hX F hF).toScheme ⟶ M.Γ) : Prop :=
  g ≫ M.gΓ = (Uopen hX F hF).ι ≫ f ∧
  (∀ x : (Uopen hX F hF).toScheme, placeRing f M (g x) = pRing f F ((Uopen hX F hF).ι x)) ∧
  ∀ w : (Uopen hX F hF).toScheme,
    ∃ ρ : M.Γ.presheaf.stalk (g w) ⟶ X.presheaf.stalk ((Uopen hX F hF).ι w),
      (∀ a, algebraMap (X.presheaf.stalk ((Uopen hX F hF).ι w)) X.functionField (ρ.hom a) =
        M.ιRing (algebraMap (M.Γ.presheaf.stalk (g w)) M.Γ.functionField a)) ∧
      ∀ hx : (Uopen hX F hF).ι w ∈ Uopen hX F hF,
        (Uopen hX F hF).fromSpecStalkOfMem ((Uopen hX F hF).ι w) hx ≫ g =
          Spec.map ρ ≫ M.Γ.fromSpecStalk (g w)

include hX hF in
/-- A vertical prime divisor defines a place of `F/k`: `F ∩ 𝒪_{X,y}`. -/
theorem place_of_vertical {y : CodimOne X} (hy : pVertical f F y) :
    letI := KLOS.functionFieldAlgebra f
    ∃ V : ValuationSubring F, Rat.IsPlace F V ∧
      V.toSubring.map (algebraMap F X.functionField) = pRing f F y.1 := by
  letI := KLOS.functionFieldAlgebra f
  let S : Subring F := (RingHom.range (algebraMap (X.presheaf.stalk y.1) X.functionField)).comap
    (algebraMap F X.functionField)
  let Vy : ValuationSubring F :=
    { toSubring := S
      mem_or_inv_mem' := fun a => by
        by_cases ha : a = 0
        · left; rw [ha]; exact S.zero_mem
        · have ha' : (a : X.functionField) ≠ 0 := by simpa using ha
          rcases Rat.isValuationRing_stalk hX y _ ha' with h | h
          · exact Or.inl h
          · exact Or.inr (by simpa [S] using h) }
  have hk : ∀ c : k, algebraMap k F c ∈ Vy := fun c => by
    show algebraMap F X.functionField (algebraMap k F c) ∈
      RingHom.range (algebraMap (X.presheaf.stalk y.1) X.functionField)
    rw [← IsScalarTower.algebraMap_apply]
    exact Rat.algebraMap_mem_stalk hX y.1 c
  have hne : Vy ≠ ⊤ := fun h => hy (by
    apply le_antisymm inf_le_left
    intro a ha
    have : (⟨a, ha⟩ : F) ∈ Vy := by rw [h]; trivial
    exact ⟨ha, this⟩)
  refine ⟨Vy, ⟨hne, by rintro _ ⟨c, rfl⟩; exact hk c⟩, ?_⟩
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.2, ha⟩
  · rintro ⟨hxF, hxr⟩
    exact ⟨⟨x, hxF⟩, hxr, rfl⟩

include hX hF in
/-- The place `pl y` below a vertical prime divisor `y`. -/
theorem exists_closed_of_vertical {y : CodimOne X} (hy : pVertical f F y) :
    ∃ t : CodimOne M.Γ, placeRing f M t.1 = pRing f F y.1 := by
  letI := KLOS.functionFieldAlgebra f
  obtain ⟨V, hV, hVy⟩ := place_of_vertical hX hF hy
  obtain ⟨t, ht⟩ := closed_of_place hX hF M V hV
  exact ⟨t, ht.symm.trans hVy⟩

include hX hF in
/-- Every closed point of `Γ` lies below a vertical prime divisor (book 6.1.11; from
`Rat.exists_vertical_of_place`, properness of `X`). -/
theorem exists_vertical_of_closed (t : CodimOne M.Γ) :
    ∃ y : CodimOne X, pVertical f F y ∧ placeRing f M t.1 = pRing f F y.1 := by
  letI := KLOS.functionFieldAlgebra f
  obtain ⟨V, hV, hVt⟩ := place_of_closed hX hF M t
  obtain ⟨y, hy, hyV⟩ := Rat.exists_vertical_of_place hX F hF V hV
  exact ⟨y, hy, hVt.symm.trans hyV.symm⟩

end

end KLOS.Pencil.ParamCurve

end
