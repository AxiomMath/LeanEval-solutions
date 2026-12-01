module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.PencilDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.Geom.PlacesAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.Geom.PlacesRR
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.AbhyankarProof.FinGen
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.FunctionField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.Geom.VerticalGeom

set_option maxSynthPendingDepth 3

/-!
# Places of the parameter curve and vertical prime divisors (black boxes)

For `F ⊂ K(X)` of transcendence degree one over `k` (the function field of the parameter curve `C`
of a pencil), a *place* of `F/k` is a proper valuation subring `V ⊂ F` containing `k`, i.e. a closed
point of the smooth projective model of `C`. The three facts below are standard and are used as
black boxes by `isGeomRational_of_smoothBasePoint`:

* `exists_vertical_of_place`: every place is `F ∩ 𝒪_{X,y}` for a vertical prime divisor `y`
  (properness of `X`, Zariski; see P-core `N-V` nodes in `Pencils/Core/Fibres.lean`);
* `exists_place_ne`: a function field of transcendence degree one has at least two places;
* `place_le_place`: places are pairwise incomparable (valuation rings of rank one).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Rat

variable {X : Scheme.{u}} [IsIntegral X] {k : Type u} [Field k] [Algebra k X.functionField]

/-- A place of `F/k`: a proper valuation subring of `F` containing `k`. -/
def IsPlace (F : IntermediateField k X.functionField) (V : ValuationSubring F) : Prop :=
  V ≠ ⊤ ∧ (algebraMap k F).range ≤ V.toSubring

/-- **A function field of transcendence degree one has at least two places.** -/
theorem exists_place_ne (F : IntermediateField k X.functionField) (h1 : Algebra.trdeg k F = 1)
    (V : ValuationSubring F) (hV : IsPlace F V) :
    ∃ V' : ValuationSubring F, IsPlace F V' ∧ V' ≠ V := by
  obtain ⟨V', h0, hk, hne⟩ := exists_ne V hV.1 fun a => hV.2 ⟨a, rfl⟩
  exact ⟨V', ⟨h0, by rintro _ ⟨a, rfl⟩; exact hk a⟩, hne⟩

/-- **Places are pairwise incomparable.** -/
theorem place_le_place (F : IntermediateField k X.functionField) (h1 : Algebra.trdeg k F = 1)
    {V V' : ValuationSubring F} (hV : IsPlace F V) (hV' : IsPlace F V')
    (h : V.toSubring ≤ V'.toSubring) : V = V' :=
  eq_of_le h1 V V' hV'.1 (fun a => hV.2 ⟨a, rfl⟩) h

section Vertical

variable {f : X ⟶ Spec (.of k)}

/-- **Every place has a vertical prime divisor over it.**

*Corrected statement*: it is false without properness (on `𝔸¹_k` with `F = k(t)` the place at `∞`
has no vertical divisor), so it needs `NPVar X k f` and the `k`-structure `functionFieldAlgebra f`.
Proof (using `exists_single_pole` (Riemann–Roch, `PlacesRR.lean`),
`exists_pole_codimOne` (Hartogs) and `isValuationRing_stalk` (both in `VerticalGeom.lean`)): take `g ∈ F` nonconstant with its only
pole at `V`; on the normal proper `X` it has a pole along some prime divisor `y`; `F ∩ 𝒪_{X,y}` is a
place in which `g` is not integral, hence equals `V`. -/
theorem exists_vertical_of_place [IsLocallyNoetherian X] [IsProper f] (hX : NPVar X k f) :
    letI := functionFieldAlgebra f
    ∀ F : IntermediateField k X.functionField, Algebra.trdeg k F = 1 →
      ∀ V : ValuationSubring F, IsPlace F V →
        ∃ y : CodimOne X, IsVertical F y ∧
          pencilRing F y.1 = V.toSubring.map (algebraMap F X.functionField) := by
  letI := functionFieldAlgebra f
  intro F h1 V hV
  have hK : (⊤ : IntermediateField k X.functionField).FG := by
    haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
    haveI : Algebra.EssFiniteType k X.functionField := KLOS.Neron.essFiniteType_functionField f
    exact KLOS.Abh.fg_fractionField_of_essFiniteType (k := k) (R := X.functionField)
      (K := X.functionField)
  obtain ⟨g, hgt, hg⟩ := exists_single_pole (KLOS.Abh.fg_intermediateField hK F) h1 V hV.1 (fun a => hV.2 ⟨a, rfl⟩)
  have hgK : Transcendental k (g : X.functionField) := fun hal =>
    hgt ((isAlgebraic_algebraMap_iff (algebraMap F X.functionField).injective).1 hal)
  obtain ⟨y, hy⟩ := exists_pole_codimOne hX (g : X.functionField) hgK
  let S : Subring F := (RingHom.range (algebraMap (X.presheaf.stalk y.1) X.functionField)).comap
    (algebraMap F X.functionField)
  let Vy : ValuationSubring F :=
    { toSubring := S
      mem_or_inv_mem' := fun a => by
        by_cases ha : a = 0
        · left; rw [ha]; exact S.zero_mem
        · have ha' : (a : X.functionField) ≠ 0 := by simpa using ha
          rcases isValuationRing_stalk hX y _ ha' with h | h
          · exact Or.inl h
          · exact Or.inr (by simpa [S] using h) }
  have hVy_k : ∀ c : k, algebraMap k F c ∈ Vy := fun c => by
    show algebraMap F X.functionField (algebraMap k F c) ∈
      RingHom.range (algebraMap (X.presheaf.stalk y.1) X.functionField)
    rw [← IsScalarTower.algebraMap_apply]
    exact algebraMap_mem_stalk hX y.1 c
  have hVy_ne : Vy ≠ ⊤ := fun h => hy (by
    have hg' : g ∈ Vy := by rw [h]; trivial
    exact hg')
  have hVV : Vy = V := by
    by_contra hne
    exact hy (hg Vy hVy_ne hVy_k hne)
  subst hVV
  refine ⟨y, fun h => hy ?_, ?_⟩
  · have : (g : X.functionField) ∈ F.toSubalgebra.toSubring := g.2
    rw [← h] at this
    exact this.2
  · ext x
    constructor
    · rintro ⟨hxF, hxr⟩
      exact ⟨⟨x, hxF⟩, hxr, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.2, ha⟩

end Vertical

end KLOS.Rat

end
