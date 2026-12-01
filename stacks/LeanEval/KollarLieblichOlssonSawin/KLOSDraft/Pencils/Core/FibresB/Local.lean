module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue
public import StacksFrontier.AlgebraicGeometry.Properties.NormalCodimensionOne

set_option maxSynthPendingDepth 3

/-!
# Local rings of a normal integral scheme as subrings of `K(X)` and places of a pencil field

For `y` of codimension one, `F ∩ 𝒪_{X,y}` is a valuation subring `pVal F hy` of `F`
(`pVal`), because `𝒪_{X,y}` is a discrete valuation ring of `K(X)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.FibresB

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
  {k : Type u} [Field k] [Algebra k X.functionField]

/-- `𝒪_{X,x}` as a subring of `K(X)`. -/
abbrev locRing (x : X) : Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

theorem mem_locRing_iff_zero_le_ord {y : X} (hy : coheight y = 1) {a : X.functionField}
    (ha : a ≠ 0) : a ∈ locRing y ↔ 0 ≤ X.ord a y :=
  Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hy ha

theorem mem_or_inv_mem_locRing {y : X} (hy : coheight y = 1) (a : X.functionField) :
    a ∈ locRing y ∨ a⁻¹ ∈ locRing y := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact Or.inl (zero_mem _)
  rw [mem_locRing_iff_zero_le_ord hy ha, mem_locRing_iff_zero_le_ord hy (inv_ne_zero ha),
    ord_inv ha]
  omega

/-- `F ∩ 𝒪_{X,y}` as a valuation subring of `F`, `y` of codimension one. -/
def pVal (F : IntermediateField k X.functionField) {y : X} (hy : coheight y = 1) :
    ValuationSubring F where
  toSubring := (locRing y).comap (algebraMap F X.functionField)
  mem_or_inv_mem' a := by
    rcases mem_or_inv_mem_locRing hy (a : X.functionField) with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      show (algebraMap F X.functionField a⁻¹) ∈ locRing y
      simpa using h

theorem mem_pVal_iff (F : IntermediateField k X.functionField) {y : X} (hy : coheight y = 1)
    (a : F) : a ∈ pVal F hy ↔ (a : X.functionField) ∈ locRing y :=
  Iff.rfl

theorem mem_pencilRing_iff (F : IntermediateField k X.functionField) (x : X)
    (a : X.functionField) :
    a ∈ pencilRing F x ↔ ∃ b : F, (b : X.functionField) = a ∧ (b : X.functionField) ∈ locRing x := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨a, h1⟩, rfl, h2⟩
  · rintro ⟨b, rfl, h⟩
    exact ⟨b.2, h⟩

theorem pencilRing_eq_iff (F : IntermediateField k X.functionField) {y y' : X}
    (hy : coheight y = 1) (hy' : coheight y' = 1) :
    pencilRing F y' = pencilRing F y ↔ pVal F hy' = pVal F hy := by
  constructor
  · intro h
    ext a
    have this := (SetLike.ext_iff.mp h) (a : X.functionField)
    simp only [mem_pencilRing_iff] at this
    show a ∈ pVal F hy' ↔ a ∈ pVal F hy
    rw [mem_pVal_iff, mem_pVal_iff]
    constructor
    · intro ha
      obtain ⟨b, hb, hb'⟩ := this.1 ⟨a, rfl, ha⟩
      have : b = a := Subtype.ext hb
      exact this ▸ hb'
    · intro ha
      obtain ⟨b, hb, hb'⟩ := this.2 ⟨a, rfl, ha⟩
      have : b = a := Subtype.ext hb
      exact this ▸ hb'
  · intro h
    ext a
    simp only [mem_pencilRing_iff]
    constructor
    · rintro ⟨b, rfl, hb⟩
      refine ⟨b, rfl, ?_⟩
      have : b ∈ pVal F hy' := hb
      rw [h] at this
      exact this
    · rintro ⟨b, rfl, hb⟩
      refine ⟨b, rfl, ?_⟩
      have : b ∈ pVal F hy := hb
      rw [← h] at this
      exact this

theorem isVertical_iff (F : IntermediateField k X.functionField) {y : X} (hy : coheight y = 1) :
    IsVertical F ⟨y, hy⟩ ↔ pVal F hy ≠ ⊤ := by
  unfold IsVertical
  constructor
  · intro h htop
    apply h
    ext a
    constructor
    · exact fun h => h.1
    · intro ha
      have : (⟨a, ha⟩ : F) ∈ pVal F hy := by rw [htop]; trivial
      exact ⟨ha, this⟩
  · intro h h'
    apply h
    rw [eq_top_iff]
    intro a _
    have : (a : X.functionField) ∈ pencilRing F y := by rw [h']; exact a.2
    exact this.2

end KLOS.FibresB

end
