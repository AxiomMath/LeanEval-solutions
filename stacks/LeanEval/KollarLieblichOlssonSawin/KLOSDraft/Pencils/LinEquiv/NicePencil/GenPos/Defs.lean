module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.PencilDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.ZariskiBasic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Vanishing
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.ConstField

set_option maxSynthPendingDepth 3

/-!
# General position of the Bertini pencil: definitions and the algebraic reduction

`open_genpos` (`NicePencil/Open.lean`) says that for general `(s,t) ∈ V × V` the pencil `k(t/s)`
is in general position for a prime divisor `Y = closure {y}` (book 6.4.5).  We split the two
clauses of `InGeneralPosition`:

* clause 1 (`y` lies in no member of the t-pencil) is equivalent to `y` not being *vertical*, and
  follows from `NonVertAt E y s t`: `s` does not vanish along `Y` and the residue of `t/s` along
  `Y` is transcendental over `k` (`not_isVertical_of_nonVertAt`, proved here);
* clause 2 (`closure {y} ∩ Z(s) ∩ Z(t)` has codimension `≥ 2` in `closure {y}`) is the predicate
  `CodimTwoAt` below.

This file does not import `Open.lean` (which imports the final assembly), hence `IsVan` repeats
`IsVanSub`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.NicePencil.GenPos

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  [Algebra k X.functionField]

/-- Same as `NicePencil.IsVanSub`: `V` is the space of sections of `𝒪(E)` vanishing at `x₀`. -/
def IsVan (k : Type u) [Field k] [Algebra k X.functionField] (E : Div X) (x₀ : X)
    (V : Submodule k X.functionField) : Prop :=
  ∀ g : X.functionField, g ∈ V ↔ g ∈ L k E ∧ (g = 0 ∨ x₀ ∈ (divisorOf g + E).supp)

/-- `s` does not vanish along `y` (as a section of `𝒪(E)`) and the residue of `t/s` at `y` is
transcendental over `k`: every nonzero polynomial in `t/s` is a nonzero unit at `y`. -/
def NonVertAt (E : Div X) (y : CodimOne X) (s t : X.functionField) : Prop :=
  s ≠ 0 ∧ divisorOf s y + E y = 0 ∧
    ∀ P : Polynomial k, P ≠ 0 → Polynomial.aeval (t / s) P ≠ 0 ∧
      X.ord (Polynomial.aeval (t / s) P) y.1 = 0

/-- Clause 2 of `InGeneralPosition` for `z` and the base locus `B`. -/
def CodimTwoAt (B : Set X) (z : X) : Prop :=
  ∀ b ∈ closure ({z} : Set X) ∩ B, ∃ w : X, z ⤳ w ∧ w ⤳ b ∧ w ≠ z ∧ w ≠ b

/-- If `y` is not vertical it lies in no member of the t-pencil. -/
theorem not_mem_tSupp_of_not_isVertical (F : IntermediateField k X.functionField)
    (y : CodimOne X) (hy : ¬ IsVertical F y) : ∀ D ∈ algTPencil F, y.1 ∉ tSupp D := by
  rintro D ⟨y₀, hy₀, rfl⟩ hmem
  obtain ⟨y', hy'D, hy'⟩ := Set.mem_iUnion₂.1 hmem
  have hV : IsVertical F y' := hy'D.1
  have h1 : y'.1 ⤳ y.1 := specializes_iff_mem_closure.2 hy'
  have heq : y' = y := by
    by_contra hne
    have hne' : y'.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    have hlt : y.1 < y'.1 := lt_of_le_not_ge (show y.1 ≤ y'.1 from h1) (fun h => hne' (h1.antisymm (show y.1 ⤳ y'.1 from h)).eq)
    have h4 := Order.coheight_add_one_le hlt
    have h2 := y.2; have h3 := y'.2
    rw [h2, h3] at h4
    norm_num at h4
  exact hy (heq ▸ hV)

/-- **Algebraic reduction of clause 1**: `NonVertAt` implies that `y` is not vertical for
`k(t/s)` (`k(t/s) ⊆ 𝒪_{X,y}` since every nonzero polynomial in `t/s` is a unit at `y`). -/
theorem not_isVertical_of_nonVertAt [IsNormal X] (E : Div X) (y : CodimOne X)
    (s t : X.functionField) (h : NonVertAt (k := k) E y s t) :
    ¬ IsVertical (HP647.pairField (k := k) s t) y := by
  intro hv
  apply hv
  refine le_antisymm inf_le_left (fun x hx => ⟨hx, ?_⟩)
  have hx' : x ∈ IntermediateField.adjoin k {t / s} := hx
  obtain ⟨r, q, hxe⟩ := (IntermediateField.mem_adjoin_simple_iff (F := k) (α := t / s) x).1 hx'
  by_cases hr : r = 0
  · rw [hxe, hr]; simp
  by_cases hq : q = 0
  · rw [hxe, hq]; simp
  obtain ⟨hr0, hro⟩ := h.2.2 r hr
  obtain ⟨hq0, hqo⟩ := h.2.2 q hq
  have hx0 : x ≠ 0 := by rw [hxe]; exact div_ne_zero hr0 hq0
  refine (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord y.2 hx0).2 ?_
  rw [hxe, div_eq_mul_inv, Scheme.ord_mul hr0 (inv_ne_zero hq0), KLOS.ord_inv hq0 _, hro, hqo]
  simp

end KLOS.NicePencil.GenPos

end
