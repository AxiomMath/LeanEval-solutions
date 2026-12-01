module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresB.Local
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresB.PoleOnly

set_option maxSynthPendingDepth 3

/-!
# Every point of a fibre lies on a component of the fibre (book 6.1.11)

Let `x` be a point of the closed fibre `{x | F ∩ 𝒪_x ⊆ F ∩ 𝒪_y}` over the place `V = F ∩ 𝒪_y`.
Suppose no vertical codimension-one point `y' ⤳ x` lies over `V`. Take `h ∈ F` with a pole at `V`
only (`exists_pole_only_at`). Then `h ∈ 𝒪_{X,y''}` for every codimension-one `y'' ⤳ x`
(horizontal ones contain `F`; vertical ones lie over a place `≠ V`), so by algebraic Hartogs
`h ∈ 𝒪_{X,x}`, hence `h ∈ F ∩ 𝒪_{X,x} ⊆ V`: contradiction.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.FibresB

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
  {k : Type u} [Field k] [Algebra k X.functionField]

theorem exists_component_of_mem_fibre
    (hk : ∀ (c : k) (x : X), algebraMap k X.functionField c ∈ locRing x)
    (F : IntermediateField k X.functionField) (hF : Algebra.trdeg k F = 1)
    [Algebra.EssFiniteType k F] {y : CodimOne X} (hy : IsVertical F y) {x : X}
    (hx : x ∈ pencilFibre F y) :
    ∃ y' : CodimOne X, IsVertical F y' ∧ pencilRing F y'.1 = pencilRing F y.1 ∧
      x ∈ closure {y'.1} := by
  by_contra hne
  push Not at hne
  have hV : pVal F y.2 ≠ ⊤ := (isVertical_iff F y.2).1 hy
  have hkV : ∀ c : k, algebraMap k F c ∈ pVal F y.2 := fun c => by
    have := hk c y.1
    exact this
  obtain ⟨h, hhV, hhW⟩ := exists_pole_only_at F hF (pVal F y.2) hV hkV
  have hmem : (h : X.functionField) ∈ locRing x := by
    refine Scheme.mem_range_algebraMap_stalk_of_forall_coheight_eq_one x (fun y'' hy'' hsp => ?_)
    by_cases hv : IsVertical F ⟨y'', hy''⟩
    · have hW : pVal F hy'' ≠ ⊤ := (isVertical_iff F hy'').1 hv
      have hne' : pVal F hy'' ≠ pVal F y.2 := by
        intro heq
        exact hne ⟨y'', hy''⟩ hv ((pencilRing_eq_iff F y.2 hy'').2 heq)
          (specializes_iff_mem_closure.1 hsp)
      have hkW : ∀ c : k, algebraMap k F c ∈ pVal F hy'' := fun c => hk c y''
      exact hhW _ hkW hne'
    · have : pencilRing F y'' = F.toSubalgebra.toSubring := by
        by_contra h'; exact hv h'
      have h2 : (h : X.functionField) ∈ pencilRing F y'' := by rw [this]; exact h.2
      exact h2.2
  have hxF : (h : X.functionField) ∈ pencilRing F x := ⟨h.2, hmem⟩
  have := hx hxF
  exact hhV this.2

end KLOS.FibresB

end
