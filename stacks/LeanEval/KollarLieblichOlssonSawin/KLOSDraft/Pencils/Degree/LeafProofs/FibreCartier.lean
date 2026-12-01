module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.IntercompsHeight
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.LeastPos
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Fibres

set_option maxSynthPendingDepth 3

/-!
# The fibre divisor of a pencil is Cartier off the base locus (book 6.4.8, cluster P-deg)

If `x` is not in the base locus then all vertical prime divisors through `x` lie over one place `v`
of `F` (`pFibre_inter_eq_pBase`); an element `g ∈ F` of least positive `v`-order is a local equation
of the fibre divisor at `x`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Pdeg

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] {k : Type u} [Field k]
  [Algebra k X.functionField]

theorem mem_pencilRing_iff_ord (F : IntermediateField k X.functionField) (y : CodimOne X)
    {a : X.functionField} (haF : a ∈ F) (ha0 : a ≠ 0) :
    a ∈ pencilRing F y.1 ↔ 0 ≤ X.ord a y.1 := by
  unfold pencilRing
  rw [Subring.mem_inf]
  constructor
  · rintro ⟨-, h⟩
    exact (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord y.2 ha0).1 h
  · intro h
    exact ⟨haF, (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord y.2 ha0).2 h⟩

theorem ord_eq_fibreMult_of_same_ring (F : IntermediateField k X.functionField)
    {y y' : CodimOne X} (hy : IsVertical F y) (hy' : IsVertical F y')
    (hring : pencilRing F y.1 = pencilRing F y'.1) {g : X.functionField} (hgF : g ∈ F)
    (hg0 : g ≠ 0) (hge : X.ord g y.1 = fibreMult F y) : X.ord g y'.1 = fibreMult F y' := by
  obtain ⟨g', hg'F, hg'0, hg'e⟩ := exists_ord_eq_fibreMult F hy'
  refine leastPos_eq F.toSubfield (fun a => X.ord a y.1) (fun a => X.ord a y'.1)
    (fun a b ha hb => Scheme.ord_mul ha hb) (fun a b ha hb => Scheme.ord_mul ha hb) ?_
    (fibreMult F y) (fibreMult F y') (fibreMult_pos F hy') g g' hgF hg0 hg'F hg'0
    (fibreMult_pos F hy) hge ?_ hg'e ?_
  · intro a haF ha0
    rw [← mem_pencilRing_iff_ord F y haF ha0, ← mem_pencilRing_iff_ord F y' haF ha0, hring]
  · intro a haF ha0 hpos
    exact fibreMult_le F haF ha0 hpos
  · intro a haF ha0 hpos
    exact fibreMult_le F haF ha0 hpos

theorem mem_pencilFibre_of_mem_closure (F : IntermediateField k X.functionField)
    {y : CodimOne X} {x : X} (hx : x ∈ closure {y.1}) : x ∈ pencilFibre F y := by
  intro a ha
  rw [pencilRing, Subring.mem_inf] at ha ⊢
  exact ⟨ha.1, Scheme.range_algebraMap_stalk_le_of_specializes
    (specializes_iff_mem_closure.2 hx) ha.2⟩

end KLOS.Pdeg

namespace KLOS.Pdeg

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

/-- **The fibre divisor is Cartier off the base locus** (book 6.4.8). -/
theorem isCartierAt_fibreDiv (hX : NPVar X k f) [IsProper f] (F : PencilField f)
    (hF : F.IsPencil f) {y : CodimOne X} (hy : pVertical f F y) {x : X} (hx : x ∉ pBase f F) :
    letI := functionFieldAlgebra f
    IsCartierAt (fibreDiv F y) x := by
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  letI := functionFieldAlgebra f
  by_cases hA : ∃ y1 : CodimOne X, IsVertical F y1 ∧ pencilRing F y1.1 = pencilRing F y.1 ∧
      x ∈ closure {y1.1}
  · obtain ⟨y1, hy1v, hy1r, hy1x⟩ := hA
    obtain ⟨g, hgF, hg0, hge⟩ := exists_ord_eq_fibreMult F hy1v
    refine ⟨g, hg0, fun y' hy'x => ?_⟩
    unfold fibreDiv
    by_cases hc : IsVertical F y' ∧ pencilRing F y'.1 = pencilRing F y.1
    · rw [if_pos hc]
      exact ord_eq_fibreMult_of_same_ring F hy1v hc.1 (hy1r.trans hc.2.symm) hgF hg0 hge
    · rw [if_neg hc]
      by_cases hv : IsVertical F y'
      · exfalso
        have hne : pRing f F y1.1 ≠ pRing f F y'.1 := fun h => hc ⟨hv, h.symm.trans hy1r⟩
        have := pFibre_inter_eq_pBase hX F hF hy1v hv hne
        apply hx
        rw [← this]
        exact ⟨mem_pencilFibre_of_mem_closure F hy1x, mem_pencilFibre_of_mem_closure F hy'x⟩
      · have hring : pencilRing F y'.1 = F.toSubalgebra.toSubring := by
          by_contra h; exact hv h
        have h1 : 0 ≤ X.ord g y'.1 :=
          (mem_pencilRing_iff_ord F y' hgF hg0).1 (by rw [hring]; exact hgF)
        have h2 : 0 ≤ X.ord g⁻¹ y'.1 :=
          (mem_pencilRing_iff_ord F y' (F.inv_mem hgF) (inv_ne_zero hg0)).1
            (by rw [hring]; exact F.inv_mem hgF)
        rw [KLOS.ord_inv hg0] at h2
        omega
  · refine ⟨1, one_ne_zero, fun y' hy'x => ?_⟩
    rw [Scheme.ord_one]
    unfold fibreDiv
    rw [if_neg]
    exact fun hc => hA ⟨y', hc.1, hc.2, hy'x⟩

end KLOS.Pdeg

end

