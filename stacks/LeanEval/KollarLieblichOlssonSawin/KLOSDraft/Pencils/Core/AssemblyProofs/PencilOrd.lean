module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.AssemblyProofs.OrdFacts
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Fibres

set_option maxSynthPendingDepth 3

/-!
# The rings `F ∩ 𝒪_{X,y}` and orders of vanishing
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Pcore

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

theorem mem_pRing_iff (hX : NPVar X k f) (F : PencilField f) (y : CodimOne X)
    {g : X.functionField} (hg : g ≠ 0) :
    g ∈ pRing f F y.1 ↔ g ∈ F ∧ 0 ≤ X.ord g y.1 := by
  rw [← mem_range_stalk_iff hX y hg]
  simp only [pRing, pencilRing, Subring.mem_inf, Subalgebra.mem_toSubring,
    IntermediateField.mem_toSubalgebra, RingHom.mem_range, Set.mem_range]

theorem ord_nonneg_iff_of_pRing_eq (hX : NPVar X k f) (F : PencilField f) {y y' : CodimOne X}
    (h : pRing f F y.1 = pRing f F y'.1) {g : X.functionField} (hgF : g ∈ F) (hg : g ≠ 0) :
    0 ≤ X.ord g y.1 ↔ 0 ≤ X.ord g y'.1 := by
  have h1 := mem_pRing_iff hX F y hg
  have h2 := mem_pRing_iff hX F y' hg
  rw [h] at h1
  constructor
  · intro hy
    exact (h2.mp (h1.mpr ⟨hgF, hy⟩)).2
  · intro hy
    exact (h1.mp (h2.mpr ⟨hgF, hy⟩)).2

theorem ord_pos_iff_of_pRing_eq (hX : NPVar X k f) (F : PencilField f) {y y' : CodimOne X}
    (h : pRing f F y.1 = pRing f F y'.1) {g : X.functionField} (hgF : g ∈ F) (hg : g ≠ 0) :
    0 < X.ord g y.1 ↔ 0 < X.ord g y'.1 := by
  have hginv : g⁻¹ ∈ F := inv_mem hgF
  have e1 := ord_nonneg_iff_of_pRing_eq hX F h hgF hg
  have e2 := ord_nonneg_iff_of_pRing_eq hX F h hginv (inv_ne_zero hg)
  rw [ord_inv' hg, ord_inv' hg] at e2
  omega

theorem isVertical_of_ord_pos (hX : NPVar X k f) (F : PencilField f) {y : CodimOne X}
    {g : X.functionField} (hgF : g ∈ F) (hg : g ≠ 0) (hpos : 0 < X.ord g y.1) :
    pVertical f F y := by
  intro heq
  have hginv : g⁻¹ ∈ F := inv_mem hgF
  have : g⁻¹ ∈ pRing f F y.1 := by
    letI := functionFieldAlgebra f
    have h' : pRing f F y.1 = F.toSubalgebra.toSubring := heq
    rw [h']
    exact hginv
  have := (mem_pRing_iff hX F y (inv_ne_zero hg)).mp this
  rw [ord_inv' hg] at this
  omega

end KLOS.Pcore

end
