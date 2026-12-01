module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresA.Alg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresA.Topology

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# The relative algebraic closure of a pencil field
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- The relative algebraic closure of `F` in `K(X)`, as a subfield over `k`. -/
def relClosure (F : PencilField f) : PencilField f :=
  letI := functionFieldAlgebra f
  (algebraicClosure (↥F) X.functionField).restrictScalars k

theorem mem_relClosure_iff (F : PencilField f) (z : X.functionField) :
    z ∈ relClosure F ↔ (letI := functionFieldAlgebra f; IsAlgebraic F z) := by
  letI := functionFieldAlgebra f
  exact mem_algebraicClosure_iff

theorem le_relClosure (F : PencilField f) : F ≤ relClosure F := by
  letI := functionFieldAlgebra f
  intro z hz
  rw [mem_relClosure_iff]
  exact isAlgebraic_algebraMap (⟨z, hz⟩ : F)

theorem isPencil_relClosure (F : PencilField f) (hF : F.IsPencil f) :
    (relClosure F).IsPencil f := by
  letI := functionFieldAlgebra f
  unfold PencilField.IsPencil
  haveI : FaithfulSMul (↥F) ↥(algebraicClosure (↥F) X.functionField) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (algebraMap (↥F) ↥(algebraicClosure (↥F) X.functionField)).injective
  haveI : FaithfulSMul k (↥F) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k (↥F)).injective
  have h := trdeg_add_eq k (↥F) (A := ↥(algebraicClosure (↥F) X.functionField))
  have h0 : Algebra.trdeg (↥F) ↥(algebraicClosure (↥F) X.functionField) = 0 :=
    trdeg_eq_zero_iff.2 inferInstance
  rw [h0, add_zero] at h
  have hF1 : Algebra.trdeg k (↥F) = 1 := hF
  rw [hF1] at h
  exact h.symm

theorem isRelClosed_relClosure (F : PencilField f) : (relClosure F).IsRelClosed f := by
  letI := functionFieldAlgebra f
  intro a ha
  have hbot := algebraicClosure.algebraicClosure_eq_bot (↥F) X.functionField
  have ha' : a ∈ algebraicClosure (algebraicClosure (↥F) X.functionField) X.functionField :=
    mem_algebraicClosure_iff.2 ha
  rw [hbot] at ha'
  obtain ⟨x, hx⟩ := IntermediateField.mem_bot.1 ha'
  rw [← hx]
  exact x.2

section Compare

variable (F F' : PencilField f)

theorem mem_pRing_iff_of_le (hle : F ≤ F') (w : X.functionField) (x : X) :
    w ∈ pRing f F x ↔ w ∈ F ∧ w ∈ pRing f F' x :=
  ⟨fun h => ⟨h.1, hle h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

theorem pRing_eq_of_pRing_eq (hle : F ≤ F') {x y : X} (h : pRing f F' x = pRing f F' y) :
    pRing f F x = pRing f F y := by
  ext w
  rw [mem_pRing_iff_of_le F F' hle, mem_pRing_iff_of_le F F' hle, h]

theorem pRing_le_of_le (hle : F ≤ F') {x y : X} (h : pRing f F' x ≤ pRing f F' y) :
    pRing f F x ≤ pRing f F y := by
  intro w hw
  rw [mem_pRing_iff_of_le F F' hle] at hw ⊢
  exact ⟨hw.1, h hw.2⟩

theorem pFibre_subset_of_le (hle : F ≤ F') (y : CodimOne X) : pFibre f F' y ⊆ pFibre f F y :=
  fun _ hx => pRing_le_of_le F F' hle hx

theorem pRing_le_of_mem_closure {x y : X} (hx : x ∈ closure ({y} : Set X)) :
    pRing f F x ≤ pRing f F y := by
  have hsp : y ⤳ x := specializes_iff_mem_closure.2 hx
  intro w hw
  exact ⟨hw.1, Scheme.range_algebraMap_stalk_le_of_specializes hsp hw.2⟩

theorem pVertical_iff (y : CodimOne X) :
    pVertical f F y ↔ ∃ z ∈ F, z ∉ Pencils.Ox X y.1 := by
  letI := functionFieldAlgebra f
  constructor
  · intro h
    by_contra hall
    push Not at hall
    exact h (le_antisymm inf_le_left fun a ha => ⟨ha, hall a ha⟩)
  · rintro ⟨z, hz, hzO⟩ h
    have : z ∈ pRing f F y.1 := by
      show z ∈ pencilRing F y.1
      rw [h]; exact hz
    exact hzO this.2

theorem pVertical_iff_of_algebraic (hX : NPVar X k f) (hle : F ≤ F')
    (halg : ∀ z ∈ F', (letI := functionFieldAlgebra f; IsAlgebraic F z)) (y : CodimOne X) :
    pVertical f F y ↔ pVertical f F' y := by
  rw [pVertical_iff F, pVertical_iff F']
  constructor
  · rintro ⟨z, hz, h⟩; exact ⟨z, hle hz, h⟩
  · rintro ⟨z, hz, h⟩
    by_contra hall
    push Not at hall
    exact h (mem_Ox_of_algebraic_over hX F hall (halg z hz))

theorem pBase_eq_of_algebraic (hX : NPVar X k f) (hF : F.IsPencil f) (hF' : F'.IsPencil f) (hle : F ≤ F')
    (halg : ∀ z ∈ F', (letI := functionFieldAlgebra f; IsAlgebraic F z)) :
    pBase f F' = pBase f F := by
  ext x
  rw [mem_pBase_iff hX F' hF', mem_pBase_iff hX F hF, Alg_iff_of_algebraic hX F F' hF hF' hle halg]

end Compare

/-- The member of the t-pencil of `F` through the vertical prime divisor `y`. -/
def tMember (f : X ⟶ Spec (.of k)) (F : PencilField f) (y : CodimOne X) : Set (CodimOne X) :=
  {y' | pVertical f F y' ∧ pRing f F y'.1 = pRing f F y.1 ∧
    connectedComponentIn (pFibre f F y \ pBase f F) y'.1 =
      connectedComponentIn (pFibre f F y \ pBase f F) y.1}

theorem pTPencil_eq (F : PencilField f) :
    pTPencil f F = {S | ∃ y : CodimOne X, pVertical f F y ∧ S = tMember f F y} := rfl

/-- The key comparison of members: the member of the t-pencil of the relative closure `F'`
through `y` equals the one of `F` (the fibre minus the base locus splits as a disjoint union of
the closed fibres of `F'`). -/
theorem tMember_eq (hX : NPVar X k f) (F F' : PencilField f) (hF : F.IsPencil f)
    (hF' : F'.IsPencil f) (hle : F ≤ F')
    (halg : ∀ z ∈ F', (letI := functionFieldAlgebra f; IsAlgebraic F z))
    (y : CodimOne X) (hy : pVertical f F y)
    (hfibF : ∀ x ∈ pFibre f F y, ∃ y'' ∈ pComponents f F y, x ∈ closure ({y''.1} : Set X))
    (hfin : (pComponents f F y).Finite)
    (hclosed : ∀ y'' : CodimOne X, pVertical f F' y'' → IsClosed (pFibre f F' y''))
    (hinter : ∀ y1 y2 : CodimOne X, pVertical f F' y1 → pVertical f F' y2 →
      pRing f F' y1.1 ≠ pRing f F' y2.1 → pFibre f F' y1 ∩ pFibre f F' y2 = pBase f F') :
    tMember f F' y = tMember f F y := by
  have hB : pBase f F' = pBase f F := pBase_eq_of_algebraic F F' hX hF hF' hle halg
  have hyv' : pVertical f F' y := (pVertical_iff_of_algebraic F F' hX hle halg y).1 hy
  set B := pBase f F with hBdef
  have hyB : y.1 ∉ B := fun h => not_Alg_of_vertical hX F hF hy ((mem_pBase_iff hX F hF _).1 h)
  have hvB : ∀ y' : CodimOne X, pVertical f F y' → y'.1 ∉ B := fun y' hy' h =>
    not_Alg_of_vertical hX F hF hy' ((mem_pBase_iff hX F hF _).1 h)
  set C := pComponents f F y with hC
  set P' := pFibre f F' y with hP'
  set D : Set (CodimOne X) := {y'' | y'' ∈ C ∧ pRing f F' y''.1 ≠ pRing f F' y.1} with hD
  set Q' := ⋃ y'' ∈ D, pFibre f F' y'' with hQ'
  have hPc : IsClosed P' := hclosed y hyv'
  have hQc : IsClosed Q' :=
    (hfin.subset (fun _ h => h.1)).isClosed_biUnion fun y'' hy'' =>
      hclosed y'' ((pVertical_iff_of_algebraic F F' hX hle halg y'').1 hy''.1.1)
  have hPQ : P' ∩ Q' ⊆ B := by
    rintro x ⟨hxP, hxQ⟩
    obtain ⟨y'', hy''D, hxy''⟩ := Set.mem_iUnion₂.1 hxQ
    have := hinter y y'' hyv' ((pVertical_iff_of_algebraic F F' hX hle halg y'').1 hy''D.1.1)
      (fun h => hy''D.2 h.symm)
    rw [hB] at this
    exact this ▸ ⟨hxP, hxy''⟩
  have hPsub : P' ⊆ pFibre f F y := pFibre_subset_of_le F F' hle y
  have hQsub : Q' ⊆ pFibre f F y := by
    intro x hx
    obtain ⟨y'', hy''D, hxy''⟩ := Set.mem_iUnion₂.1 hx
    have h1 : x ∈ pFibre f F y'' := pFibre_subset_of_le F F' hle y'' hxy''
    have h2 : pRing f F y''.1 = pRing f F y.1 := hy''D.1.2
    exact (show pRing f F x ≤ pRing f F y.1 from h2 ▸ h1)
  have hS : pFibre f F y \ B = (P' ∪ Q') \ B := by
    ext x
    constructor
    · rintro ⟨hxΦ, hxB⟩
      refine ⟨?_, hxB⟩
      obtain ⟨y'', hy''C, hxcl⟩ := hfibF x hxΦ
      have hx1 : x ∈ pFibre f F' y'' := pRing_le_of_mem_closure F' hxcl
      by_cases hring : pRing f F' y''.1 = pRing f F' y.1
      · left; exact (show pRing f F' x ≤ pRing f F' y.1 from hring ▸ hx1)
      · right; exact Set.mem_iUnion₂.2 ⟨y'', ⟨hy''C, hring⟩, hx1⟩
    · rintro ⟨hx, hxB⟩
      exact ⟨hx.elim (fun h => hPsub h) (fun h => hQsub h), hxB⟩
  ext y'
  simp only [tMember, Set.mem_setOf_eq, hB]
  constructor
  · rintro ⟨hv', hring', hcc'⟩
    have hv : pVertical f F y' := (pVertical_iff_of_algebraic F F' hX hle halg y').2 hv'
    have hring : pRing f F y'.1 = pRing f F y.1 := pRing_eq_of_pRing_eq F F' hle hring'
    have hy'S' : y'.1 ∈ P' \ B :=
      ⟨(show pRing f F' y'.1 ≤ pRing f F' y.1 from hring'.le), hvB y' hv⟩
    have this : y'.1 ∈ connectedComponentIn (P' \ B) y.1 := by
      rw [← hcc']; exact mem_connectedComponentIn hy'S'
    have h1 : connectedComponentIn (P' \ B) y.1 ⊆ connectedComponentIn (pFibre f F y \ B) y.1 :=
      connectedComponentIn_mono _ (Set.diff_subset_diff_left hPsub)
    have h2 : y'.1 ∈ connectedComponentIn (pFibre f F y \ B) y.1 := h1 this
    exact ⟨hv, hring, (connectedComponentIn_eq h2).symm⟩
  · rintro ⟨hv, hring, hcc⟩
    have hv' := (pVertical_iff_of_algebraic F F' hX hle halg y').1 hv
    have hy'S : y'.1 ∈ pFibre f F y \ B :=
      ⟨(show pRing f F y'.1 ≤ pRing f F y.1 from hring.le), hvB y' hv⟩
    have hyS : y.1 ∈ pFibre f F y \ B :=
      ⟨(show pRing f F y.1 ≤ pRing f F y.1 from le_refl _), hyB⟩
    rw [hS] at hcc hy'S hyS
    have hcsub : connectedComponentIn ((P' ∪ Q') \ B) y.1 ⊆ P' :=
      Pencils.connectedComponentIn_subset_left P' Q' B hPc hQc hPQ (show pRing f F' y.1 ≤ pRing f F' y.1 from le_refl _) hyB
    have hy'mem : y'.1 ∈ connectedComponentIn ((P' ∪ Q') \ B) y.1 := by
      rw [← hcc]; exact mem_connectedComponentIn hy'S
    have hy'P : y'.1 ∈ P' := hcsub hy'mem
    have hring' : pRing f F' y'.1 = pRing f F' y.1 :=
      pRing_eq_of_le_aux hX F' hyv' (show pRing f F' y'.1 ≤ pRing f F' y.1 from hy'P)
    refine ⟨hv', hring', ?_⟩
    have hsubset : connectedComponentIn ((P' ∪ Q') \ B) y.1 ⊆ P' \ B := fun c hc =>
      ⟨hcsub hc, (connectedComponentIn_subset _ _ hc).2⟩
    have hpre : _root_.IsPreconnected (connectedComponentIn ((P' ∪ Q') \ B) y.1) :=
      isPreconnected_connectedComponentIn
    have hy_mem : y.1 ∈ connectedComponentIn ((P' ∪ Q') \ B) y.1 := mem_connectedComponentIn hyS
    have h3 : connectedComponentIn ((P' ∪ Q') \ B) y.1 ⊆ connectedComponentIn (P' \ B) y.1 :=
      hpre.subset_connectedComponentIn hy_mem hsubset
    exact (connectedComponentIn_eq (h3 hy'mem)).symm

end KLOS

end
