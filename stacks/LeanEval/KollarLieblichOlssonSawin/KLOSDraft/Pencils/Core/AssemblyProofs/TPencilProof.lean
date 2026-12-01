module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.AssemblyProofs.Cover

set_option maxSynthPendingDepth 3

/-!
# `|D|_t` is a t-pencil (book Example 6.3.2): assembly from the Fibres nodes
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Pcore

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

/-- The member of `|D|_t` through the vertical prime divisor `y`. -/
def memberOf (f : X ⟶ Spec (.of k)) (F : PencilField f) (y : CodimOne X) : Set (CodimOne X) :=
  {y' | pVertical f F y' ∧ pRing f F y'.1 = pRing f F y.1 ∧
    connectedComponentIn (pFibre f F y \ pBase f F) y'.1 =
      connectedComponentIn (pFibre f F y \ pBase f F) y.1}

theorem mem_pTPencil_iff (F : PencilField f) (D : Set (CodimOne X)) :
    D ∈ pTPencil f F ↔ ∃ y, pVertical f F y ∧ D = memberOf f F y := Iff.rfl

theorem pFibre_eq_of_pRing_eq (F : PencilField f) {y y' : CodimOne X}
    (h : pRing f F y'.1 = pRing f F y.1) : pFibre f F y' = pFibre f F y := by
  ext x
  change pRing f F x ≤ pRing f F y'.1 ↔ pRing f F x ≤ pRing f F y.1
  rw [h]

theorem pFibre_self (F : PencilField f) {y : CodimOne X} (hy : pVertical f F y) :
    y.1 ∈ pFibre f F y := by
  change pRing f F y.1 ≤ pRing f F y.1
  exact le_rfl

theorem coheight_not_mem_pBase (hX : NPVar X k f) [IsProper f] (F : PencilField f)
    (hF : F.IsPencil f) (y : CodimOne X) : y.1 ∉ pBase f F := fun h => by
  have := (isCodimTwo_pBase hX F hF).2 _ h
  rw [y.2] at this
  exact absurd this (by decide)

theorem closure_subset_pFibre (hX : NPVar X k f) [IsProper f] (F : PencilField f)
    (hF : F.IsPencil f) {y : CodimOne X} (hy : pVertical f F y) :
    closure {y.1} ⊆ pFibre f F y := by
  rw [pFibre_eq_iUnion hX F hF hy]
  exact Set.subset_biUnion_of_mem (u := fun y' : CodimOne X => closure {y'.1})
    (show y ∈ pComponents f F y from ⟨hy, rfl⟩)

theorem isPreconnected_closure_diff {a : X} {B : Set X} (haB : a ∉ B) :
    IsPreconnected (closure {a} \ B) := by
  have hcl : closure (closure {a} \ B) = closure {a} :=
    le_antisymm (closure_minimal Set.diff_subset isClosed_closure)
      (closure_mono (Set.singleton_subset_iff.mpr ⟨subset_closure rfl, haB⟩))
  have : IsIrreducible (closure {a} \ B) := by
    rw [← isIrreducible_iff_closure, hcl]
    exact isIrreducible_singleton.closure
  exact this.2.isPreconnected

theorem closure_diff_subset_cc (hX : NPVar X k f) [IsProper f] (F : PencilField f)
    (hF : F.IsPencil f) {y : CodimOne X} (hy : pVertical f F y) :
    closure {y.1} \ pBase f F ⊆ connectedComponentIn (pFibre f F y \ pBase f F) y.1 :=
  (isPreconnected_closure_diff (coheight_not_mem_pBase hX F hF y)).subset_connectedComponentIn
    ⟨subset_closure rfl, coheight_not_mem_pBase hX F hF y⟩
    (Set.diff_subset_diff_left (closure_subset_pFibre hX F hF hy))

theorem tSupp_memberOf_diff (hX : NPVar X k f) [IsProper f] (F : PencilField f)
    (hF : F.IsPencil f) {y : CodimOne X} (hy : pVertical f F y) :
    tSupp (memberOf f F y) \ pBase f F = connectedComponentIn (pFibre f F y \ pBase f F) y.1 := by
  ext x
  constructor
  · rintro ⟨hxS, hxB⟩
    simp only [tSupp, Set.mem_iUnion] at hxS
    obtain ⟨y'', hy'', hxy''⟩ := hxS
    obtain ⟨hv, hring, hcc⟩ := hy''
    have h1 := closure_diff_subset_cc hX F hF hv ⟨hxy'', hxB⟩
    rw [pFibre_eq_of_pRing_eq F hring, hcc] at h1
    exact h1
  · intro hx
    have hxW := connectedComponentIn_subset _ _ hx
    refine ⟨?_, hxW.2⟩
    have hxF := hxW.1
    rw [pFibre_eq_iUnion hX F hF hy] at hxF
    simp only [Set.mem_iUnion] at hxF
    obtain ⟨y'', hy'', hxy''⟩ := hxF
    have h1 := closure_diff_subset_cc hX F hF hy''.1
    rw [pFibre_eq_of_pRing_eq F hy''.2] at h1
    have hxy : x ∈ connectedComponentIn (pFibre f F y \ pBase f F) y''.1 := h1 ⟨hxy'', hxW.2⟩
    have h2 := connectedComponentIn_eq hxy
    have h3 := connectedComponentIn_eq hx
    simp only [tSupp, Set.mem_iUnion]
    exact ⟨y'', ⟨hy''.1, hy''.2, h2.trans h3.symm⟩, hxy''⟩

theorem memberOf_subset_pComponents (F : PencilField f) (y : CodimOne X) :
    memberOf f F y ⊆ pComponents f F y := fun _ h => ⟨h.1, h.2.1⟩

theorem self_mem_memberOf (F : PencilField f) {y : CodimOne X} (hy : pVertical f F y) :
    y ∈ memberOf f F y := ⟨hy, rfl, rfl⟩

theorem memberOf_eq_singleton (F : PencilField f) {y : CodimOne X} (hy : pVertical f F y)
    (hs : (pComponents f F y).Subsingleton) : memberOf f F y = {y} := by
  ext y'
  constructor
  · intro h
    exact hs (memberOf_subset_pComponents F y h) ⟨hy, rfl⟩
  · rintro rfl
    exact self_mem_memberOf F hy

theorem memberOf_eq_of_pRing_eq_of_cc (F : PencilField f) {y y' : CodimOne X}
    (hr : pRing f F y = pRing f F y')
    (hc : connectedComponentIn (pFibre f F y \ pBase f F) y.1 =
      connectedComponentIn (pFibre f F y \ pBase f F) y'.1) :
    memberOf f F y = memberOf f F y' := by
  have hfib : pFibre f F y' = pFibre f F y := pFibre_eq_of_pRing_eq F hr.symm
  ext z
  simp only [memberOf, Set.mem_setOf_eq]
  rw [hfib, ← hr, ← hc]

theorem isTPencilWith_of_isRelClosed (hX : NPVar X k f) [IsProper f] (F : PencilField f)
    (hF : F.IsPencil f) (hc : F.IsRelClosed f) :
    IsTPencilWith (pTPencil f F) (pBase f F) := by
  have hbad := finite_reducible hX F hF hc
  have hFin : ((fun y => memberOf f F y) ''
      {y : CodimOne X | pVertical f F y ∧ ¬ (pComponents f F y).Subsingleton}).Finite :=
    hbad.image _
  have hnotB := coheight_not_mem_pBase hX F hF
  refine
    { finite_nonempty := ?_, cover := ?_, almost_irreducible := ?_, codimTwo :=
        isCodimTwo_pBase hX F hF, inter_subset := ?_, inter_eq := ?_, connected := ?_ }
  · rintro D hD
    obtain ⟨y, hy, rfl⟩ := (mem_pTPencil_iff F D).mp hD
    exact ⟨(finite_pComponents hX F hF hy).subset (memberOf_subset_pComponents F y),
      ⟨y, self_mem_memberOf F hy⟩⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := exists_vertical_mem_fibre hX F hF hx
    rw [pFibre_eq_iUnion hX F hF hy] at hxy
    simp only [Set.mem_iUnion] at hxy
    obtain ⟨y'', hy'', hxy''⟩ := hxy
    refine ⟨memberOf f F y'', (mem_pTPencil_iff F _).mpr ⟨y'', hy''.1, rfl⟩, ?_⟩
    simp only [tSupp, Set.mem_iUnion]
    exact ⟨y'', self_mem_memberOf F hy''.1, hxy''⟩
  · refine hFin.subset ?_
    rintro D ⟨hD, hns⟩
    obtain ⟨y, hy, rfl⟩ := (mem_pTPencil_iff F D).mp hD
    exact ⟨y, ⟨hy, fun hs => hns (hs.anti (memberOf_subset_pComponents F y))⟩, rfl⟩
  · intro D hD D' hD' hne x ⟨hxD, hxD'⟩
    by_contra hxB
    obtain ⟨y, hy, rfl⟩ := (mem_pTPencil_iff F D).mp hD
    obtain ⟨y', hy', rfl⟩ := (mem_pTPencil_iff F D').mp hD'
    by_cases hr : pRing f F y.1 = pRing f F y'.1
    · have h1 : x ∈ connectedComponentIn (pFibre f F y \ pBase f F) y.1 := by
        rw [← tSupp_memberOf_diff hX F hF hy]; exact ⟨hxD, hxB⟩
      have h2 : x ∈ connectedComponentIn (pFibre f F y' \ pBase f F) y'.1 := by
        rw [← tSupp_memberOf_diff hX F hF hy']; exact ⟨hxD', hxB⟩
      rw [pFibre_eq_of_pRing_eq F hr.symm] at h2
      have := (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm
      exact hne (memberOf_eq_of_pRing_eq_of_cc F hr this)
    · have hD1 : tSupp (memberOf f F y) ⊆ pFibre f F y := by
        intro z hz
        simp only [tSupp, Set.mem_iUnion] at hz
        obtain ⟨y'', hy'', hz⟩ := hz
        have := closure_subset_pFibre hX F hF hy''.1 hz
        rwa [pFibre_eq_of_pRing_eq F hy''.2.1] at this
      have hD2 : tSupp (memberOf f F y') ⊆ pFibre f F y' := by
        intro z hz
        simp only [tSupp, Set.mem_iUnion] at hz
        obtain ⟨y'', hy'', hz⟩ := hz
        have := closure_subset_pFibre hX F hF hy''.1 hz
        rwa [pFibre_eq_of_pRing_eq F hy''.2.1] at this
      have := pFibre_inter_eq_pBase hX F hF hy hy' hr
      exact hxB (this ▸ ⟨hD1 hxD, hD2 hxD'⟩)
  · refine ⟨_, hFin, ?_⟩
    intro D hD D' hD' hDF hD'F hne
    obtain ⟨y, hy, rfl⟩ := (mem_pTPencil_iff F D).mp hD
    obtain ⟨y', hy', rfl⟩ := (mem_pTPencil_iff F D').mp hD'
    have hys : (pComponents f F y).Subsingleton := by
      by_contra h; exact hDF ⟨y, ⟨hy, h⟩, rfl⟩
    have hys' : (pComponents f F y').Subsingleton := by
      by_contra h; exact hD'F ⟨y', ⟨hy', h⟩, rfl⟩
    have hrne : pRing f F y.1 ≠ pRing f F y'.1 := by
      intro hr
      exact hne (by rw [hys' ⟨hy', rfl⟩ ⟨hy, hr⟩])
    have hsing : ∀ {z : CodimOne X}, pVertical f F z → (pComponents f F z).Subsingleton →
        tSupp (memberOf f F z) = pFibre f F z := by
      intro z hz hsz
      have hcomp : pComponents f F z = {z} := Set.Subsingleton.eq_singleton_of_mem hsz ⟨hz, rfl⟩
      rw [memberOf_eq_singleton F hz hsz, pFibre_eq_iUnion hX F hF hz, hcomp]
      simp [tSupp]
    rw [hsing hy hys, hsing hy' hys']
    exact pFibre_inter_eq_pBase hX F hF hy hy' hrne
  · intro D hD
    obtain ⟨y, hy, rfl⟩ := (mem_pTPencil_iff F D).mp hD
    rw [tSupp_memberOf_diff hX F hF hy]
    exact ⟨⟨y.1, mem_connectedComponentIn ⟨pFibre_self F hy, hnotB y⟩⟩,
      isPreconnected_connectedComponentIn⟩

theorem isTPencilWith_pTPencil_aux (hX : NPVar X k f) [IsProper f] (F : PencilField f)
    (hF : F.IsPencil f) : IsTPencilWith (pTPencil f F) (pBase f F) := by
  obtain ⟨F', -, hP, hc, hB, hT⟩ := exists_isRelClosed hX F hF
  rw [← hB, ← hT]
  exact isTPencilWith_of_isRelClosed hX F' hP hc

end KLOS.Pcore

end
