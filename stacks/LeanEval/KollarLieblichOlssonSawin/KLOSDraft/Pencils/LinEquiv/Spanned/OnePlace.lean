module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Spanned.Rings
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Spanned.Members
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Fibres

set_option maxSynthPendingDepth 3

/-!
# One place over `h = 0` (book 6.5.7 (b), cluster P-lin)

If `h ∈ E` (a pencil field `E`), `S₁ = {ord h > 0}` is finite, `S₂ = {ord h < 0}` is nonempty and
`tSupp S₁ \ (tSupp S₁ ∩ tSupp S₂)` is connected, then all `y ∈ S₁` lie over the same place of `E`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Plin

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

/-- `ord_y h > 0` and `h ∈ E` ⇒ `h⁻¹ ∉ E ∩ 𝒪_y`. -/
theorem inv_not_mem_pRing [IsNormal X] (E : PencilField f) {h : X.functionField} (hh : h ∈ E)
    (hh0 : h ≠ 0) {y : X} (hy : coheight y = 1) (hpos : 0 < X.ord h y) :
    h⁻¹ ∉ pRing f E y := by
  letI := functionFieldAlgebra f
  rw [pRing, mem_pencilRing_iff]
  rintro ⟨-, hm⟩
  have := (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hy (inv_ne_zero hh0)).1 hm
  rw [ord_inv hh0] at this
  omega

theorem not_mem_pRing_of_neg [IsNormal X] (E : PencilField f) {h : X.functionField} (hh : h ∈ E)
    (hh0 : h ≠ 0) {y : X} (hy : coheight y = 1) (hneg : X.ord h y < 0) :
    h ∉ pRing f E y := by
  letI := functionFieldAlgebra f
  rw [pRing, mem_pencilRing_iff]
  rintro ⟨-, hm⟩
  have := (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hy hh0).1 hm
  omega

/-- All `y ∈ S₁` lie over the same place of `E`. -/
theorem same_ring_of_connected (hX : NPVar X k f) (E : PencilField f) (hE : E.IsPencil f)
    {h : X.functionField} (hhE : h ∈ E) (hh0 : h ≠ 0) (S₁ S₂ : Set (CodimOne X))
    (hS₁fin : S₁.Finite) (hS₁ : ∀ y : CodimOne X, y ∈ S₁ ↔ 0 < X.ord h y.1)
    (hS₂ : ∀ y : CodimOne X, y ∈ S₂ ↔ X.ord h y.1 < 0) (hne₂ : S₂.Nonempty)
    (hS₂fin : S₂.Finite)
    (hconn : IsConnected (tSupp S₁ \ (tSupp S₁ ∩ tSupp S₂))) :
    ∀ y ∈ S₁, ∀ y' ∈ S₁, pRing f E y.1 = pRing f E y'.1 := by
  letI := functionFieldAlgebra f
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  -- verticality
  have hv₁ : ∀ y ∈ S₁, pVertical f E y := by
    intro y hy hring
    have h1 : h⁻¹ ∈ pRing f E y.1 := by
      have : h⁻¹ ∈ (E.toSubalgebra.toSubring) := E.inv_mem hhE
      rw [← hring] at this
      exact this
    exact inv_not_mem_pRing E hhE hh0 y.2 ((hS₁ y).1 hy) h1
  have hv₂ : ∀ y ∈ S₂, pVertical f E y := by
    intro y hy hring
    have h1 : h ∈ pRing f E y.1 := by
      have : h ∈ (E.toSubalgebra.toSubring) := hhE
      rw [← hring] at this
      exact this
    exact not_mem_pRing_of_neg E hhE hh0 y.2 ((hS₂ y).1 hy) h1
  -- components
  have hc₁ : ∀ y ∈ S₁, pComponents f E y ⊆ S₁ := by
    intro y hy y'' hy''
    rw [hS₁]
    by_contra hnot
    have hnot' : X.ord h y''.1 ≤ 0 := not_lt.mp hnot
    apply inv_not_mem_pRing E hhE hh0 y.2 ((hS₁ y).1 hy)
    rw [← hy''.2]
    rw [pRing, mem_pencilRing_iff]
    refine ⟨E.inv_mem hhE, ?_⟩
    refine (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord y''.2 (inv_ne_zero hh0)).2 ?_
    rw [ord_inv hh0]; omega
  have hc₂ : ∀ y ∈ S₂, pComponents f E y ⊆ S₂ := by
    intro y hy y'' hy''
    rw [hS₂]
    by_contra hnot
    have hnot' : 0 ≤ X.ord h y''.1 := not_lt.mp hnot
    apply not_mem_pRing_of_neg E hhE hh0 y.2 ((hS₂ y).1 hy)
    rw [← hy''.2]
    rw [pRing, mem_pencilRing_iff]
    exact ⟨hhE, (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord y''.2 hh0).2 hnot'⟩
  -- fibres are closed and contained in the supports
  have hfib₁ : ∀ y ∈ S₁, IsClosed (pFibre f E y) ∧ pFibre f E y ⊆ tSupp S₁ := by
    intro y hy
    rw [pFibre_eq_iUnion hX E hE (hv₁ y hy)]
    refine ⟨(hS₁fin.subset (hc₁ y hy)).isClosed_biUnion fun _ _ => isClosed_closure, ?_⟩
    intro x hx
    obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨z, hc₁ y hy hz, hxz⟩
  have hfib₂ : ∀ y ∈ S₂, pFibre f E y ⊆ tSupp S₂ := by
    intro y hy x hx
    rw [pFibre_eq_iUnion hX E hE (hv₂ y hy)] at hx
    obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨z, hc₂ y hy hz, hxz⟩
  obtain ⟨y₂, hy₂⟩ := hne₂
  -- the base locus is inside `R`
  have hbase : ∀ y ∈ S₁, pBase f E ⊆ tSupp S₁ ∩ tSupp S₂ := by
    intro y hy x hx
    have h1 : x ∈ pFibre f E y := by
      have := Set.mem_iInter₂.mp hx y (hv₁ y hy)
      exact this
    have h2 : x ∈ pFibre f E y₂ := by
      have := Set.mem_iInter₂.mp hx y₂ (hv₂ y₂ hy₂)
      exact this
    exact ⟨(hfib₁ y hy).2 h1, hfib₂ y₂ hy₂ h2⟩
  -- the generic point of `y` lies in `M`
  have hM : ∀ y ∈ S₁, y.1 ∈ tSupp S₁ \ (tSupp S₁ ∩ tSupp S₂) := fun y hy =>
    ⟨Set.mem_biUnion hy (subset_closure rfl), fun h' => by
      have := mem_of_mem_tSupp h'.2
      have h1 := (hS₁ y).1 hy
      have h2 := (hS₂ y).1 this
      omega⟩
  intro y₀ hy₀ y hy
  by_contra hne
  have hpre := hconn.isPreconnected
  rw [isPreconnected_closed_iff] at hpre
  set t := pFibre f E y₀ with ht
  set t' := ⋃ z ∈ {z ∈ S₁ | pRing f E z.1 ≠ pRing f E y₀.1}, pFibre f E z with ht'
  have hcl' : IsClosed t' := by
    refine (hS₁fin.subset (fun z hz => hz.1)).isClosed_biUnion fun z hz => (hfib₁ z hz.1).1
  have hsub : (tSupp S₁ \ (tSupp S₁ ∩ tSupp S₂)) ⊆ t ∪ t' := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp hx.1
    have hxf : x ∈ pFibre f E z := by
      rw [pFibre_eq_iUnion hX E hE (hv₁ z hz)]
      exact Set.mem_iUnion₂.mpr ⟨z, ⟨hv₁ z hz, rfl⟩, hxz⟩
    by_cases hr : pRing f E z.1 = pRing f E y₀.1
    · left
      have : pFibre f E z = pFibre f E y₀ := by
        ext w; simp only [pFibre, pencilFibre, Set.mem_setOf_eq]
        exact ⟨fun h1 => h1.trans (le_of_eq hr), fun h1 => h1.trans (le_of_eq hr.symm)⟩
      rwa [this] at hxf
    · right
      exact Set.mem_biUnion ⟨hz, hr⟩ hxf
  have hn1 : ((tSupp S₁ \ (tSupp S₁ ∩ tSupp S₂)) ∩ t).Nonempty :=
    ⟨y₀.1, hM y₀ hy₀, by
      exact (le_refl _ : pRing f E y₀.1 ≤ pRing f E y₀.1)⟩
  have hn2 : ((tSupp S₁ \ (tSupp S₁ ∩ tSupp S₂)) ∩ t').Nonempty :=
    ⟨y.1, hM y hy, Set.mem_biUnion ⟨hy, fun h' => hne h'.symm⟩ (by
      exact (le_refl _ : pRing f E y.1 ≤ pRing f E y.1))⟩
  obtain ⟨x, hxM, hxt, hxt'⟩ := hpre t t' (hfib₁ y₀ hy₀).1 hcl' hsub hn1 hn2
  obtain ⟨z, ⟨hz, hzr⟩, hxz⟩ := Set.mem_iUnion₂.mp hxt'
  have := pFibre_inter_eq_pBase hX E hE (hv₁ y₀ hy₀) (hv₁ z hz) (fun h' => hzr h'.symm)
  have hxb : x ∈ pBase f E := by rw [← this]; exact ⟨hxt, hxz⟩
  exact hxM.2 (hbase y₀ hy₀ hxb)

end KLOS.Plin

end
