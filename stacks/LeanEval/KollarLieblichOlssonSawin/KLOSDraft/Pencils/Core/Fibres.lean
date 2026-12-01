module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresA.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresA.Geometry
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresA.RelClosed
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Irred.Assembly
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresB.FibreUnion
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresB.Consts
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresB.Fg
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresB.Horizontal

set_option maxSynthPendingDepth 3

/-!
# Valuation-theoretic geometry of an algebraic pencil (book 6.1.7, 6.1.10, 6.1.11)

`F : PencilField f` with `trdeg_k F = 1` is the function field `k(C)` of the parameter curve of a
pencil `π : X ⇢ C` (`X` normal projective, `k` algebraically closed in `K(X)`). Places of `F/k`
are the closed points of `C`. A codimension-one point `y` of `X` is *vertical* if `F ⊄ 𝒪_{X,y}`;
then `pRing F y = F ∩ 𝒪_{X,y}` is the discrete valuation ring of a place `v` of `F`, and `y` is
a component of the fibre over `v`. All statements below are the standard facts about
`π`, translated to rings `F ∩ 𝒪_{X,x}` (`x ∈ B ⇔ F ∩ 𝒪_{X,x} = k`; for `x ∉ B` this is the local
ring of `π(x)`; `x ∈ pFibre y ⇔ F ∩ 𝒪_{X,x} ⊆ F ∩ 𝒪_{X,y}`).

Proof strategy (shared by the nodes): let `Γ ⊂ X × C` be the closure of the graph of `π`
(`C` = the smooth projective model of `F/k`), `ρ : Γ → X` proper birational. For `x ∈ B`,
`ρ⁻¹(x) = {x} × C` (Zariski's main theorem, `X` normal), so `Γ_p → B` has finite fibres and every
component of the Cartier divisor `Γ_p` (`p ∈ C` a closed point) has dimension `n-1` and maps
birationally onto a prime divisor of `X`. This gives surjectivity of verticals onto places,
`pFibre = ⋃ closures of components` (and hence closedness), `B = ⋂ fibres = ` any two fibres,
and `codim B ≥ 2`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

-- `exists_isRelClosed` (N-R1) is declared after `pFibre_inter_eq_pBase`, which it uses.

/-- **N-V1.** `F ∩ 𝒪_{X,y}` is a maximal proper subring of `F` among the rings of this form (it is
a rank-one valuation ring of `F`). -/
theorem pRing_eq_of_le (hX : NPVar X k f) [IsProper f] (F : PencilField f) (hF : F.IsPencil f)
    {y y' : CodimOne X} (hy : pVertical f F y) (hy' : pVertical f F y')
    (h : pRing f F y'.1 ≤ pRing f F y.1) : pRing f F y'.1 = pRing f F y.1 :=
  pRing_eq_of_le_aux hX F hy h

/-- **N-V2.** Only finitely many prime divisors lie over a given place (components of one fibre). -/
theorem finite_pComponents (hX : NPVar X k f) [IsProper f] (F : PencilField f)
    (hF : F.IsPencil f) {y : CodimOne X} (hy : pVertical f F y) : (pComponents f F y).Finite := by
  haveI := isNormal_of_isNormalScheme hX.normal
  haveI := Pencils.NPVar.compactSpace hX
  letI := functionFieldAlgebra f
  obtain ⟨a, haF, hay⟩ : ∃ a ∈ F, a ∉ pencilRing F y.1 := by
    by_contra hall
    push Not at hall
    exact hy (le_antisymm inf_le_left fun a ha => hall a ha)
  have ha0 : a ≠ 0 := by
    rintro rfl; exact hay (zero_mem _)
  have hval := (not_and.1 ((Pencils.mem_pencilRing_iff F y a).not.1 hay)) haF
  have hta : a⁻¹ ∈ pencilRing F y.1 := by
    rw [Pencils.mem_pencilRing_iff]
    refine ⟨F.inv_mem haF, ?_⟩
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 hval))
  refine ((IsPrincipal.finite_support (X := X) (D := fun x => X.ord a⁻¹ x.1)
    ⟨a⁻¹, inv_ne_zero ha0, fun x => rfl⟩).subset ?_)
  intro y' hy'
  have hring : pencilRing F y'.1 = pencilRing F y.1 := hy'.2
  have h1 : a⁻¹ ∈ pencilRing F y'.1 := hring ▸ hta
  have h2 : a ∉ pencilRing F y'.1 := hring ▸ hay
  have h1' : (0 : ℤ) ≤ X.ord a⁻¹ y'.1 := by
    have := h1.2
    exact (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord y'.2 (inv_ne_zero ha0)).1 this
  have h2' : ¬ (0 : ℤ) ≤ X.ord a y'.1 := fun h =>
    h2 ⟨haF, (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord y'.2 ha0).2 h⟩
  have := ord_inv ha0 y'.1
  simp only [Set.mem_setOf_eq]
  omega

/-- **N-V3 (fibres are pure of codimension one, and closed).** The closed fibre is the union of
the closures of the vertical prime divisors over the place (this includes `B ⊆` every fibre
being covered by the components, book 6.1.11). -/
theorem pFibre_eq_iUnion (hX : NPVar X k f) [IsProper f] (F : PencilField f)
    (hF : F.IsPencil f) {y : CodimOne X} (hy : pVertical f F y) :
    pFibre f F y = ⋃ y' ∈ pComponents f F y, closure {y'.1} := by
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  letI := functionFieldAlgebra f
  haveI : Algebra.EssFiniteType k F := FibresB.essFiniteType_pencilField hX F hF
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · intro hx
    obtain ⟨y', hv, hr, hxy⟩ :=
      FibresB.exists_component_of_mem_fibre (FibresB.algebraMap_mem_locRing f) F hF hy hx
    exact ⟨y', ⟨hv, hr⟩, hxy⟩
  · rintro ⟨y', ⟨hv, hr⟩, hxy⟩
    have hsp : y'.1 ⤳ x := specializes_iff_mem_closure.2 hxy
    have hle := Scheme.range_algebraMap_stalk_le_of_specializes hsp
    have h1 : pencilRing F x ≤ pencilRing F y'.1 := inf_le_inf_left _ hle
    exact h1.trans hr.le

/-- **N-V4 (book 6.1.10, `(3) ⇒ (1)`).** If `F` is algebraically closed in `K(X)` (char 0), all
but finitely many fibres are irreducible. -/
theorem finite_reducible (hX : NPVar X k f) [IsProper f] (F : PencilField f) (hF : F.IsPencil f)
    (hc : F.IsRelClosed f) :
    {y : CodimOne X | pVertical f F y ∧ ¬ (pComponents f F y).Subsingleton}.Finite :=
  Irred.finite_reducible_aux hX F hF hc fun _ hy => finite_pComponents hX F hF hy

/-- **N-V5 (book 6.1.11).** Fibres over two distinct places meet exactly in the base locus. -/
theorem pFibre_inter_eq_pBase (hX : NPVar X k f) [IsProper f] (F : PencilField f)
    (hF : F.IsPencil f) {y y' : CodimOne X} (hy : pVertical f F y) (hy' : pVertical f F y')
    (hne : pRing f F y.1 ≠ pRing f F y'.1) : pFibre f F y ∩ pFibre f F y' = pBase f F := by
  apply Set.Subset.antisymm
  · rintro x ⟨hx, hx'⟩
    rcases pRing_eq_or_algebraic hX F hF hy hx with h | h
    · exfalso
      apply hne
      exact pRing_eq_of_le hX F hF hy' hy
        (h.symm.le.trans (show pRing f F x ≤ pRing f F y'.1 from hx'))
    · refine Set.mem_iInter₂.2 fun y'' _ => mem_pFibre_of_algebraic hX F h y''
  · intro x hx
    exact ⟨Set.mem_iInter₂.1 hx y hy, Set.mem_iInter₂.1 hx y' hy'⟩

/-- **N-R1 (non-composite model).** Every pencil field `F` lies in its relative algebraic closure
`F'` in `K(X)`; `F'` has the same transcendence degree, defines the same t-pencil (book 6.3.2: the
fibres of the composite pencil are unions of fibres of the non-composite one meeting only in the
common base locus) and the same base locus. -/
theorem exists_isRelClosed (hX : NPVar X k f) [IsProper f] (F : PencilField f)
    (hF : F.IsPencil f) :
    ∃ F' : PencilField f, F ≤ F' ∧ F'.IsPencil f ∧ F'.IsRelClosed f ∧
      pBase f F' = pBase f F ∧ pTPencil f F' = pTPencil f F := by
  have hF' : (relClosure F).IsPencil f := isPencil_relClosure F hF
  have hle : F ≤ relClosure F := le_relClosure F
  have halg : ∀ z ∈ relClosure F, (letI := functionFieldAlgebra f; IsAlgebraic F z) :=
    fun z hz => (mem_relClosure_iff F z).1 hz
  refine ⟨relClosure F, hle, hF', isRelClosed_relClosure F,
    pBase_eq_of_algebraic F (relClosure F) hX hF hF' hle halg, ?_⟩
  rw [pTPencil_eq, pTPencil_eq]
  have hmem : ∀ y : CodimOne X, pVertical f F y → tMember f (relClosure F) y = tMember f F y :=
    fun y hy => tMember_eq hX F (relClosure F) hF hF' hle halg y hy
      (fun x hx => by
        rw [pFibre_eq_iUnion hX F hF hy] at hx
        obtain ⟨y'', hy'', hx''⟩ := Set.mem_iUnion₂.1 hx
        exact ⟨y'', hy'', hx''⟩)
      (finite_pComponents hX F hF hy)
      (fun y'' hv => by
        rw [pFibre_eq_iUnion hX (relClosure F) hF' hv]
        exact (finite_pComponents hX (relClosure F) hF' hv).isClosed_biUnion
          fun _ _ => isClosed_closure)
      (fun y1 y2 hv1 hv2 hne => pFibre_inter_eq_pBase hX (relClosure F) hF' hv1 hv2 hne)
  ext S
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' := (pVertical_iff_of_algebraic F (relClosure F) hX hle halg y).2 hy
    exact ⟨y, hy', hmem y hy'⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, (pVertical_iff_of_algebraic F (relClosure F) hX hle halg y).1 hy, (hmem y hy).symm⟩

/-- **N-V6.** The base locus is closed of codimension `≥ 2` (the indeterminacy locus of a rational
map from a normal variety to a curve). -/
theorem isCodimTwo_pBase (hX : NPVar X k f) [IsProper f] (F : PencilField f)
    (hF : F.IsPencil f) : IsCodimTwo (pBase f F) := by
  letI := functionFieldAlgebra f
  refine ⟨?_, ?_⟩
  · refine isClosed_biInter fun y hy => ?_
    show IsClosed (pFibre f F y)
    rw [pFibre_eq_iUnion hX F hF hy]
    exact (finite_pComponents hX F hF hy).isClosed_biUnion fun y' _ => isClosed_closure
  · intro b hb
    obtain ⟨y1, y2, hv1, hv2, hne⟩ := exists_two_places hX F hF
    have hb1 : pRing f F b ≤ pRing f F y1.1 := Set.mem_iInter₂.1 hb y1 hv1
    have hb2 : pRing f F b ≤ pRing f F y2.1 := Set.mem_iInter₂.1 hb y2 hv2
    by_contra hlt
    rw [not_le] at hlt
    have h01 : coheight b = 0 ∨ coheight b = 1 := by
      generalize coheight b = c at hlt ⊢
      induction c using ENat.recTopCoe with
      | top => exact absurd hlt (by simp)
      | coe n =>
        have : n < 2 := by exact_mod_cast hlt
        interval_cases n <;> simp
    -- if `pRing b = F` we contradict verticality of `y1`
    have hF1 : pRing f F b = F.toSubalgebra.toSubring → False := fun h => by
      apply hv1
      refine le_antisymm inf_le_left ?_
      rw [← h]; exact hb1
    rcases h01 with h0 | h1
    · apply hF1
      have hmax := Order.coheight_eq_zero.1 h0
      have hgen : genericPoint X ⤳ b := (genericPoint_spec X).specializes trivial
      have h2 : b ⤳ genericPoint X := hmax (show b ≤ genericPoint X from hgen)
      have hbη : b = genericPoint X := (h2.antisymm hgen).eq
      subst hbη
      refine le_antisymm inf_le_left fun z hz => ⟨hz, Pencils.mem_Ox_generic z⟩
    · by_cases hvb : pVertical f F ⟨b, h1⟩
      · apply hne
        have e1 := pRing_eq_of_le hX F hF hv1 hvb hb1
        have e2 := pRing_eq_of_le hX F hF hv2 hvb hb2
        exact e1.symm.trans e2
      · exact hF1 (not_not.1 hvb)

/-- **N-V7 (dominance).** A horizontal prime divisor `D = closure y` meets the fibres over
infinitely many distinct places in a dense subset of `D` (`D \ B → C` is dominant, its fibres over
the closed points of a dense open set are non-empty of dimension `dim D - 1` and pairwise disjoint
outside `B`). -/
theorem horizontal_dense (hX : NPVar X k f) [IsProper f] (F : PencilField f) (hF : F.IsPencil f)
    {y : CodimOne X} (hy : ¬ pVertical f F y) {S : Set (CodimOne X)} (hS : S.Infinite)
    (hSv : ∀ s ∈ S, pVertical f F s) (hSi : S.InjOn fun s => pRing f F s.1) :
    y.1 ∈ closure (⋃ s ∈ S, closure {y.1} ∩ pFibre f F s) := by
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  exact FibresB.horizontal_dense_aux hX F hF hy hS hSv hSi

end KLOS

end
