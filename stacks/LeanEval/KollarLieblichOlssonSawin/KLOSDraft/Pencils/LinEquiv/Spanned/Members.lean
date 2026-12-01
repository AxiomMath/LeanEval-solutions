module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Assembly657.Bridges
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Fibres

set_option maxSynthPendingDepth 3

/-!
# Good members of a non-composite pencil, and the leaf of book 6.5.6 (cluster P-lin)

A *good* member of `pTPencil f F` is a singleton `{s}` whose place has only the one component `s`.
All but finitely many members are good (`finite_not_good`, from `finite_reducible`), and for a
horizontal prime divisor `y` all but finitely many good members `D` have a point of
`closure {y} ∩ tSupp D` outside `B ∪ tSupp A'` (`finite_good_inter_subset`, from `horizontal_dense`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Plin

/-- Two codimension-one points, one specializing to the other, are equal. -/
theorem codimOne_eq_of_specializes {X : Scheme.{u}} {p q : X} (hp : coheight p = 1)
    (hq : coheight q = 1) (h : p ⤳ q) : p = q := by
  by_contra hne
  have hle : q ≤ p := h
  have hlt : q < p := lt_of_le_not_ge hle
    (fun h' => hne (Specializes.antisymm (h : p ⤳ q) (h' : q ⤳ p)).eq)
  have := Order.coheight_strictAnti hlt (by rw [hp]; simp)
  rw [hp, hq] at this
  exact lt_irrefl _ this

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

theorem mem_of_mem_tSupp {S : Set (CodimOne X)} {y : CodimOne X} (h : y.1 ∈ tSupp S) : y ∈ S := by
  obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.mp h
  have : z.1 ⤳ y.1 := specializes_iff_mem_closure.mpr hyz
  have := codimOne_eq_of_specializes z.2 y.2 this
  rwa [← Subtype.ext this]

theorem isClosed_tSupp {S : Set (CodimOne X)} (hS : S.Finite) : IsClosed (tSupp S) :=
  hS.isClosed_biUnion fun _ _ => isClosed_closure

theorem tSupp_singleton (s : CodimOne X) : tSupp {s} = closure {s.1} := by
  simp [tSupp]

theorem tSupp_union (A B : Set (CodimOne X)) : tSupp (A ∪ B) = tSupp A ∪ tSupp B := by
  unfold tSupp; exact Set.biUnion_union _ _ _

/-- Good members: singletons `{s}` whose place has the single component `s`. -/
def Good (f : X ⟶ Spec (.of k)) (F : PencilField f) : Set (Set (CodimOne X)) :=
  {D | D ∈ pTPencil f F ∧ ∃ s, D = {s} ∧ (pComponents f F s).Subsingleton}

/-- All but finitely many members of a non-composite pencil are good. -/
theorem finite_not_good (hX : NPVar X k f) (F : PencilField f) (hF : F.IsPencil f)
    (hc : F.IsRelClosed f) : (pTPencil f F \ Good f F).Finite := by
  have hY := finite_reducible hX F hF hc
  let mem : CodimOne X → Set (CodimOne X) := fun y =>
    {y' | pVertical f F y' ∧ pRing f F y'.1 = pRing f F y.1 ∧
      connectedComponentIn (pFibre f F y \ pBase f F) y'.1 =
        connectedComponentIn (pFibre f F y \ pBase f F) y.1}
  refine (hY.image mem).subset ?_
  rintro D ⟨hD, hnG⟩
  obtain ⟨y, hy, hDe⟩ := hD
  have hDe' : D = mem y := hDe
  refine ⟨y, ?_, hDe'.symm⟩
  refine ⟨hy, fun hsub => hnG ⟨⟨y, hy, hDe⟩, y, ?_, hsub⟩⟩
  rw [hDe']
  ext y'
  constructor
  · rintro ⟨hv, hr, -⟩
    exact hsub ⟨hv, hr⟩ ⟨hy, rfl⟩
  · rintro rfl
    exact ⟨hy, rfl, rfl⟩

/-- **Leaf of 6.5.6 (from `horizontal_dense`).** If `y` is horizontal and `y ∉ A'` (finite), then
for all but finitely many good members `D`, `closure y ∩ tSupp D ⊄ B ∪ tSupp A'`. -/
theorem finite_good_inter_subset (hX : NPVar X k f) (F : PencilField f) (hF : F.IsPencil f)
    (y : CodimOne X) (hy : ¬ pVertical f F y) (A' : Set (CodimOne X)) (hA' : A'.Finite)
    (hyA : y ∉ A') :
    {D | D ∈ Good f F ∧ closure {y.1} ∩ tSupp D ⊆ pBase f F ∪ tSupp A'}.Finite := by
  by_contra hinf
  set Bad := {D | D ∈ Good f F ∧ closure {y.1} ∩ tSupp D ⊆ pBase f F ∪ tSupp A'} with hBad
  set S : Set (CodimOne X) := {s | {s} ∈ Bad} with hS
  have hSinf : S.Infinite := by
    intro hfin
    refine hinf ((hfin.image fun s => ({s} : Set (CodimOne X))).subset ?_)
    intro D hD
    obtain ⟨⟨-, s, rfl, -⟩, -⟩ := id hD
    exact ⟨s, hD, rfl⟩
  have hSv : ∀ s ∈ S, pVertical f F s := by
    intro s hs
    obtain ⟨⟨⟨y0, hy0, he⟩, -⟩, -⟩ := hs
    have : s ∈ ({s} : Set (CodimOne X)) := rfl
    rw [he] at this
    exact this.1
  have hSsub : ∀ s ∈ S, (pComponents f F s).Subsingleton := by
    intro s hs
    obtain ⟨⟨-, s0, he, hsub⟩, -⟩ := hs
    have : s = s0 := by simpa using he
    rwa [this]
  have hSi : S.InjOn fun s => pRing f F s.1 := by
    intro s hs s' hs' hr
    exact (hSsub s hs ⟨hSv s hs, rfl⟩ ⟨hSv s' hs', hr.symm⟩)
  have hdense := horizontal_dense hX F hF hy hSinf hSv hSi
  have hcl : IsClosed (pBase f F ∪ tSupp A') :=
    (isCodimTwo_pBase hX F hF).1.union (isClosed_tSupp hA')
  have hsub : (⋃ s ∈ S, closure {y.1} ∩ pFibre f F s) ⊆ pBase f F ∪ tSupp A' := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hx
    have hfib := pFibre_eq_iUnion hX F hF (hSv s hs)
    have : pFibre f F s = tSupp {s} := by
      rw [hfib, tSupp_singleton]
      ext z
      simp only [Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨y', hy', hz⟩
        have := hSsub s hs hy' ⟨hSv s hs, rfl⟩
        rwa [this] at hz
      · intro hz
        exact ⟨s, ⟨hSv s hs, rfl⟩, hz⟩
    rw [this] at hxs
    exact hs.2 ⟨hxs.1, hxs.2⟩
  have hy' := closure_minimal hsub hcl hdense
  rcases hy' with hyB | hyA'
  · have := (isCodimTwo_pBase hX F hF).2 _ hyB
    rw [y.2] at this
    norm_num at this
  · exact hyA (mem_of_mem_tSupp hyA')

end KLOS.Plin

end
