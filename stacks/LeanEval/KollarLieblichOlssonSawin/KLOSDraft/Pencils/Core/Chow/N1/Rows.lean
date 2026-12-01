module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Chart
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Fibre

set_option maxSynthPendingDepth 3

/-!
# N1.4: base loci of chart matrices

`rowsBs sc A π a` is the common vanishing locus in `X_A` of the `r` sections attached to the
rows of the chart matrix with pivot set `π` and coordinates `a`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Chow.N1

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

namespace SectionCalculus

variable (sc : SectionCalculus f)

/-- Common base locus of the rows of the chart matrix `(π, a)`. -/
def rowsBs (A : Type u) [CommRing A] [Algebra k A] (π : Finset (Fin sc.M)) (a : Fr π → A) :
    Set (XA f A) :=
  ⋂ p : π, sc.Bs A (row π a p)

theorem isClosed_rowsBs (A : Type u) [CommRing A] [Algebra k A] (π : Finset (Fin sc.M))
    (a : Fr π → A) : IsClosed (sc.rowsBs A π a) :=
  isClosed_iInter fun p => sc.isClosed_Bs A _

/-- A point on the base locus of all rows of a family lies on the base locus of their span. -/
theorem mem_bs_of_mem_span (A : Type u) [CommRing A] [Algebra k A] {ι : Type*}
    (c : ι → Fin sc.M → A) {w : XA f A} (hw : ∀ i, w ∈ sc.Bs A (c i)) {v : Fin sc.M → A}
    (hv : v ∈ Submodule.span A (Set.range c)) : w ∈ sc.Bs A v := by
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hw i
  | zero => rw [sc.bs_zero]; trivial
  | add x y _ _ hx hy => exact sc.bs_add A x y ⟨hx, hy⟩
  | smul a x _ hx => exact sc.bs_smul A a x hx

theorem mem_rowsBs_iff_mem_span (A : Type u) [CommRing A] [Algebra k A] (π : Finset (Fin sc.M))
    (a : Fr π → A) (w : XA f A) :
    w ∈ sc.rowsBs A π a ↔ ∀ v ∈ Submodule.span A (Set.range (row π a)), w ∈ sc.Bs A v := by
  constructor
  · intro hw v hv
    exact sc.mem_bs_of_mem_span A (row π a) (fun p => Set.mem_iInter.1 hw p) hv
  · intro h
    exact Set.mem_iInter.2 fun p => h _ (Submodule.subset_span ⟨p, rfl⟩)

/-- Base change of `rowsBs`. -/
theorem mem_rowsBs_map {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (φ : A →ₐ[k] B) (π : Finset (Fin sc.M)) (a : Fr π → A) (w : XA f B) :
    w ∈ sc.rowsBs B π (fun x => φ (a x)) ↔ xmap f φ w ∈ sc.rowsBs A π a := by
  simp only [rowsBs, Set.mem_iInter]
  refine forall_congr' fun p => ?_
  rw [← sc.bs_map φ (row π a p) w]
  have := row_map π φ.toRingHom a p
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
  rw [this]

/-- If the ideal of `Γ` is the row span of the chart `(π, a)` and `Γ` is cut out by its ideal,
then the base locus of the rows is `Γ`. -/
theorem rowsBs_eq_of_ideal {Ω : Type u} [Field Ω] [Algebra k Ω] (π : Finset (Fin sc.M))
    (a : Fr π → Ω) (Γ : Set (XA f Ω))
    (hI : sc.ideal Ω Γ = Submodule.span Ω (Set.range (row π a)))
    (hcut : Γ = ⋂ c ∈ sc.ideal Ω Γ, sc.Bs Ω c) : sc.rowsBs Ω π a = Γ := by
  ext w
  rw [mem_rowsBs_iff_mem_span]
  constructor
  · intro h
    rw [hcut]
    simp only [Set.mem_iInter]
    intro c hc
    exact h c (hI ▸ hc)
  · intro hw v hv
    have := hcut ▸ hw
    simp only [Set.mem_iInter] at this
    exact this v (hI ▸ hv)

end SectionCalculus

end KLOS.Chow.N1

end
