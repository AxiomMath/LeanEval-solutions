module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Facts
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Geom1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Proofs.KrullDivisor
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Proofs.RegularLocus
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Proofs.BirationalFibres

set_option maxSynthPendingDepth 3

/-!
# N2: geometric black boxes (Krull, regular locus, generic étaleness)

EXTERNAL facts about normal / finite-type-over-a-field schemes, used by `Chow/N2/`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Chow.N2

variable {k : Type u} [Field k]

/-- **(D5) Krull's Hauptidealsatz at a prime divisor of a normal variety.**  Let `χ : S → X` be a
morphism from a scheme of finite type over `k` to the normal variety `X`; let `T₀ ⊆ S` be
irreducible closed with `χ(T₀)` dense in `X`, and `v ∈ T₀` mapping to a codimension-one point `i`.
Since `O_{X,i}` is a DVR, `D_i = closure {i}` is Cartier near `i`, so there is an irreducible
component `T` of `T₀ ∩ χ⁻¹ D_i` through `v` of dimension `≥ dim T₀ - 1`. EXTERNAL
(Stacks 00OK / 0BCH; Hartshorne I.1.11A). -/
theorem krull_divisor {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} (hX : NPVar X k f)
    {S : Scheme.{u}} (gS : S ⟶ Spec (.of k)) [LocallyOfFiniteType gS] [QuasiCompact gS]
    (χ : S ⟶ X) (hχ : χ ≫ f = gS) {T₀ : Set S} (hT₀ : IsIrreducible T₀) (hT₀c : IsClosed T₀)
    (hdense : closure (χ '' T₀) = Set.univ) {v : S} (hv : v ∈ T₀) (i : CodimOne X)
    (hvi : χ v = i.1) :
    ∃ T : Set S, IsIrreducible T ∧ IsClosed T ∧ v ∈ T ∧ T ⊆ T₀ ∩ χ ⁻¹' closure {i.1} ∧
      topologicalKrullDim T₀ ≤ topologicalKrullDim T + 1 :=
  krull_divisor_proof hX gS χ hχ hT₀ hT₀c hdense hv i hvi

/-- **(D7) a curve over a field of characteristic zero has a dense open regular locus.**  Hence
all but finitely many closed points of an integral curve `C` have a discrete valuation ring as
local ring. EXTERNAL (Stacks 0BX2 / excellence of varieties over perfect fields). -/
theorem finite_closedPoints_not_dvr [CharZero k] {C : Scheme.{u}} (gC : C ⟶ Spec (.of k))
    [IsIntegral C] [LocallyOfFiniteType gC] [QuasiCompact gC]
    (hC : topologicalKrullDim C = 1) :
    {c : C | IsClosed ({c} : Set C) ∧ ¬ IsDiscreteValuationRing (C.presheaf.stalk c)}.Finite :=
  finite_closedPoints_not_dvr_proof gC hC

/-- **(D6) generic étaleness ⇒ birationality from single-point fibres.**  Let `χ : V → X` be a
dominant `k`-morphism of integral schemes of finite type over a field of characteristic zero with
`dim V = dim X`.  If for infinitely many codimension-one points `j` of `X` the fibre `χ⁻¹(j)` is a
single point `w j` with `κ(j) ≅ κ(w j)`, then `χ` is birational.  (Proof: `χ` is generically finite
étale of degree `[K(V):K(X)]` by generic flatness + generic étaleness in char 0; the degree equals
the cardinality of the fibre over `j` counted with residue degrees, for all `j` in a dense open;
only finitely many prime divisors lie outside a dense open.)  EXTERNAL
(Stacks 02NW, 0BAI, 01V9, 0BBQ). -/
theorem isBirational_of_single_fibres [CharZero k] {V X : Scheme.{u}} (gV : V ⟶ Spec (.of k))
    (gX : X ⟶ Spec (.of k)) [IsIntegral V] [IsIntegral X] [LocallyOfFiniteType gV]
    [QuasiCompact gV] [LocallyOfFiniteType gX] [QuasiCompact gX] (χ : V ⟶ X)
    (hχ : χ ≫ gX = gV) [IsDominant χ] (hdim : topologicalKrullDim V = topologicalKrullDim X)
    (J : Set (CodimOne X)) (hJ : J.Infinite) (w : CodimOne X → V)
    (hfib : ∀ j ∈ J, χ ⁻¹' {j.1} = {w j})
    (hres : ∀ j ∈ J, IsIso (Scheme.Hom.residueFieldMap χ (w j))) : IsBirational χ :=
  isBirational_of_single_fibres_proof gV gX χ hχ hdim J hJ w hfib hres

end KLOS.Chow.N2

end
