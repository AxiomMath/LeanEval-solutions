module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.TPencil
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.AssemblyProofs.CriterionProof

set_option maxSynthPendingDepth 3

/-!
# Algebraicity criterion I (book P-6.3.3)

A t-pencil `𝒟` which shares infinitely many members with the algebraic t-pencil `|D|_t` of a
pencil field `F` equals `|D|_t`.

Proof (book, with details). WLOG `F` is relatively algebraically closed (`N-R1`). Let
`S = {y | {y} ∈ 𝒟 ∩ |D|_t}` (infinite); discard the finitely many `y` with reducible fibre
(`N-V4`) and then finitely many more so that the places `pRing F y` are pairwise distinct. For
distinct `s, s' ∈ S`, `tSupp{s} ∩ tSupp{s'}` equals the base locus of `𝒟` (for all but finitely
many pairs) and of `|D|_t` (`N-V5`), so the two base loci `B_𝒟 = pBase F` agree.
(1) Every `y` in a member `D ∈ 𝒟` is vertical: otherwise `N-V7` puts `y` in the closure of
`⋃_s closure y ∩ closure s ⊆ B_𝒟` (members of `𝒟` meet in `B_𝒟`), contradicting `coheight y = 1`
vs `B_𝒟` of codimension `≥ 2`.
(2) `tSupp D ∖ B` is connected and is the disjoint union of its closed pieces inside the finitely
many fibres it meets (distinct fibres meet only in `B`, `N-V5`), so lies in one fibre and one
connected component of `fibre ∖ B`: `D ⊆ A` for a unique `A ∈ |D|_t`.
(3) Conversely for `A ∈ |D|_t`: the (finitely many) members `D_j ⊆ A` of `𝒟` have closed pieces
`tSupp D_j ∖ B` that are pairwise disjoint and cover all closed points of the Jacobson space
`tSupp A ∖ B` (cover axiom of `𝒟` and (2)); hence they cover it, and connectedness
(`isTPencilWith_pTPencil`) gives a single `D = A`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

/-- **N-C1 (book P-6.3.3).** -/
theorem eq_pTPencil_of_infinite (hX : NPVar X k f) [IsProper f] (F : PencilField f)
    (hF : F.IsPencil f) (𝒟 : Set (Set (CodimOne X))) (h𝒟 : IsTPencil 𝒟)
    (hinf : {y : CodimOne X | {y} ∈ 𝒟 ∧ {y} ∈ pTPencil f F}.Infinite) :
    𝒟 = pTPencil f F :=
  Pcore.eq_pTPencil_of_infinite_aux hX F hF 𝒟 h𝒟 hinf

end KLOS

end
