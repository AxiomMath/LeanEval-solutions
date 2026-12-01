module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.TPencil
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.PencilDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.Bertini
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.MembersMain

set_option maxSynthPendingDepth 3

/-!
# E1: the nice pencil (`exists_nice_pencil`), assembled from `NicePencil/`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X]

/-- **E1 (Bertini; used in book 6.5.7 (a))**: for finitely many prime divisors `A` and a closed set
`W` of codimension `≥ 2` there is a *nice* linear non-composite pencil: spanned by two general members
of `|mH|`, `m ≫ 1`; its t-pencil is in general position for the components in `A`, its base locus is
not in `W` and contains a closed point at which `X` is smooth, and all but finitely many members are
true members with a single geometrically integral component.

The last clause is only claimed for members over `k`-rational places (`∃ y ∈ D, IsKRational F y`):
for `k = ℚ`, `X = ℙ²_ℚ`, `F = ℚ(t)`, the members over the places of `p(t)`, `p ∈ ℚ[T]` irreducible of
degree `≥ 2`, are infinitely many and none is a true member (a true member needs a `k`-rational
`y`), so the unguarded clause is false when `k` is not algebraically closed. -/
theorem exists_nice_pencil [IsProper f] (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (A : Finset (CodimOne X)) (W : Set X)
    (hW : IsCodimTwo W) :
    letI := functionFieldAlgebra f
    ∃ F : IntermediateField k X.functionField, Algebra.trdeg k F = 1 ∧ IsNonComposite F ∧
      IsLinearPencil F ∧ HasSmoothBasePoint F ∧
      ∃ B, IsTPencilWith (algTPencil F) B ∧ (∀ y ∈ A, InGeneralPosition (algTPencil F) B y.1) ∧
        ¬ B ⊆ W ∧ ∃ E : Set (Set (CodimOne X)), E.Finite ∧ ∀ D ∈ algTPencil F, D ∉ E →
          (∃ y ∈ D, IsKRational F y) → IsTrueMember F D ∧ ∃ y, D = {y} ∧ IsGeomIntegralDiv f y := by
  letI := functionFieldAlgebra f
  obtain ⟨E, s, t, hq, hst, ⟨x₀, hx₀B, hx₀cl, hx₀reg, hx₀W⟩, hgp, Bad, hBad, hgi⟩ :=
    NicePencil.exists_bertini_pair hX d hd1 hdX A W hW
  have hg : Transcendental k (t / s) := NicePencil.pair_transcendental hX.algClosed hst
  have hF : Algebra.trdeg k (HP647.pairField (k := k) s t) = 1 := Plin.trdeg_adjoin_simple hg
  obtain ⟨-, -, hbase⟩ := HP647.pairPencil_mem_HP hX E E 1 le_rfl
    (by rw [one_smul]; exact LinEquiv.refl _) hq s t hst
  have hbase' : pencilBase (HP647.pairField (k := k) s t) = HP647.pairBase E s t := hbase
  obtain ⟨Es, hEs, hmem⟩ := NicePencil.members_of_pair hX E s t hst Bad hBad hgi
  refine ⟨HP647.pairField (k := k) s t, hF, hst.relClosed, ⟨t / s, hg, rfl⟩,
    ⟨x₀, hbase'.symm ▸ hx₀B, hx₀cl, hx₀reg⟩, pencilBase (HP647.pairField (k := k) s t),
    isTPencilWith_pTPencil hX _ hF, fun y hy => ?_, fun hBW => hx₀W (hBW (hbase'.symm ▸ hx₀B)),
    Es, hEs, fun D hD hDE hk => hmem D hD hDE hk⟩
  rw [hbase']; exact hgp y hy

end KLOS

end
