module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresA.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODInvertible
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue
public import StacksFrontier.AlgebraicGeometry.Chow.Vocabulary.PrincipalCycle

set_option maxSynthPendingDepth 3

/-!
# A divisor of finite support that is Cartier at every point is locally principal

Proves (for finitely supported divisors) the direction of `ODB.isLocPrincipal_iff` that
`exists_invertible_tDeg` needs: near `x`, `D = div g` off the finitely many prime divisors where
`ord g ≠ D` (they do not pass through `x`), so these can be removed by shrinking the neighbourhood.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.P648.TDeg

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

theorem finite_ord_ne_zero_of_compact [CompactSpace X] (a : X.functionField) :
    {Z : CodimOne X | X.ord a Z.1 ≠ 0}.Finite := by
  have h := Stacks.Chow.locallyFiniteSupport_ord X a
  choose V hV hfin using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover V (fun x _ => hV x)
  have hfin' : {z : X | X.ord a z ≠ 0}.Finite := by
    refine (Set.Finite.biUnion t.finite_toSet fun x _ => hfin x).subset fun z hz => ?_
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp (ht.2 (Set.mem_univ z))
    exact Set.mem_iUnion₂.mpr ⟨x, hx, hzx, hz⟩
  exact Set.Finite.of_finite_image (hfin'.subset (by rintro _ ⟨Z, hZ, rfl⟩; exact hZ))
    Subtype.val_injective.injOn

theorem isLocPrincipal_of_isFin_of_isCartierAt [CompactSpace X] {D : Div X} (hD : D.IsFin)
    (hc : ∀ x, IsCartierAt D x) : D.IsLocPrincipal := by
  intro x
  obtain ⟨g, hg0, hg⟩ := hc x
  have hbad : {Z : CodimOne X | X.ord g Z.1 ≠ D Z}.Finite := by
    refine (hD.union (finite_ord_ne_zero_of_compact g)).subset fun Z hZ => ?_
    by_cases h : D Z = 0
    · right; intro h0; exact hZ (by rw [h0, h])
    · left; exact h
  have hopen : IsOpen (⋂ Z ∈ {Z : CodimOne X | X.ord g Z.1 ≠ D Z}, (closure {Z.1})ᶜ) :=
    hbad.isOpen_biInter fun Z _ => isClosed_closure.isOpen_compl
  refine ⟨⟨_, hopen⟩, ?_, g⁻¹, inv_ne_zero hg0, fun Z hZ => ?_⟩
  · show x ∈ ⋂ Z ∈ {Z : CodimOne X | X.ord g Z.1 ≠ D Z}, (closure {Z.1})ᶜ
    refine Set.mem_iInter₂.mpr fun Z hZ hx => hZ (hg Z hx)
  · have hZ' : ¬ X.ord g Z.1 ≠ D Z := by
      intro hne
      have := Set.mem_iInter₂.mp hZ Z hne
      exact this (subset_closure rfl)
    rw [KLOS.ord_inv hg0]
    have : X.ord g Z.1 = D Z := not_not.mp hZ'
    omega

end KLOS.P648.TDeg

end
