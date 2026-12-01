module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.BertiniPoint.Jets
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.BertiniPoint.DimCountGeom

set_option maxSynthPendingDepth 3

/-!
# A general codimension-`c ≥ 2` linear section misses a curve off a point (EXTERNAL)

Incidence/dimension count: `Z ⊂ X` an irreducible closed curve, `p` a closed point,
`V_m = V_m({p})` generates `L^m` off `p` for `m ≫ 0` (Stacks 0FD5).  The incidence
`I = {(x,s) ∈ (Z∖{p}) × V_m^c : sᵢ(x) = 0 ∀ i}` has dimension `≤ 1 + c(dim V_m - 1)`; its image in
`V_m^c` under the proper projection of the closure has dimension `< c · dim V_m` when `c ≥ 2`, so it
is contained in the zero set of a nonzero polynomial.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Ample KLOS.Bertini
  Stacks.SectionsVanishingOnSubscheme

universe u

namespace KLOS.Link.Res.BP

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  (L : X.Modules) [IsInvertibleModule X L]

theorem general_tuple_misses_curve [CharZero k] [IsProper f] [IsIntegral X]
    [IsLocallyNoetherian X] (hL : Scheme.Modules.IsAmple X L) (p : X) (hp : IsClosed {p})
    (Z : Set X) (hZ : IsClosed Z ∧ IsIrreducible Z) (hZd : topologicalKrullDim Z = 1)
    (c : ℕ) (hc2 : 2 ≤ c) :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ [FiniteDimensional k (VPs f L {p} m)],
      IsGeneral (k := k) (V := Fin c → VPs f L {p} m) (fun s =>
        ∀ x ∈ Z, x ≠ p → ∃ i, x ∉ KLOS.Bertini.zeroLocus (tensorPowModule X L m) (sec (s i))) := by
  obtain ⟨m₀, hm₀⟩ := bpDim_generates f L hL {p}
  refine ⟨m₀, fun m hm _ => ?_⟩
  have hgen := hm₀ m hm
  let D := familyDivisors k f (KLOS.Link.redIdeal {p}) (L := L) m
  haveI : LocallyOfFiniteType D.toBase := bpDim_locallyOfFiniteType f (KLOS.Link.redIdeal {p})
  haveI : CompactSpace D.X := bpDim_compactSpace f (KLOS.Link.redIdeal {p})
  let Z' : Set D.X := (openComplement (KLOS.Link.redIdeal {p})).ι.base ⁻¹' Z
  have hZ' : IsClosed Z' := hZ.1.preimage (openComplement (KLOS.Link.redIdeal {p})).ι.continuous
  have hd : topologicalKrullDim Z' ≤ ((1 : ℕ) : WithBot ℕ∞) :=
    (bpDim_dim_preimage_le (KLOS.Link.redIdeal {p}) Z).trans (by rw [hZd]; simp)
  have key := bpDim_isGeneral_divisorSet D hgen Z' hZ' hd c hc2
  refine key.mono ?_
  intro s hs x hxZ hxp
  have hx : x ∈ openComplement (KLOS.Link.redIdeal {p}) := bpDim_mem_openComplement p hp hxp
  obtain ⟨x', rfl⟩ : ∃ x' : D.X, (openComplement (KLOS.Link.redIdeal {p})).ι.base x' = x :=
    ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨i, hi⟩ := hs x' hxZ
  exact ⟨i, fun h => hi ((bpDim_zeroLocus_iff f L {p} m (s i) x').1 h)⟩

end KLOS.Link.Res.BP

end
