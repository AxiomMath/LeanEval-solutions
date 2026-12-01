module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.BertiniPoint.DimCount

set_option maxSynthPendingDepth 3

/-!
# A general tuple of `V_m(P)` misses a finite set of closed points off `P`

Variant of `general_tuple_misses_curve` (same proof) with `{p}` replaced by a finite `P` and the
curve by a finite set `N` of closed points disjoint from `P` (dimension `0`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Ample KLOS.Bertini
  Stacks.SectionsVanishingOnSubscheme

universe u

namespace KLOS.Link.Res.BP

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  (L : X.Modules) [IsInvertibleModule X L]

theorem general_tuple_misses_points [CharZero k] [IsProper f] [IsIntegral X]
    [IsLocallyNoetherian X] (hL : Scheme.Modules.IsAmple X L) (P N : Set X)
    (hNf : N.Finite) (hNc : ∀ x ∈ N, IsClosed {x}) (hPf : P.Finite) (hPc : ∀ x ∈ P, IsClosed {x})
    (hNP : Disjoint N P) (c : ℕ) (hc : 1 ≤ c) :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ [FiniteDimensional k (VPs f L P m)],
      IsGeneral (k := k) (V := Fin c → VPs f L P m) (fun s =>
        ∀ x ∈ N, ∃ i, x ∉ KLOS.Bertini.zeroLocus (tensorPowModule X L m) (sec (s i))) := by
  obtain ⟨m₀, hm₀⟩ := bpDim_generates f L hL P
  refine ⟨m₀, fun m hm _ => ?_⟩
  have hgen := hm₀ m hm
  let D := familyDivisors k f (KLOS.Link.redIdeal P) (L := L) m
  haveI : LocallyOfFiniteType D.toBase := bpDim_locallyOfFiniteType f (KLOS.Link.redIdeal P)
  haveI : CompactSpace D.X := bpDim_compactSpace f (KLOS.Link.redIdeal P)
  let Z' : Set D.X := (openComplement (KLOS.Link.redIdeal P)).ι.base ⁻¹' N
  have hNcl : IsClosed N := by simpa using hNf.isClosed_biUnion (fun x hx => hNc x hx)
  have hZ' : IsClosed Z' := hNcl.preimage (openComplement (KLOS.Link.redIdeal P)).ι.continuous
  have hd : topologicalKrullDim Z' ≤ ((0 : ℕ) : WithBot ℕ∞) := by
    refine (bpDim_dim_preimage_le (KLOS.Link.redIdeal P) N).trans ?_
    haveI : Finite N := hNf.to_subtype
    haveI : T1Space N := ⟨fun x => by
      have : IsClosed ((↑) ⁻¹' {x.1} : Set N) := (hNc x x.2).preimage continuous_subtype_val
      convert this using 1
      ext y; simp [Subtype.ext_iff]⟩
    haveI : DiscreteTopology N := inferInstance
    exact_mod_cast topologicalKrullDim_zero_of_discreteTopology N
  have key := bpDim_isGeneral_divisorSet D hgen Z' hZ' hd c (by omega)
  refine key.mono ?_
  intro s hs x hxN
  have hx : x ∈ openComplement (KLOS.Link.redIdeal P) := by
    show x ∉ ((KLOS.Link.redIdeal P).support : Set X)
    unfold KLOS.Link.redIdeal
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    have hPcl : IsClosed P := by simpa using hPf.isClosed_biUnion (fun x hx => hPc x hx)
    simpa [hPcl.closure_eq] using Set.disjoint_left.1 hNP hxN
  obtain ⟨x', rfl⟩ : ∃ x' : D.X, (openComplement (KLOS.Link.redIdeal P)).ι.base x' = x :=
    ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨i, hi⟩ := hs x' hxN
  exact ⟨i, fun h => hi ((bpDim_zeroLocus_iff f L P m (s i) x').1 h)⟩

end KLOS.Link.Res.BP

end
