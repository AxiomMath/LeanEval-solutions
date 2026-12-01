module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.BertiniPoint.Jets
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.BertiniPoint.DimCountChart
public import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingFamilyDivisors

set_option maxSynthPendingDepth 3

/-!
# Bridges from `X`, `V_m({p})` to the Bertini situation `familyDivisors` on `X ∖ {p}`

`D = familyDivisors k f (redIdeal {p}) m` has scheme the open complement `X ∖ {p}`, linear system
`V_m({p})`, line bundle `L^m|_{X∖p}`.  Needed to apply `bpDim_isGeneral_divisorSet`:

* `bpDim_generates` : for `m ≥ m₀` (Stacks 0FD5, `exists_bound_generatesOffSupport`) the germs of
  `V_m(P)` span the stalks of `L^m` on `X ∖ P`, i.e. `D.Generates`.
* `bpDim_zeroLocus_iff` : `ι x ∈ zeroLocus L^m (sec s) ↔ x ∈ D.divisorSet s` — zero schemes commute
  with restriction to an open (`Stacks.Divisors.zeroScheme_pullback`).
* `bpDim_dim_preimage_le` : preimage of `Z` in the open `X ∖ {p}` has topological dimension `≤ dim Z`.
* instances: `D.toBase` locally of finite type, `D.X` compact (a proper scheme over a field is
  noetherian; the open complement of a closed point in a noetherian space is compact).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Ample Stacks.SectionsVanishingOnSubscheme KLOS.Bertini
  Stacks.Bertini

universe u

namespace KLOS.Link.Res.BP

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  (L : X.Modules) [IsInvertibleModule X L]

theorem bpDim_generates [IsProper f] (hL : Scheme.Modules.IsAmple X L) (P : Set X) :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ [FiniteDimensional k (VPs f L P m)],
      (familyDivisors k f (KLOS.Link.redIdeal P) (L := L) m).Generates :=
  by
  obtain ⟨m₀, hm₀⟩ := exists_bound_generatesOffSupport k f (KLOS.Link.redIdeal P) L
    ((Stacks.AmpleBridge.isAmple_iff_isAmple X L).2 hL)
  refine ⟨m₀, fun m hm _ => ?_⟩
  have h := hm₀ m hm
  refine Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem _ fun x => ?_
  obtain ⟨v, hv⟩ := Stacks.StalkwiseGeneration.exists_mem_nvOpen_of_span_eq_top
    (tensorPowModule X L m)
    (fun v : vanishingSections k f (KLOS.Link.redIdeal P) L m =>
      (v : Stacks.Bertini.globalSections k f (tensorPowModule X L m)))
    ((openComplement (KLOS.Link.redIdeal P)).ι.base x) (h _ x.2)
  exact ⟨v, (nvOpen_restrictSection (KLOS.Link.redIdeal P) _).ge hv⟩

theorem bpDim_zeroLocus_iff (P : Set X) (m : ℤ) [FiniteDimensional k (VPs f L P m)]
    (s : VPs f L P m) (x : (openComplement (KLOS.Link.redIdeal P)).toScheme) :
    (openComplement (KLOS.Link.redIdeal P)).ι.base x ∈
        KLOS.Bertini.zeroLocus (tensorPowModule X L m) (sec s) ↔
      x ∈ (familyDivisors k f (KLOS.Link.redIdeal P) (L := L) m).divisorSet s :=
  by
  have hc : (Stacks.Divisors.zeroScheme X (tensorPowModule X L m) (sec s)).comap
      (openComplement (KLOS.Link.redIdeal P)).ι =
      (familyDivisors k f (KLOS.Link.redIdeal P) (L := L) m).divisor s :=
    (Stacks.Divisors.zeroScheme_pullback (openComplement (KLOS.Link.redIdeal P)).ι
      (tensorPowModule X L m) (sec s)).symm
  show _ ∈ (Stacks.Divisors.zeroScheme X (tensorPowModule X L m) (sec s)).support ↔
    x ∈ ((familyDivisors k f (KLOS.Link.redIdeal P) (L := L) m).divisor s).supportSet
  have hmem : x ∈ ((Stacks.Divisors.zeroScheme X (tensorPowModule X L m) (sec s)).comap
        (openComplement (KLOS.Link.redIdeal P)).ι).supportSet ↔
      (openComplement (KLOS.Link.redIdeal P)).ι.base x ∈
        (Stacks.Divisors.zeroScheme X (tensorPowModule X L m) (sec s)).supportSet := by
    rw [Scheme.IdealSheafData.mem_supportSet_iff_mem_support,
      Scheme.IdealSheafData.mem_supportSet_iff_mem_support, Scheme.IdealSheafData.support_comap]
    exact Iff.rfl
  refine Iff.trans (hmem.symm) ?_
  rw [hc]
  exact Iff.rfl

theorem bpDim_dim_preimage_le (I : X.IdealSheafData) (Z : Set X) :
    topologicalKrullDim ((openComplement I).ι.base ⁻¹' Z) ≤ topologicalKrullDim Z :=
  by
  have hι : Topology.IsInducing (openComplement I).ι.base :=
    (openComplement I).ι.isOpenEmbedding.isInducing
  exact (hι.restrictPreimage Z).topologicalKrullDim_le

theorem bpDim_locallyOfFiniteType [IsProper f] (I : X.IdealSheafData) :
    LocallyOfFiniteType ((openComplement I).ι ≫ f) :=
  by
  haveI : LocallyOfFiniteType f := inferInstance
  infer_instance

theorem bpDim_compactSpace [IsProper f] [IsLocallyNoetherian X] (I : X.IdealSheafData) :
    CompactSpace (openComplement I).toScheme :=
  by
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  haveI : IsNoetherian X := { }
  have : IsCompact ((openComplement I : X.Opens) : Set X) :=
    TopologicalSpace.NoetherianSpace.isCompact _
  exact isCompact_iff_compactSpace.1 this

/-- A point `x ≠ p` of the scheme `X` (`p` closed) lies in the open complement of `redIdeal {p}`. -/
theorem bpDim_mem_openComplement (p : X) (hp : IsClosed {p}) {x : X} (hx : x ≠ p) :
    x ∈ openComplement (KLOS.Link.redIdeal {p}) :=
  by
  show x ∉ ((KLOS.Link.redIdeal {p}).support : Set X)
  unfold KLOS.Link.redIdeal
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
  simpa [hp.closure_eq] using hx

end KLOS.Link.Res.BP

end
