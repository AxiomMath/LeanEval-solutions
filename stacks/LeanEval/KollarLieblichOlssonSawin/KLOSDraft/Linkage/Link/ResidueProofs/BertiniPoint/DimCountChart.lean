module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.BertiniPoint.DimCountSpec
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniChartAlgebra
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniCommonZeroSet
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniGeneratingSystem

set_option maxSynthPendingDepth 3

/-!
# The dimension count on the charts of a `FamilyDivisors` situation

`D` a Bertini situation (`Stacks.Bertini.FamilyDivisors`: `X/k` with an invertible `L`, a
finite-dimensional `V` and `ψ : V → Γ(L)`) whose sections generate `L` (`D.Generates`) and `Z ⊂ X`
closed of topological dimension `≤ d`.  On a trivialising affine chart `U` the section `ψ(w)` is the
function `chartFunction w ∈ Γ(U,𝒪)` (`k`-linear in `w`), its zero set is the set of primes
containing it (`mem_divisorSet_iff`), and generation says that no prime of `Γ(U,𝒪)` contains all of
them.  Hence `bpDim_isGeneral_prime_avoid` applies to `T = Z ∩ U ⊂ Spec Γ(U,𝒪)`: for `c > d` a general
`c`-tuple of vectors has no common zero on `Z ∩ U`.  Finitely many charts cover the quasi-compact `X`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory KLOS.Bertini Stacks.Bertini Stacks.Bertini.FamilyDivisors

universe u

namespace KLOS.Link.Res.BP

/-- Chart-wise statement: a general `c`-tuple has no common zero on `Z ∩ U`. -/
theorem bpDim_chart_isGeneral (D : FamilyDivisors.{u, u}) [LocallyOfFiniteType D.toBase]
    (hD : D.Generates) (ch : D.Chart) (Z : Set D.X) (hZ : IsClosed Z) {d : ℕ}
    (hd : topologicalKrullDim Z ≤ d) (c : ℕ) (hdc : d < c) :
    IsGeneral (k := D.k) (V := Fin c → D.V)
      (fun s => ∀ x ∈ Z, x ∈ ch.U → ∃ i, x ∉ D.divisorSet (s i)) :=
  by
  classical
  letI : Algebra D.k Γ(ch.U.toScheme, ⊤) := chartAlgebra ch.U
  haveI : Algebra.FiniteType D.k Γ(ch.U.toScheme, ⊤) :=
    RingHom.finiteType_algebraMap.mp (finiteType_chartRingHom ch.U)
  let φ : D.V →ₗ[D.k] Γ(ch.U.toScheme, ⊤) :=
    { toFun := chartFunction ch.triv
      map_add' := chartFunction_add ch.triv
      map_smul' := fun a w => by
        show chartFunction ch.triv (a • w) = a • chartFunction ch.triv w
        rw [chartFunction_smul, Algebra.smul_def]
        rfl }
  let e := ch.U.toScheme.isoSpec.hom.homeomorph
  let g : PrimeSpectrum Γ(ch.U.toScheme, ⊤) → D.X := fun 𝔭 => ch.U.ι.base (e.symm 𝔭)
  have hg : Topology.IsInducing g :=
    ch.U.ι.isOpenEmbedding.isInducing.comp e.symm.isInducing
  let T : Set (PrimeSpectrum Γ(ch.U.toScheme, ⊤)) := g ⁻¹' Z
  have hT : IsClosed T := hZ.preimage hg.continuous
  have hdT : topologicalKrullDim T ≤ d := (hg.restrictPreimage Z).topologicalKrullDim_le.trans hd
  have hmem : ∀ (w : D.V) (x : ch.U.toScheme),
      ch.U.ι.base x ∈ D.divisorSet w ↔ φ w ∈ (e x).asIdeal := by
    intro w x
    rw [mem_divisorSet_iff ch.triv w x, ← Scheme.toSpecΓ_preimage_zeroLocus]
    show _ ↔ _
    change (ch.U.toScheme.toSpecΓ x : PrimeSpectrum Γ(ch.U.toScheme, ⊤)) ∈
      PrimeSpectrum.zeroLocus {chartFunction ch.triv w} ↔ φ w ∈ (e x).asIdeal
    exact (PrimeSpectrum.mem_zeroLocus _ _).trans (Set.singleton_subset_iff.trans Iff.rfl)
  have hgen : ∀ 𝔭 ∈ T, ∃ v, φ v ∉ 𝔭.asIdeal := by
    intro 𝔭 _
    have h0 := D.commonZeroSet_eq_empty_of_generates hD
    have : g 𝔭 ∉ D.commonZeroSet := by rw [h0]; exact Set.notMem_empty _
    simp only [commonZeroSet, Set.mem_iInter, not_forall] at this
    obtain ⟨w, hw⟩ := this
    refine ⟨w, fun h => hw ?_⟩
    have h1 : (e (e.symm 𝔭)).asIdeal = 𝔭.asIdeal :=
      congrArg PrimeSpectrum.asIdeal (e.apply_symm_apply 𝔭)
    rw [show g 𝔭 = ch.U.ι.base (e.symm 𝔭) from rfl, hmem, h1]
    exact h
  refine (bpDim_isGeneral_prime_avoid φ T hT hdT hgen c hdc).mono ?_
  intro s hs x hxZ hxU
  obtain ⟨x', rfl⟩ : ∃ x' : ch.U.toScheme, ch.U.ι.base x' = x := by
    have : x ∈ Set.range ch.U.ι.base := by rw [Scheme.Opens.range_ι]; exact hxU
    exact this
  obtain ⟨i, hi⟩ := hs (e x') (by
    show g (e x') ∈ Z
    simpa [g] using hxZ)
  exact ⟨i, fun h => hi ((hmem _ _).1 h)⟩

/-- A general `c`-tuple of vectors (`c > dim Z`) has no common zero on `Z`. -/
theorem bpDim_isGeneral_divisorSet (D : FamilyDivisors.{u, u}) [LocallyOfFiniteType D.toBase]
    [CompactSpace D.X] (hD : D.Generates) (Z : Set D.X) (hZ : IsClosed Z) {d : ℕ}
    (hd : topologicalKrullDim Z ≤ d) (c : ℕ) (hdc : d < c) :
    IsGeneral (k := D.k) (V := Fin c → D.V)
      (fun s => ∀ x ∈ Z, ∃ i, x ∉ D.divisorSet (s i)) := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun ch : D.Chart => (ch.U : Set D.X))
    (fun ch => ch.U.isOpen) (by
      intro x _
      obtain ⟨ch, -, hx⟩ := D.exists_chart_le ⊤ x trivial
      exact Set.mem_iUnion.2 ⟨ch, hx⟩)
  have hfin : IsGeneral (k := D.k) (V := Fin c → D.V) (fun s => ∀ ch : t,
      ∀ x ∈ Z, x ∈ (ch : D.Chart).U → ∃ i, x ∉ D.divisorSet (s i)) :=
    IsGeneral.forall_finite fun ch => bpDim_chart_isGeneral D hD ch Z hZ hd c hdc
  refine hfin.mono fun s hs x hx => ?_
  have hx' := ht (Set.mem_univ x)
  obtain ⟨ch, hch, hxc⟩ := Set.mem_iUnion₂.1 hx'
  exact hs ⟨ch, hch⟩ x hx hxc

end KLOS.Link.Res.BP

end
