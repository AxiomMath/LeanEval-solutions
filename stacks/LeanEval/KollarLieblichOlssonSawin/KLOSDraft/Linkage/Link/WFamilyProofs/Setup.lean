module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.LisciWiring
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.BertiniPoint.DimCountGeom
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.BertiniPoint.DimCountChart

set_option maxSynthPendingDepth 3

/-!
# Setup for `L-8.8.4`: general tuples in `V_m(P)` miss `Z ∖ P`, and give `L`-iscis

* `general_tuple_misses`: if `dim Z < c`, a general `c`-tuple of sections of `V_m(P)` has no common
  zero on `Z ∖ P` (generalises `BP.general_tuple_misses_curve`).
* `lisci_of_tuple`: a tuple of sections cutting out an irreducible `r`-dimensional locus defines an
  `L`-isci.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs KLOS.Bertini
  Stacks.SectionsVanishingOnSubscheme

universe u

namespace KLOS.Link.WF

open KLOS.Link KLOS.Link.Res KLOS.Link.Res.BP

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  (L : X.Modules) [IsInvertibleModule X L]

/-- A point outside a finite set `P` of closed points lies in the open complement of `redIdeal P`. -/
theorem mem_openComplement_of_notMem (P : Set X) (hPf : P.Finite) (hPc : ∀ x ∈ P, IsClosed {x})
    {x : X} (hx : x ∉ P) : x ∈ openComplement (redIdeal P) := by
  have hPcl : IsClosed P := by
    have : P = ⋃ x ∈ P, {x} := (Set.biUnion_of_singleton _).symm
    rw [this]
    exact hPf.isClosed_biUnion hPc
  show x ∉ ((redIdeal P).support : Set X)
  unfold redIdeal
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
  simpa [hPcl.closure_eq] using hx

/-- A general `c`-tuple of sections vanishing on `P` has no common zero on `Z ∖ P`, if
`dim Z < c`. -/
theorem general_tuple_misses [CharZero k] [IsProper f] [IsIntegral X]
    [IsLocallyNoetherian X] (hL : Scheme.Modules.IsAmple X L) (P : Set X) (hPf : P.Finite)
    (hPc : ∀ x ∈ P, IsClosed {x}) (Z : Set X) (hZ : IsClosed Z) {d : ℕ}
    (hd : topologicalKrullDim Z ≤ d) (c : ℕ) (hdc : d < c) :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ [FiniteDimensional k (VPs f L P m)],
      IsGeneral (k := k) (V := Fin c → VPs f L P m) (fun s =>
        ∀ x ∈ Z, x ∉ P → ∃ i, x ∉ KLOS.Bertini.zeroLocus (tensorPowModule X L m) (sec (s i))) := by
  obtain ⟨m₀, hm₀⟩ := bpDim_generates f L hL P
  refine ⟨m₀, fun m hm _ => ?_⟩
  have hgen := hm₀ m hm
  let D := familyDivisors k f (KLOS.Link.redIdeal P) (L := L) m
  haveI : LocallyOfFiniteType D.toBase := bpDim_locallyOfFiniteType f (KLOS.Link.redIdeal P)
  haveI : CompactSpace D.X := bpDim_compactSpace f (KLOS.Link.redIdeal P)
  let Z' : Set D.X := (openComplement (KLOS.Link.redIdeal P)).ι.base ⁻¹' Z
  have hZ' : IsClosed Z' := hZ.preimage (openComplement (KLOS.Link.redIdeal P)).ι.continuous
  have hd' : topologicalKrullDim Z' ≤ d := (bpDim_dim_preimage_le (KLOS.Link.redIdeal P) Z).trans hd
  have key := bpDim_isGeneral_divisorSet D hgen Z' hZ' hd' c hdc
  refine key.mono ?_
  intro s hs x hxZ hxP
  have hx : x ∈ openComplement (KLOS.Link.redIdeal P) := mem_openComplement_of_notMem P hPf hPc hxP
  obtain ⟨x', rfl⟩ : ∃ x' : D.X, (openComplement (KLOS.Link.redIdeal P)).ι.base x' = x :=
    ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨i, hi⟩ := hs x' hxZ
  exact ⟨i, fun h => hi ((bpDim_zeroLocus_iff f L P m (s i) x').1 h)⟩

/-- A tuple of `n - r` sections of `L^a` (`a ≥ 1`) vanishing on `P`, each cutting out a prime divisor,
with irreducible `r`-dimensional common zero locus, gives an `L`-isci. -/
theorem lisci_of_tuple [IsIntegral X] [IsLocallyNoetherian X] {n r : ℕ} (h : Hr X k f n r)
    {H₀ : CodimOne X} (hL : IsAmple X L) (hQL : InQL L H₀) (P : Set X) (a : ℕ) (ha : 1 ≤ a)
    (s : Fin (n - r) → VP f L P a)
    (hs : (∃ H : Fin (n - r) → CodimOne X,
        ∀ i, PD (H i) = KLOS.Bertini.zeroLocus (tensorPowModule X L a) (sec (s i))) ∧
      IsIrreducible (tupleLocus f L s) ∧
      topologicalKrullDim (tupleLocus f L s) = ((n - (n - r) : ℕ) : WithBot ℕ∞)) :
    IsLisci (saOf X) n r H₀ (tupleLocus f L s) := by
  obtain ⟨⟨H, hH⟩, hirr, hdim⟩ := hs
  have hr1 : r < n := by have := h.lt; omega
  have hT : tupleLocus f L s = ⋂ i, PD (H i) := by
    simp only [tupleLocus, hH]
  refine ⟨?_, hirr, ?_, H, fun i => ?_, hT⟩
  · rw [hT]
    exact isClosed_iInter fun i => isClosed_closure
  · rw [hdim, Nat.sub_sub_self hr1.le]
  · rw [sa_iff_inQL h.np L hL hQL]
    refine ⟨a, by omega, KLOS.Bertini.sec (s i), ?_⟩
    rw [← zeroLocus_eq_compl_nonvanishing, hH]

end KLOS.Link.WF

end
