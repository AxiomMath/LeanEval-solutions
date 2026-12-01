module

public import StacksFrontier.RingTheory.GeometricallyIntegral.FibreLocusBaseChangeDescent
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.IrredProofs.Shrinking
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.IrredProofs.Generic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.IrredProofs.Finite

set_option maxSynthPendingDepth 3

/-!
# Generic irreducibility of fibres: the commutative-algebra core (book 6.1.10)

Setting: `K` a field of characteristic `0` and finite type over `k`, `A ≤ B` finitely generated
`k`-subalgebras of `K` with `Frac B = K` and `Frac A = F` of transcendence degree one, `F`
algebraically closed in `K`. Then `K/F` is a regular extension (char `0`), so the generic fibre of
`Spec B → Spec A` is geometrically integral, and Stacks 0559 gives a dense open `D(a) ⊆ Spec A`
over which all fibres are irreducible. Consequently only finitely many height-one primes of `B`
lie over a nonzero prime `p` of `A` together with another height-one prime over the same `p`.
-/

@[expose] public noncomputable section

open Algebra

namespace KLOS.Irred

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- **Leaf Irr-1** (regularity of `K/F`). If `F ⊂ K` is algebraically closed in `K` and
`char = 0`, then `F ⊗_A B` (`= S⁻¹B`, `S = A ∖ 0`) is a geometrically irreducible `F`-algebra,
i.e. the generic fibre of `Spec B → Spec A` is geometrically irreducible; in the form needed for
Stacks 0559: the generic point lies in the geometrically irreducible fibre locus. -/
theorem generic_mem_geometricallyIrreducibleFibreLocus [CharZero k]
    (A B : Subalgebra k K) (hAB : A ≤ B) (F : IntermediateField k K)
    (hAF : A.toSubring ≤ F.toSubalgebra.toSubring)
    (hFrac : ∀ x ∈ F, ∃ a ∈ A, ∃ c ∈ A, c ≠ 0 ∧ x = a / c)
    (hBK : ∀ x : K, ∃ b ∈ B, ∃ c ∈ B, c ≠ 0 ∧ x = b / c)
    (hc : ∀ x : K, IsAlgebraic F x → x ∈ F) :
    letI : Algebra A B := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) ∈ Algebra.geometricallyIrreducibleFibreLocus A B :=
  generic_mem_aux A B hAB F hAF hFrac hBK hc


/-- `B` is of finite type over `A` when both are finitely generated `k`-subalgebras. -/
theorem finiteType_of_le (A B : Subalgebra k K) (hAB : A ≤ B) (hB : B.FG) :
    letI : Algebra A B := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
    Algebra.FiniteType A B := by
  letI : Algebra A B := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
  haveI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun x => rfl
  haveI : Algebra.FiniteType k B := ⟨(Subalgebra.fg_top B).mpr hB⟩
  exact Algebra.FiniteType.of_restrictScalars_finiteType k A B

/-- **Leaf Irr-2** (Stacks 0559, ring form; provided by `AlgebraicGeometry.geometricallyIrreducibleAfterShrinking`).
A finite-type algebra over a noetherian domain whose generic fibre is geometrically irreducible
has geometrically irreducible fibres over a nonempty basic open. -/
theorem exists_basicOpen_subset_locus (D T : Type u) [CommRing D] [IsDomain D] [IsNoetherianRing D]
    [CommRing T] [Algebra D T] [Algebra.FiniteType D T]
    (h : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum D) ∈ Algebra.geometricallyIrreducibleFibreLocus D T) :
    ∃ a : D, a ≠ 0 ∧ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum D)) ⊆
      Algebra.geometricallyIrreducibleFibreLocus D T :=
  exists_basicOpen_subset_locus_aux D T h

/-- **Leaf Irr-3a.** A finitely generated `k`-domain `A` with fraction field of transcendence
degree one over `k` has only finitely many nonzero primes containing a given nonzero element. -/
theorem finite_primes_containing (A : Subalgebra k K) (hA : A.FG) (F : IntermediateField k K)
    (hAF : A.toSubring ≤ F.toSubalgebra.toSubring)
    (hFrac : ∀ x ∈ F, ∃ a ∈ A, ∃ c ∈ A, c ≠ 0 ∧ x = a / c) (htr : Algebra.trdeg k F = 1)
    (a : A) (ha : a ≠ 0) :
    {p : Ideal A | p.IsPrime ∧ p ≠ ⊥ ∧ a ∈ p}.Finite :=
  finite_primes_containing_aux A hA F hAF hFrac htr a ha

/-- A height-one prime of `B` over a nonzero prime `p` of `A` is minimal over `pB`. -/
theorem mem_minimalPrimes_map (A B : Subalgebra k K) (hAB : A ≤ B)
    (p : Ideal A) (hp : p ≠ ⊥) (q : Ideal B) (hq : q.IsPrime) (h1 : Ideal.height q = 1)
    (hc : q.comap (Subalgebra.inclusion hAB) = p) :
    q ∈ (p.map (Subalgebra.inclusion hAB)).minimalPrimes := by
  refine ⟨⟨hq, ?_⟩, fun q' ⟨hq', hle⟩ hq'q => ?_⟩
  · rw [← hc]; exact Ideal.map_comap_le
  · by_contra hnot
    have hlt : q' < q := lt_of_le_of_ne hq'q (fun h => hnot (h ▸ le_rfl))
    have hbot : (⊥ : Ideal B) < q' := by
      obtain ⟨a, hap, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
      refine bot_lt_iff_ne_bot.mpr fun h => ?_
      have : Subalgebra.inclusion hAB a ∈ q' := hle (Ideal.mem_map_of_mem _ hap)
      rw [h, Ideal.mem_bot] at this
      exact ha0 (Subalgebra.inclusion_injective hAB (by simpa using this))
    have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hbot
    have h3 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    rw [h1] at h3
    have a : (1 : ℕ∞) ≤ Ideal.height q' :=
      le_trans (by simp) h2
    exact absurd ((add_le_add_left a 1).trans h3) (by norm_num)

/-- **Leaf Irr-3b.** Over a nonzero prime `p` of `A` there are only finitely many height-one
primes of `B` (they are minimal primes over `pB`, `B` noetherian). -/
theorem finite_heightOne_over (A B : Subalgebra k K) (hAB : A ≤ B) (hB : B.FG)
    (p : Ideal A) (hp : p ≠ ⊥) :
    {q : Ideal B | q.IsPrime ∧ Ideal.height q = 1 ∧ q.comap (Subalgebra.inclusion hAB) = p}.Finite := by
  haveI : Algebra.FiniteType k B := ⟨(Subalgebra.fg_top B).mpr hB⟩
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  exact (Ideal.finite_minimalPrimes_of_isNoetherianRing B (p.map (Subalgebra.inclusion hAB))).subset
    fun q ⟨hq, h1, hc⟩ => mem_minimalPrimes_map A B hAB p hp q hq h1 hc

/-- The homeomorphism of prime spectra induced by a ring isomorphism. -/
def specHomeo {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    PrimeSpectrum S ≃ₜ PrimeSpectrum R where
  toFun := PrimeSpectrum.comap e.toRingHom
  invFun := PrimeSpectrum.comap e.symm.toRingHom
  left_inv := fun q => by
    ext1; simp [PrimeSpectrum.comap, Ideal.comap_comap]
  right_inv := fun q => by
    ext1; simp [PrimeSpectrum.comap, Ideal.comap_comap]
  continuous_toFun := PrimeSpectrum.continuous_comap e.toRingHom
  continuous_invFun := PrimeSpectrum.continuous_comap e.symm.toRingHom

/-- **Leaf Irr-3c.** If the fibre of `B` over a nonzero prime `p` of `A` is irreducible, there is
at most one height-one prime of `B` over `p` (it is a minimal prime of `pB`). -/
theorem eq_of_mem_locus (A B : Subalgebra k K) (hAB : A ≤ B) (hB : B.FG)
    (p : PrimeSpectrum A) (hp : p.asIdeal ≠ ⊥)
    (hloc : letI : Algebra A B := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
      p ∈ Algebra.geometricallyIrreducibleFibreLocus A B)
    (q q' : Ideal B) (hq : q.IsPrime) (hq' : q'.IsPrime) (h1 : Ideal.height q = 1)
    (h1' : Ideal.height q' = 1) (hc : q.comap (Subalgebra.inclusion hAB) = p.asIdeal)
    (hc' : q'.comap (Subalgebra.inclusion hAB) = p.asIdeal) : q = q' := by
  letI : Algebra A B := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
  haveI := p.isPrime
  have hirrT := hloc p.asIdeal.ResidueField (Ideal.ker_algebraMap_residueField _)
  have hirr : IrreducibleSpace (PrimeSpectrum (p.asIdeal.Fiber B)) :=
    (specHomeo (Algebra.TensorProduct.comm A B p.asIdeal.ResidueField).toRingEquiv).irreducibleSpace_iff.mpr hirrT
  haveI := hirr
  let h := PrimeSpectrum.preimageHomeomorphFiber A B p
  let η := genericPoint (PrimeSpectrum (p.asIdeal.Fiber B))
  have hη : ∀ z, η ⤳ z := fun z => (genericPoint_spec _).specializes (Set.mem_univ z)
  let η' := h.symm η
  have key : ∀ (r : Ideal B) (hr : r.IsPrime), Ideal.height r = 1 →
      r.comap (Subalgebra.inclusion hAB) = p.asIdeal → r = (η'.1 : PrimeSpectrum B).asIdeal := by
    intro r hr hh hcr
    have hmem : (⟨r, hr⟩ : PrimeSpectrum B) ∈ PrimeSpectrum.comap (algebraMap A B) ⁻¹' {p} := by
      refine Set.mem_singleton_iff.mpr (PrimeSpectrum.ext ?_)
      exact hcr
    have h1 : η' ⤳ (⟨⟨r, hr⟩, hmem⟩ : ↥(PrimeSpectrum.comap (algebraMap A B) ⁻¹' {p})) := by
      have := (hη (h ⟨⟨r, hr⟩, hmem⟩)).map h.symm.continuous
      simpa [η'] using this
    have h2 : η'.1.asIdeal ≤ r :=
      (PrimeSpectrum.le_iff_specializes _ _).mpr
        ((Topology.IsInducing.subtypeVal).specializes_iff.mpr h1)
    have h3 : (p.asIdeal.map (Subalgebra.inclusion hAB)) ≤ η'.1.asIdeal := by
      rw [Ideal.map_le_iff_le_comap]
      exact le_of_eq (congrArg PrimeSpectrum.asIdeal η'.2).symm
    exact (le_antisymm ((mem_minimalPrimes_map A B hAB p.asIdeal hp r hr hh hcr).2
      ⟨η'.1.isPrime, h3⟩ h2) h2)
  rw [key q hq h1 hc, key q' hq' h1' hc']

/-- **Core algebraic statement of 6.1.10.** Only finitely many height-one primes `q` of `B` lie
over a nonzero prime of `A` over which there is another height-one prime. -/
theorem exists_finite_bad [CharZero k] (A B : Subalgebra k K) (hAB : A ≤ B) (hA : A.FG) (hB : B.FG)
    (F : IntermediateField k K) (hAF : A.toSubring ≤ F.toSubalgebra.toSubring)
    (hFrac : ∀ x ∈ F, ∃ a ∈ A, ∃ c ∈ A, c ≠ 0 ∧ x = a / c)
    (hBK : ∀ x : K, ∃ b ∈ B, ∃ c ∈ B, c ≠ 0 ∧ x = b / c) (htr : Algebra.trdeg k F = 1)
    (hc : ∀ x : K, IsAlgebraic F x → x ∈ F) :
    ∃ T : Set (Ideal B), T.Finite ∧ ∀ q q' : Ideal B, q.IsPrime → q'.IsPrime →
      Ideal.height q = 1 → Ideal.height q' = 1 → q ≠ q' →
      q.comap (Subalgebra.inclusion hAB) = q'.comap (Subalgebra.inclusion hAB) →
      q.comap (Subalgebra.inclusion hAB) ≠ ⊥ → q ∈ T := by
  letI : Algebra A B := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
  haveI : Algebra.FiniteType A B := finiteType_of_le A B hAB hB
  haveI : Algebra.FiniteType k A := ⟨(Subalgebra.fg_top A).mpr hA⟩
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨a, ha, hsub⟩ := exists_basicOpen_subset_locus A B
    (generic_mem_geometricallyIrreducibleFibreLocus A B hAB F hAF hFrac hBK hc)
  refine ⟨⋃ p ∈ {p : Ideal A | p.IsPrime ∧ p ≠ ⊥ ∧ a ∈ p},
    {q : Ideal B | q.IsPrime ∧ Ideal.height q = 1 ∧ q.comap (Subalgebra.inclusion hAB) = p},
    (finite_primes_containing A hA F hAF hFrac htr a ha).biUnion fun p hp =>
      finite_heightOne_over A B hAB hB p hp.2.1, ?_⟩
  intro q q' hq hq' h1 h1' hne hcomap hbot
  by_cases haq : a ∈ q.comap (Subalgebra.inclusion hAB)
  · exact Set.mem_biUnion (x := q.comap (Subalgebra.inclusion hAB))
      ⟨(Ideal.comap_isPrime _ _), hbot, haq⟩ ⟨hq, h1, rfl⟩
  · exact absurd (eq_of_mem_locus A B hAB hB ⟨_, Ideal.comap_isPrime _ _⟩ hbot
      (hsub (show (⟨_, Ideal.comap_isPrime _ _⟩ : PrimeSpectrum A) ∈ PrimeSpectrum.basicOpen a from haq))
      q q' hq hq' h1 h1' rfl hcomap.symm) hne

end KLOS.Irred

end
