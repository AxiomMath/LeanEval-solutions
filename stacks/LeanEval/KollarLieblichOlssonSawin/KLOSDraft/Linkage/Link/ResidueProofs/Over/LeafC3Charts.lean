module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.LeafCAlg

set_option maxSynthPendingDepth 3

/-!
# Leaf C3, abstract chart combination (book 10.2.7 + 10.2.8)

A *pair chart* on a topological space `Y` (a scheme, in the application `Y = X_K ×_X X_K`) for two
families of subsets `E₁ v, E₂ v ⊆ Y` (`v ∈ V`; in the application `E_i v` is the preimage under the
`i`-th projection of the zero locus of the section `v`) inside an open set `U ⊆ Y` is an open
embedding `Spec A ↪ Y` with image in `U`, `A` a finitely generated `k`-algebra, together with
`k`-linear maps `φ₁ φ₂ : V → A` such that `y ∈ E_i v ↔ φ_i v ∈ 𝔭_y` and such that at every point
the `2 × 2` minors of `(φ₁, φ₂)` do not all vanish.

`isGeneral_of_pairCharts`: if `U` is compact, covered by the images of pair charts, and
`dim Y ≤ d < 2c`, then for general `s ∈ V^c` and every `y ∈ U` some `s_i` has `y ∉ E₁ (s_i)` or
`y ∉ E₂ (s_i)`.  This follows from the algebraic core `bpDim2_isGeneral_prime_avoid`.
-/

@[expose] public noncomputable section

open KLOS.Bertini KLOS.Link.Res.BP

universe u

namespace KLOS.Link.Res.C3

/-- A pair chart (see the module docstring). -/
structure PairChart (k : Type u) [Field k] (V : Type u) [AddCommGroup V] [Module k V]
    {Y : Type*} [TopologicalSpace Y] (E₁ E₂ : V → Set Y) (U : Set Y) where
  /-- the finitely generated `k`-algebra -/
  A : Type u
  [commRing : CommRing A]
  [algebra : Algebra k A]
  [finiteType : Algebra.FiniteType k A]
  /-- the open embedding `Spec A ↪ Y` -/
  g : PrimeSpectrum A → Y
  isOpenEmbedding : Topology.IsOpenEmbedding g
  range_subset : Set.range g ⊆ U
  φ₁ : V →ₗ[k] A
  φ₂ : V →ₗ[k] A
  mem₁ : ∀ (𝔭 : PrimeSpectrum A) (v : V), g 𝔭 ∈ E₁ v ↔ φ₁ v ∈ 𝔭.asIdeal
  mem₂ : ∀ (𝔭 : PrimeSpectrum A) (v : V), g 𝔭 ∈ E₂ v ↔ φ₂ v ∈ 𝔭.asIdeal
  rank : ∀ 𝔭 : PrimeSpectrum A, ∃ v w, φ₁ v * φ₂ w - φ₁ w * φ₂ v ∉ 𝔭.asIdeal

attribute [instance] PairChart.commRing PairChart.algebra PairChart.finiteType

/-- A single chart gives a general statement (apply the two-row algebraic core). -/
theorem PairChart.isGeneral {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {Y : Type*} [TopologicalSpace Y] {E₁ E₂ : V → Set Y} {U : Set Y}
    (ch : PairChart k V E₁ E₂ U) {d : ℕ} (hd : topologicalKrullDim Y ≤ d) (c : ℕ)
    (hdc : d < 2 * c) :
    IsGeneral (k := k) (V := Fin c → V)
      (fun s => ∀ y ∈ Set.range ch.g, ∃ i, y ∉ E₁ (s i) ∨ y ∉ E₂ (s i)) := by
  have hT : topologicalKrullDim (Set.univ : Set (PrimeSpectrum ch.A)) ≤ d := by
    refine le_trans ?_ hd
    exact (Topology.IsInducing.subtypeVal.topologicalKrullDim_le).trans
      ch.isOpenEmbedding.isInducing.topologicalKrullDim_le
  refine (bpDim2_isGeneral_prime_avoid ch.φ₁ ch.φ₂ Set.univ isClosed_univ hT
    (fun 𝔭 _ => ch.rank 𝔭) c hdc).mono ?_
  rintro s hs _ ⟨𝔭, rfl⟩
  obtain ⟨i, hi⟩ := hs 𝔭 trivial
  refine ⟨i, ?_⟩
  rcases hi with hi | hi
  · exact Or.inl fun h => hi ((ch.mem₁ 𝔭 _).1 h)
  · exact Or.inr fun h => hi ((ch.mem₂ 𝔭 _).1 h)

/-- A compact set covered by the images of pair charts: general tuples avoid the common
vanishing at both points. -/
theorem isGeneral_of_pairCharts {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {Y : Type*} [TopologicalSpace Y] {E₁ E₂ : V → Set Y} {U : Set Y}
    (hU : IsCompact U) (hcov : ∀ y ∈ U, ∃ ch : PairChart k V E₁ E₂ U, y ∈ Set.range ch.g)
    {d : ℕ} (hd : topologicalKrullDim Y ≤ d) (c : ℕ) (hdc : d < 2 * c) :
    IsGeneral (k := k) (V := Fin c → V)
      (fun s => ∀ y ∈ U, ∃ i, y ∉ E₁ (s i) ∨ y ∉ E₂ (s i)) := by
  choose ch hch using hcov
  obtain ⟨t, htc⟩ := hU.elim_nhds_subcover' (fun y hy => Set.range (ch y hy).g)
    (fun y hy => (ch y hy).isOpenEmbedding.isOpen_range.mem_nhds (hch y hy))
  have hfin : IsGeneral (k := k) (V := Fin c → V) (fun s => ∀ z : (t : Set U),
      ∀ y ∈ Set.range (ch z.1.1 z.1.2).g, ∃ i, y ∉ E₁ (s i) ∨ y ∉ E₂ (s i)) :=
    IsGeneral.forall_finite fun z => (ch z.1.1 z.1.2).isGeneral hd c hdc
  refine hfin.mono fun s hs y hy => ?_
  obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.1 (htc hy)
  exact hs ⟨z, hz⟩ y hyz

/-- Elementary algebra behind the rank condition: if `φ₁, φ₂` are semilinear for two ring maps
`σ₁, σ₂ : K → A` which differ modulo the prime `𝔭`, and `φ₁ v, φ₂ w ∉ 𝔭`, then some `2 × 2`
minor of `(φ₁, φ₂)` is not in `𝔭`. -/
theorem rank_of_semilinear {K A V : Type*} [Field K] [CommRing A] [AddCommGroup V] [Module K V]
    (𝔭 : Ideal A) [𝔭.IsPrime] (σ₁ σ₂ : K →+* A) (φ₁ φ₂ : V → A)
    (h₁ : ∀ (c : K) v, φ₁ (c • v) = σ₁ c * φ₁ v) (h₂ : ∀ (c : K) v, φ₂ (c • v) = σ₂ c * φ₂ v)
    {v w : V} (hv : φ₁ v ∉ 𝔭) (hw : φ₂ w ∉ 𝔭) (hσ : ∃ c, σ₁ c - σ₂ c ∉ 𝔭) :
    ∃ v w, φ₁ v * φ₂ w - φ₁ w * φ₂ v ∉ 𝔭 := by
  by_contra H
  push Not at H
  obtain ⟨c, hc⟩ := hσ
  have m0 := H v w
  have m1 := H (c • v) w
  rw [h₁, h₂] at m1
  have : (σ₁ c - σ₂ c) * (φ₁ v * φ₂ w) ∈ 𝔭 := by
    have := 𝔭.sub_mem m1 (𝔭.mul_mem_left (σ₂ c) m0)
    convert this using 1
    ring
  rcases (Ideal.IsPrime.mem_or_mem inferInstance this) with h | h
  · exact hc h
  · rcases (Ideal.IsPrime.mem_or_mem inferInstance h) with h | h
    · exact hv h
    · exact hw h

/-- Transport of a pair chart along an open embedding `ι : S → Y` whose image is `U`. -/
def PairChart.comap {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]
    {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y] {E₁ E₂ : V → Set S}
    {E₁' E₂' : V → Set Y} (ι : S → Y) (hι : Topology.IsOpenEmbedding ι) {U : Set Y}
    (hU : Set.range ι ⊆ U)
    (h₁ : ∀ v s, ι s ∈ E₁' v ↔ s ∈ E₁ v) (h₂ : ∀ v s, ι s ∈ E₂' v ↔ s ∈ E₂ v)
    (ch : PairChart k V E₁ E₂ Set.univ) : PairChart k V E₁' E₂' U where
  A := ch.A
  commRing := ch.commRing
  algebra := ch.algebra
  finiteType := ch.finiteType
  g := ι ∘ ch.g
  isOpenEmbedding := hι.comp ch.isOpenEmbedding
  range_subset := by
    rintro _ ⟨𝔭, rfl⟩
    exact hU ⟨ch.g 𝔭, rfl⟩
  φ₁ := ch.φ₁
  φ₂ := ch.φ₂
  mem₁ := fun 𝔭 v => (h₁ v (ch.g 𝔭)).trans (ch.mem₁ 𝔭 v)
  mem₂ := fun 𝔭 v => (h₂ v (ch.g 𝔭)).trans (ch.mem₂ 𝔭 v)
  rank := ch.rank

theorem PairChart.comap_g {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]
    {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y] {E₁ E₂ : V → Set S}
    {E₁' E₂' : V → Set Y} (ι : S → Y) (hι : Topology.IsOpenEmbedding ι) {U : Set Y}
    (hU : Set.range ι ⊆ U)
    (h₁ : ∀ v s, ι s ∈ E₁' v ↔ s ∈ E₁ v) (h₂ : ∀ v s, ι s ∈ E₂' v ↔ s ∈ E₂ v)
    (ch : PairChart k V E₁ E₂ Set.univ) :
    (PairChart.comap ι hι hU h₁ h₂ ch).g = ι ∘ ch.g := rfl

end KLOS.Link.Res.C3

end
