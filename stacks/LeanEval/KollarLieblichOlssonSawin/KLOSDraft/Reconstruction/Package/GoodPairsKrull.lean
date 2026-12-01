module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ReducedDivN

set_option maxSynthPendingDepth 3

/-!
# Krull's height theorem for the base locus of two sections (KLOS 3.3.13)

Every irreducible component of `Z(f) ∩ Z(g)` has dimension `≥ dim X - 2`: at the generic point
`z` of the component, the stalk `𝒪_{X,z}` has dimension `≤ 2` by Krull's height theorem, since
`z` is a minimal prime over the two local equations of the sections; the dimension formula then
gives `dim X = trdeg κ(z) + dim 𝒪_{X,z} ≤ dim closure {z} + 2`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite KLOS.LeanEvalDefs

universe u

namespace KLOS

section Local

variable {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V)

theorem support_iff_ideal_le (I : X.IdealSheafData) (y : V) :
    (y : X) ∈ I.support ↔ I.ideal ⟨V, hV⟩ ≤ (hV.primeIdealOf y).asIdeal := by
  rw [← Scheme.IdealSheafData.mem_supportSet_iff_mem_support,
    Scheme.IdealSheafData.mem_supportSet_iff_of_mem (U := ⟨V, hV⟩) y.2, Scheme.mem_zeroLocus_iff]
  constructor
  · intro h f hf
    by_contra hfn
    exact h f hf ((mem_basicOpen_iff_notMem_primeIdealOf hV f y).2 hfn)
  · intro h f hf hmem
    exact ((mem_basicOpen_iff_notMem_primeIdealOf hV f y).1 hmem) (h hf)

theorem exists_point_primeIdealOf (Q : PrimeSpectrum Γ(X, V)) : ∃ y : V, hV.primeIdealOf y = Q := by
  have hy : hV.fromSpec (Q : ↥(Spec Γ(X, V))) ∈ V := by
    have : hV.fromSpec (Q : ↥(Spec Γ(X, V))) ∈ Set.range hV.fromSpec := ⟨_, rfl⟩
    rwa [hV.range_fromSpec] at this
  refine ⟨⟨hV.fromSpec (Q : ↥(Spec Γ(X, V))), hy⟩, ?_⟩
  apply hV.isOpenImmersion_fromSpec.base_open.injective
  exact hV.fromSpec_primeIdealOf ⟨hV.fromSpec (Q : ↥(Spec Γ(X, V))), hy⟩

end Local

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- Krull's height theorem for a point which is minimal in the common zero locus of two
sections of an invertible module. -/
theorem ringKrullDim_stalk_le_two (M : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M]
    [Stacks.Ample.IsInvertibleModule X M] (s t : Γ(M, ⊤)) (z : X)
    (hz : z ∈ (zeroScheme X M s).support ∧ z ∈ (zeroScheme X M t).support)
    (hmin : ∀ z' : X, z' ⤳ z → z' ∈ (zeroScheme X M s).support →
      z' ∈ (zeroScheme X M t).support → z' = z) :
    ringKrullDim (X.presheaf.stalk z) ≤ 2 := by
  classical
  obtain ⟨V, hV, hzV, -, ⟨τ⟩⟩ := Stacks.AmpleTheory.exists_affineOpen_trivialization M
    (x := z) (U := ⊤) trivial
  have hs := Stacks.Divisors.zeroScheme_ideal_of_trivialization X M s ⟨V, hV⟩ (τ.θ V (𝟙 V))
    (Stacks.NonvanishingOpen.trivTop τ s) rfl
  have ht := Stacks.Divisors.zeroScheme_ideal_of_trivialization X M t ⟨V, hV⟩ (τ.θ V (𝟙 V))
    (Stacks.NonvanishingOpen.trivTop τ t) rfl
  set a := Stacks.NonvanishingOpen.trivTop τ s
  set b := Stacks.NonvanishingOpen.trivTop τ t
  haveI : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  let P := hV.primeIdealOf ⟨z, hzV⟩
  have haP : a ∈ P.asIdeal := by
    have : Ideal.span {a} ≤ P.asIdeal := by
      rw [← hs]; exact (support_iff_ideal_le hV _ ⟨z, hzV⟩).1 hz.1
    exact this (Ideal.subset_span rfl)
  have hbP : b ∈ P.asIdeal := by
    have : Ideal.span {b} ≤ P.asIdeal := by
      rw [← ht]; exact (support_iff_ideal_le hV _ ⟨z, hzV⟩).1 hz.2
    exact this (Ideal.subset_span rfl)
  have hmem : P.asIdeal ∈ (Ideal.span (↑({a, b} : Finset Γ(X, V)) : Set Γ(X, V))).minimalPrimes := by
    refine ⟨⟨P.isPrime, ?_⟩, ?_⟩
    · rw [Ideal.span_le]
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> assumption
    · rintro Q ⟨hQprime, hQle⟩ hQP
      have haQ : a ∈ Q := hQle (Ideal.subset_span (by simp))
      have hbQ : b ∈ Q := hQle (Ideal.subset_span (by simp))
      obtain ⟨y, hy⟩ := exists_point_primeIdealOf hV ⟨Q, hQprime⟩
      have hys : (y : X) ∈ (zeroScheme X M s).support := by
        rw [support_iff_ideal_le hV, hs, hy, Ideal.span_le]
        intro x hx; rw [Set.mem_singleton_iff.1 hx]; exact haQ
      have hyt : (y : X) ∈ (zeroScheme X M t).support := by
        rw [support_iff_ideal_le hV, ht, hy, Ideal.span_le]
        intro x hx; rw [Set.mem_singleton_iff.1 hx]; exact hbQ
      have hspec : (y : X) ⤳ z := by
        have h1 : (⟨Q, hQprime⟩ : PrimeSpectrum Γ(X, V)) ⤳ P := (PrimeSpectrum.le_iff_specializes _ _).1 hQP
        have h2 := h1.map hV.fromSpec.continuous
        rw [← hy, hV.fromSpec_primeIdealOf] at h2
        simpa [P, hV.fromSpec_primeIdealOf] using h2
      have hyz : (y : X) = z := hmin y hspec hys hyt
      have : y = ⟨z, hzV⟩ := Subtype.ext hyz
      rw [this] at hy
      exact (congrArg (fun q : PrimeSpectrum Γ(X, V) => q.asIdeal) hy).le
  have hh := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmem
  rw [hV.ringKrullDim_stalk_eq_height z hzV]
  have : (({a, b} : Finset Γ(X, V)).card : ℕ∞) ≤ 2 := by
    exact_mod_cast Finset.card_le_two
  have h2 : P.asIdeal.height ≤ 2 := hh.trans this
  show ((P.asIdeal.height : ℕ∞) : WithBot ℕ∞) ≤ 2
  have h3 : ((P.asIdeal.height : ℕ∞) : WithBot ℕ∞) ≤ ((2 : ℕ∞) : WithBot ℕ∞) := WithBot.coe_le_coe.2 h2
  simpa using h3

variable {κ : Type u} [Field κ] [Algebra κ X.functionField] {S : KStr X κ} {E : Div X}

/-- Krull: every irreducible component of `Z(f) ∩ Z(g)` has dimension `≥ dim X - 2`. -/
theorem SheafModel.dim_ge_of_mem_irreducibleComponents_base_aux (Mo : SheafModel S E)
    {f g : L κ E} {Z : Set (Mo.base f g)} (hZ : Z ∈ irreducibleComponents (Mo.base f g)) :
    topologicalKrullDim X ≤ topologicalKrullDim Z + 2 := by
  let If := zeroScheme X Mo.M (Mo.e f)
  let Ig := zeroScheme X Mo.M (Mo.e g)
  let hB : Mo.base f g ⟶ X :=
    Limits.pullback.fst If.subschemeι Ig.subschemeι ≫ If.subschemeι
  haveI : IsClosedImmersion hB :=
    (inferInstance : IsClosedImmersion (Limits.pullback.fst If.subschemeι Ig.subschemeι ≫
      If.subschemeι))
  have hemb : Topology.IsClosedEmbedding hB := hB.isClosedEmbedding
  have hrange : Set.range hB = (If.support : Set X) ∩ (Ig.support : Set X) := by
    show Set.range (If.subschemeι ∘ Limits.pullback.fst If.subschemeι Ig.subschemeι) = _
    rw [Set.range_comp, Scheme.Pullback.range_fst]
    rw [Set.image_preimage_eq_inter_range, Scheme.IdealSheafData.range_subschemeι,
      Scheme.IdealSheafData.range_subschemeι]
    exact Set.inter_comm _ _
  have hZirr : IsIrreducible Z := hZ.1
  have hZcl : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
  obtain ⟨b, hb⟩ := QuasiSober.sober hZirr hZcl
  set z : X := hB b with hzdef
  have hzsupp : z ∈ If.support ∧ z ∈ Ig.support := by
    have : z ∈ Set.range hB := ⟨b, rfl⟩
    rw [hrange] at this; exact this
  have hcl : closure {z} = hB '' Z := by
    rw [← hb.def, ← hemb.closure_image_eq, Set.image_singleton]
  -- dimension of the component
  have hdimZ : topologicalKrullDim Z = topologicalKrullDim (closure {z} : Set X) := by
    rw [hcl]
    exact (topologicalKrullDim_image_eq_of_isEmbedding hemb.isEmbedding Z).symm
  -- local dimension bound
  have hmin : ∀ z' : X, z' ⤳ z → z' ∈ If.support → z' ∈ Ig.support → z' = z := by
    intro z' hz' h1 h2
    obtain ⟨b', hb'⟩ : z' ∈ Set.range hB := by
      rw [hrange]; exact ⟨h1, h2⟩
    have hbb : b' ⤳ b := by
      rw [← hemb.isInducing.specializes_iff] ; rw [hb']; exact hz'
    have hsub : Z ⊆ closure {b'} := by
      rw [← hb.def]; exact closure_minimal (by simpa using hbb.mem_closure) isClosed_closure
    have hirr' : IsIrreducible (closure {b'} : Set _) := isIrreducible_singleton.closure
    have hle := hZ.2 hirr' hsub
    have hb2 : b ⤳ b' := by
      have : b' ∈ closure {b} := hb.def ▸ hle (subset_closure rfl)
      exact specializes_iff_mem_closure.2 this
    have : b' = b := (hbb.antisymm hb2).eq
    rw [← hb', this]
  have hdim2 : ringKrullDim (X.presheaf.stalk z) ≤ 2 :=
    ringKrullDim_stalk_le_two Mo.M (Mo.e f) (Mo.e g) z hzsupp hmin
  haveI : LocallyOfFiniteType S.g := locallyOfFiniteType_of_isProjectiveHom S.isProjective
  have hform := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk κ X S.g z
  have hat := topologicalKrullDimAt_eq_topologicalKrullDim_of_equidimensional κ X S.g
    (TopologicalSpace.Equidimensional.of_preirreducibleSpace X) z
  have hcl' := topologicalKrullDim_closure_singleton_eq_trdeg κ X S.g z
  rw [← hat, hform, hdimZ, hcl']
  gcongr

end KLOS

end
