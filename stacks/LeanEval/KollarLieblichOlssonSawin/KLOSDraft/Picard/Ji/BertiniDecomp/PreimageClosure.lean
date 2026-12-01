module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Dimension
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Dimension.OverField
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpace
public import StacksFrontier.AlgebraicGeometry.Algebraization.CurveThroughPoints
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.SpecializationTrdeg
public import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothProjectiveVariety

set_option maxSynthPendingDepth 3

/-!
# Preimage of a prime divisor under a proper map with fibres of dimension `≤ 1`

`q : X' ⟶ ℙᵐ` proper, `X'` integral of dimension `m + 1`, fibres of dimension `≤ 1`, `y` a
codimension-one point of `ℙᵐ` with irreducible fibre.  Then `q⁻¹(closure {y})` is irreducible.
The topological argument is proved here; the two genuine dimension-theory inputs
(`dim_le_add_one_of_fibres`, `dim_ge_of_isComp_preimage`) are stated as helpers.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical TopologicalSpace

universe u

namespace KLOS.Ji.PreimageClosure

variable {X' : Scheme.{u}} {k : Type u} [Field k] {m : ℕ}

/-- Pointwise form of the dimension-of-fibres inequality: the closure of a point `c` has
dimension at most `dim closure {q c} + 1` when all fibres of `q` have dimension `≤ 1` (the
transcendence degree of `κ(c)` over `κ(q c)` is at most the dimension of the fibre through `c`). -/
theorem dim_closure_le_add_one {X Y : Scheme.{u}} {k : Type u} [Field k] (q : X ⟶ Y)
    (π : Y ⟶ Spec (.of k)) [LocallyOfFiniteType π] [LocallyOfFiniteType q]
    (hfib : ∀ b, topologicalKrullDim (q ⁻¹' {b}) ≤ 1) (c : X) :
    topologicalKrullDim (closure ({c} : Set X)) ≤
      topologicalKrullDim (closure ({q c} : Set Y)) + 1 := by
  haveI : LocallyOfFiniteType (q ≫ π) := inferInstance
  have hA := topologicalKrullDim_closure_singleton_eq_trdeg k X (q ≫ π) c
  have hB := topologicalKrullDim_closure_singleton_eq_trdeg k Y π (q c)
  rw [hA, hB]
  letI a1 : Algebra k (X.residueField c) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (q ≫ π).appTop ≫ X.Γevaluation c).hom.toAlgebra
  letI a2 : Algebra k (Y.residueField (q c)) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ Y.Γevaluation (q c)).hom.toAlgebra
  letI a3 : Algebra (Y.residueField (q c)) (X.residueField c) :=
    (q.residueFieldMap c).hom.toAlgebra
  haveI : IsScalarTower k (Y.residueField (q c)) (X.residueField c) := by
    refine IsScalarTower.of_algebraMap_eq fun z => ?_
    have h := Scheme.Γevaluation_naturality q c
    have h2 : (Scheme.ΓSpecIso (.of k)).inv ≫ (q ≫ π).appTop ≫ X.Γevaluation c =
        ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ Y.Γevaluation (q c)) ≫ q.residueFieldMap c := by
      have e : (q ≫ π).appTop = π.appTop ≫ q.appTop := Scheme.Hom.comp_appTop q π
      rw [e, Category.assoc, Category.assoc, Category.assoc, ← h]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h2) z
  have htow := trdeg_add_eq k (Y.residueField (q c)) (A := X.residueField c)
  have hloc := topologicalKrullDimAt_fiber_eq_ringKrullDim_stalk_add_trdeg q c
  have hle1 : topologicalKrullDimAt (q.fiber (q c)) (q.asFiber c) ≤ 1 :=
    (topologicalKrullDimAt_le_topologicalKrullDim _).trans
      (by rw [(q.fiberHomeo (q c)).isHomeomorph.topologicalKrullDim_eq]; exact hfib _)
  have hnn : (0 : WithBot ℕ∞) ≤ ringKrullDim ((q.fiber (q c)).presheaf.stalk (q.asFiber c)) :=
    ringKrullDim_nonneg_of_nontrivial
  have ht : Cardinal.toENat (Algebra.trdeg (Y.residueField (q c)) (X.residueField c)) ≤ 1 := by
    have := le_trans (le_add_of_nonneg_left hnn) (hloc ▸ hle1)
    exact_mod_cast this
  have hsum := congrArg Cardinal.toENat htow
  rw [map_add] at hsum
  rw [← hsum]
  push_cast
  exact add_le_add le_rfl (by exact_mod_cast ht)
/-- **Dimension of fibres inequality** (Hartshorne II Ex. 3.22 / Stacks 0AFE / EGA IV 5.6.5):
for a morphism `q : X' ⟶ ℙᵐ_k` of finite type `k`-schemes whose fibres have dimension `≤ 1`, an
irreducible closed `C ⊆ X'` has `dim C ≤ dim closure (q C) + 1`.  Intended proof: replace
`C` by its reduced structure, restrict to the dominant map `C ⟶ closure (q C)`; the generic fibre
has dimension `≤ 1` and `dim C = trdeg K(C)/k = trdeg K(T)/k + trdeg K(C)/K(T)` (additivity of
`trdeg`, `KLOS.topologicalKrullDim_eq_trdeg`), where the second term is the dimension of the
generic fibre of `C ⟶ T`. -/
theorem dim_le_add_one_of_fibres [IsIntegral X'] (q : X' ⟶ projectiveSpaceOver m (Spec (.of k)))
    (hq : IsProper q)
    (hfib : ∀ b, topologicalKrullDim (q ⁻¹' {b}) ≤ 1) {C : Set X'} (hC : IsIrreducible C)
    (hCc : IsClosed C) :
    topologicalKrullDim C ≤ topologicalKrullDim (closure (q '' C)) + 1 := by
  haveI : LocallyOfFiniteType q := inferInstance
  haveI : LocallyOfFiniteType (projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k)) := inferInstance
  obtain ⟨c, hc⟩ := QuasiSober.sober hC hCc
  have hCeq : C = closure {c} := hc.def.symm
  have himg : closure (q '' C) = closure {q c} := by
    apply le_antisymm
    · refine closure_minimal ?_ isClosed_closure
      rw [hCeq]
      exact (image_closure_subset_closure_image q.continuous).trans
        (by rw [Set.image_singleton])
    · exact closure_mono (by simpa using Set.mem_image_of_mem q (hc.mem))
  rw [himg, hCeq]
  exact dim_closure_le_add_one q (projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k)) hfib c

/-- In a scheme with regular (hence UFD) local rings, a point `y` of coheight one with
`y ⤳ w` is cut out in `Spec 𝒪_{Y,w}` by one equation. -/
theorem height_prime_le_one {Y : Scheme.{u}} (hreg : ∀ w : Y, IsRegularLocalRing (Y.presheaf.stalk w))
    {y : Y} (hy : coheight y = 1) {w : Y} (hyw : y ⤳ w) :
    ∃ (p0 : PrimeSpectrum (Y.presheaf.stalk w)), Y.fromSpecStalk w p0 = y ∧
      ∃ g, p0.asIdeal = Ideal.span {g} := by
  haveI := hreg w
  obtain ⟨p0, hp0⟩ : y ∈ Set.range (Y.fromSpecStalk w) := Scheme.range_fromSpecStalk ▸ hyw
  refine ⟨p0, hp0, ?_⟩
  haveI := IsRegularLocalRing.uniqueFactorizationMonoid (Y.presheaf.stalk w)
  have hinj : Function.Injective (Y.fromSpecStalk w) :=
    (Y.fromSpecStalk w).isEmbedding.injective
  have hanti : ∀ a b : PrimeSpectrum (Y.presheaf.stalk w), a ≤ b →
      Y.fromSpecStalk w b ≤ Y.fromSpecStalk w a := fun a b hab =>
    ((PrimeSpectrum.le_iff_specializes a b).1 hab).map (Y.fromSpecStalk w).continuous
  haveI : IsDomain (Y.presheaf.stalk w) := IsRegularLocalRing.isDomain _
  have hlt : ∀ a b : PrimeSpectrum (Y.presheaf.stalk w), a < b →
      Y.fromSpecStalk w b < Y.fromSpecStalk w a := by
    intro a b hab
    refine lt_of_le_not_ge (hanti a b hab.le) fun h => hab.ne ?_
    have h1 : Y.fromSpecStalk w b ⤳ Y.fromSpecStalk w a := (show _ ≤ _ from h)
    have h2 : Y.fromSpecStalk w a ⤳ Y.fromSpecStalk w b := (hanti a b hab.le)
    exact hinj (h2.antisymm h1).eq
  have hle1 : p0.asIdeal.height ≤ 1 := by
    have : p0.asIdeal.IsPrime := p0.isPrime
    rw [show ((1 : ℕ∞)) = ((1 : ℕ) : ℕ∞) from rfl, Ideal.height_le_iff]
    intro q hq hqp
    have hq0 : q = ⊥ := by
      by_contra hne
      let a : PrimeSpectrum (Y.presheaf.stalk w) := ⟨⊥, inferInstance⟩
      let b : PrimeSpectrum (Y.presheaf.stalk w) := ⟨q, hq⟩
      have hab : a < b := lt_of_le_of_ne (fun x hx => by
          rw [Ideal.mem_bot.1 hx]; exact q.zero_mem) (fun h => hne (congrArg PrimeSpectrum.asIdeal h).symm)
      have hbp : b < p0 := hqp
      have h1 := Order.coheight_add_one_le (hlt _ _ hab)
      have h2 := Order.coheight_add_one_le (hlt _ _ hbp)
      rw [hp0] at h2
      have h3 : (1 : ℕ∞) ≤ coheight (Y.fromSpecStalk w b) := by
        simpa using h1.trans' (le_add_self)
      have : (1 : ℕ∞) + 1 ≤ coheight y := h2.trans' (add_le_add h3 le_rfl)
      rw [hy] at this
      exact absurd this (by norm_num)
    rw [hq0, Ideal.height_bot]
    exact_mod_cast zero_lt_one
  by_cases hbot : p0.asIdeal = ⊥
  · exact ⟨0, by simp [hbot]⟩
  · have hpr : p0.asIdeal.IsPrime := p0.isPrime
    have hne : p0.asIdeal.height ≠ 0 := fun h => hbot (Ideal.height_eq_zero_iff_eq_bot.1 h)
    have h1 : p0.asIdeal.height = 1 := le_antisymm hle1 (by
      rw [Order.one_le_iff_pos]; exact pos_iff_ne_zero.2 hne)
    haveI := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one h1
    exact ⟨Submodule.IsPrincipal.generator p0.asIdeal, by
      rw [Ideal.span_singleton_generator]⟩

/-- **Krull's principal ideal theorem** step: the generic point `c` of a component of
`q⁻¹(closure {y})` has `dim 𝒪_{X',c} ≤ 1`. -/
theorem ringKrullDim_stalk_le_one {X' Y : Scheme.{u}} [IsLocallyNoetherian X'] (q : X' ⟶ Y)
    (hreg : ∀ w : Y, IsRegularLocalRing (Y.presheaf.stalk w)) {y : Y} (hy : coheight y = 1)
    {c : X'} (hc : q c ∈ closure ({y} : Set Y))
    (hmax : ∀ D : Set X', IsIrreducible D → D ⊆ q ⁻¹' closure {y} → closure {c} ⊆ D →
      D ⊆ closure {c}) :
    ringKrullDim (X'.presheaf.stalk c) ≤ 1 := by
  have hyw : y ⤳ q c := specializes_iff_mem_closure.2 hc
  obtain ⟨p0, hp0, g, hg⟩ := height_prime_le_one hreg hy hyw
  haveI := hreg (q c)
  set φ := q.stalkMap c with hφ
  have hFc : IsClosed (q ⁻¹' closure ({y} : Set Y)) := isClosed_closure.preimage q.continuous
  -- the key claim
  have claim : ∀ P' : PrimeSpectrum (X'.presheaf.stalk c), P'.asIdeal ≤ IsLocalRing.maximalIdeal _ →
      φ.hom g ∈ P'.asIdeal → P' = IsLocalRing.closedPoint _ := by
    intro P' hP'm hgP
    set c' := X'.fromSpecStalk c P' with hc'
    have h1 : c' ⤳ c := by
      have : P' ⤳ IsLocalRing.closedPoint (X'.presheaf.stalk c) :=
        (PrimeSpectrum.le_iff_specializes _ _).1 hP'm
      simpa [Scheme.fromSpecStalk_closedPoint] using this.map (X'.fromSpecStalk c).continuous
    have h2 : q c' = Y.fromSpecStalk (q c) ((Spec.map φ) P') := by
      have := congrArg (fun f => f P') (Scheme.SpecMap_stalkMap_fromSpecStalk q (x := c))
      exact this.symm
    have h3 : p0 ≤ (Spec.map φ) P' := by
      show p0.asIdeal ≤ (Ideal.comap φ.hom P'.asIdeal)
      rw [hg, Ideal.span_le]
      intro x hx
      rw [Set.mem_singleton_iff.1 hx]
      exact hgP
    have h4 : y ⤳ q c' := by
      rw [← hp0, h2]
      exact ((PrimeSpectrum.le_iff_specializes _ _).1 h3).map (Y.fromSpecStalk (q c)).continuous
    have hc'F : c' ∈ q ⁻¹' closure ({y} : Set Y) := specializes_iff_mem_closure.1 h4
    have h5 : closure {c'} ⊆ closure {c} :=
      hmax _ isIrreducible_singleton.closure
        (closure_minimal (Set.singleton_subset_iff.2 hc'F) hFc)
        (specializes_iff_closure_subset.1 h1)
    have h6 : c ⤳ c' := specializes_iff_mem_closure.2 (h5 (subset_closure rfl))
    have h7 : c' = c := (h1.antisymm h6).eq
    apply (X'.fromSpecStalk c).isEmbedding.injective
    rw [← hc', h7, Scheme.fromSpecStalk_closedPoint]
  haveI : IsNoetherianRing (X'.presheaf.stalk c) := inferInstance
  have hgm : φ.hom g ∈ IsLocalRing.maximalIdeal (X'.presheaf.stalk c) := by
    have hgR : g ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk (q c)) := by
      have : g ∈ p0.asIdeal := by rw [hg]; exact Ideal.subset_span rfl
      exact IsLocalRing.le_maximalIdeal p0.isPrime.ne_top this
    by_contra hn
    have hu : IsUnit (φ.hom g) := IsLocalRing.notMem_maximalIdeal.1 hn
    exact (IsLocalRing.mem_maximalIdeal g).1 hgR (IsLocalHom.map_nonunit g hu)
  have hmin : IsLocalRing.maximalIdeal (X'.presheaf.stalk c) ∈
      (Ideal.span {φ.hom g}).minimalPrimes := by
    refine ⟨⟨inferInstance, (Ideal.span_le.2 (by simpa using hgm))⟩, ?_⟩
    rintro Q ⟨hQ, hQg⟩ hQm
    have hgQ : φ.hom g ∈ Q := hQg (Ideal.subset_span rfl)
    have := claim ⟨Q, hQ⟩ hQm hgQ
    intro x hx
    have h2 : Q = IsLocalRing.maximalIdeal _ := congrArg PrimeSpectrum.asIdeal this
    rw [h2]; exact hx
  haveI : (Ideal.span {φ.hom g}).IsPrincipal := ⟨⟨φ.hom g, rfl⟩⟩
  have := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hmin
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
  exact_mod_cast this

/-- Dimension formula version of the codimension-one statement. -/
theorem dim_ge_of_isComp {X' Y : Scheme.{u}} {k : Type u} [Field k] [IsIntegral X']
    (g : X' ⟶ Spec (.of k)) [LocallyOfFiniteType g] (q : X' ⟶ Y)
    (hreg : ∀ w : Y, IsRegularLocalRing (Y.presheaf.stalk w)) {y : Y} (hy : coheight y = 1)
    {C : Set X'} (hC : Maximal (fun S : Set X' => S ⊆ q ⁻¹' closure {y} ∧ IsIrreducible S) C) :
    topologicalKrullDim X' ≤ topologicalKrullDim C + 1 := by
  haveI : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian g
  have hFc : IsClosed (q ⁻¹' closure ({y} : Set Y)) := isClosed_closure.preimage q.continuous
  have hCc : IsClosed C := by
    have : closure C ⊆ C := hC.2 ⟨closure_minimal hC.1.1 hFc, hC.1.2.closure⟩ subset_closure
    exact closure_subset_iff_isClosed.1 this
  obtain ⟨c, hc⟩ := QuasiSober.sober hC.1.2 hCc
  have hCeq : C = closure {c} := hc.def.symm
  have hcC : c ∈ C := hc.mem
  have hs := ringKrullDim_stalk_le_one q hreg hy (c := c) (hC.1.1 hcC) (fun D hD hDF hCD =>
    by rw [← hCeq]; exact hC.2 ⟨hDF, hD⟩ (hCeq ▸ hCD))
  have h1 := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X' g c
  have h2 : topologicalKrullDimAt X' c = topologicalKrullDim X' :=
    topologicalKrullDimAt_eq_topologicalKrullDim_of_equidimensional k X' g
      (TopologicalSpace.Equidimensional.of_preirreducibleSpace X') c
  have h3 := topologicalKrullDim_closure_singleton_eq_trdeg k X' g c
  rw [hCeq, h3, ← h2, h1]
  exact add_le_add le_rfl hs
/-- **Krull's height theorem + dimension formula** (Stacks 00KW, 0A21 / Hartshorne I.1.8A,
II Ex. 3.20): for an integral `X'` of finite type over `k` and a codimension-one point `y` of
`ℙᵐ_k` (a regular scheme, so `closure {y}` is locally cut out by one equation), every
irreducible component `C` of `q⁻¹(closure {y})` has codimension `≤ 1` in `X'`, hence
`dim X' ≤ dim C + 1`.  Intended proof: Hauptidealsatz applied to the pull-back of a local
equation, then `dim C + codim C = dim X'` for integral schemes of finite type over a field
(Stacks 02JN, catenary). -/
theorem dim_ge_of_isComp_preimage [IsIntegral X'] (q : X' ⟶ projectiveSpaceOver m (Spec (.of k)))
    (hq : IsProper q) {y : projectiveSpaceOver m (Spec (.of k))} (hy : coheight y = 1)
    {C : Set X'} (hC : Maximal (fun S : Set X' => S ⊆ q ⁻¹' closure {y} ∧ IsIrreducible S) C) :
    topologicalKrullDim X' ≤ topologicalKrullDim C + 1 := by
  haveI : LocallyOfFiniteType q := inferInstance
  haveI : LocallyOfFiniteType (q ≫ (projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k))) :=
    inferInstance
  have hreg : IsRegular (projectiveSpaceOver m (Spec (.of k))) :=
    isRegular_of_smooth_over_field (projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k))
  have hreg' : IsLocallyNoetherian (projectiveSpaceOver m (Spec (.of k))) ∧
      ∀ w : projectiveSpaceOver m (Spec (.of k)),
        IsRegularLocalRing ((projectiveSpaceOver m (Spec (.of k))).presheaf.stalk w) :=
    ((isRegular_tfae (projectiveSpaceOver m (Spec (.of k)))).out 1 2).1 hreg
  exact dim_ge_of_isComp (q ≫ (projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k))) q
    hreg'.2 hy hC


/-! ### Topological lemmas -/

theorem isIrreducible_sUnion_chain {α : Type*} [TopologicalSpace α] (c : Set (Set α))
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) (h : ∀ s ∈ c, IsIrreducible s) :
    IsIrreducible (⋃₀ c) := by
  obtain ⟨s₀, hs₀⟩ := hne
  refine ⟨(h s₀ hs₀).nonempty.mono (Set.subset_sUnion_of_mem hs₀), ?_⟩
  intro u v hu hv ⟨x, ⟨s, hs, hxs⟩, hxu⟩ ⟨y, ⟨t, ht, hyt⟩, hyv⟩
  rcases hc.total hs ht with hst | hts
  · obtain ⟨z, hz, hzu, hzv⟩ := (h t ht).isPreirreducible u v hu hv ⟨x, hst hxs, hxu⟩
      ⟨y, hyt, hyv⟩
    exact ⟨z, ⟨t, ht, hz⟩, hzu, hzv⟩
  · obtain ⟨z, hz, hzu, hzv⟩ := (h s hs).isPreirreducible u v hu hv ⟨x, hxs, hxu⟩
      ⟨y, hts hyt, hyv⟩
    exact ⟨z, ⟨s, hs, hz⟩, hzu, hzv⟩

/-- Every point of a set `F` lies in a maximal irreducible subset of `F`. -/
theorem exists_maximal_irreducible {α : Type*} [TopologicalSpace α] {F : Set α} {x : α}
    (hx : x ∈ F) :
    ∃ C : Set α, x ∈ C ∧ Maximal (fun S : Set α => S ⊆ F ∧ IsIrreducible S) C := by
  obtain ⟨C, hxC, hC⟩ := zorn_subset_nonempty {S : Set α | S ⊆ F ∧ IsIrreducible S}
    (fun c hcS hchain hne => ⟨⋃₀ c, ⟨Set.sUnion_subset fun s hs => (hcS hs).1,
      isIrreducible_sUnion_chain c hchain hne fun s hs => (hcS hs).2⟩,
      fun s hs => Set.subset_sUnion_of_mem hs⟩) {x}
    ⟨Set.singleton_subset_iff.2 hx, isIrreducible_singleton⟩
  exact ⟨C, hxC rfl, hC⟩

/-- A proper irreducible closed subset has strictly smaller dimension. -/
theorem dim_add_one_le_of_ssubset {α : Type*} [TopologicalSpace α] {T Z : Set α}
    (hT : IsIrreducible T) (hTc : IsClosed T) (hZ : IsIrreducible Z) (hZc : IsClosed Z)
    (h : T ⊂ Z) : topologicalKrullDim T + 1 ≤ topologicalKrullDim Z := by
  let T' : IrreducibleCloseds α := ⟨T, hT, hTc⟩
  let Z' : IrreducibleCloseds α := ⟨Z, hZ, hZc⟩
  have hlt : T' < Z' := h
  have := Order.height_add_one_le hlt
  rw [show topologicalKrullDim T = (Order.height T' : WithBot ℕ∞) from
      Stacks.Algebraization.CurveThroughPoints.topologicalKrullDim_eq_height T',
    show topologicalKrullDim Z = (Order.height Z' : WithBot ℕ∞) from
      Stacks.Algebraization.CurveThroughPoints.topologicalKrullDim_eq_height Z']
  exact_mod_cast this


/-- A coheight-one point has `dim closure {y} + 1 ≤ dim Y`. -/
theorem dim_closure_add_one_le {Y : Type*} [TopologicalSpace Y] [T0Space Y] [Preorder Y]
    (hle : ∀ a b : Y, a ≤ b ↔ b ⤳ a) {y : Y}
    (hy : coheight y = 1) :
    topologicalKrullDim (closure ({y} : Set Y)) + 1 ≤ topologicalKrullDim Y := by
  have hmono : StrictMono (fun x : Y => IrreducibleCloseds.closureSingleton x) := by
    intro a b hab
    have h1 : b ⤳ a := (hle a b).1 hab.le
    rw [lt_iff_le_and_ne]
    refine ⟨?_, fun he => (ne_of_lt hab) ?_⟩
    · show closure {a} ⊆ closure {b}
      exact specializes_iff_closure_subset.1 h1
    · have : closure ({a} : Set Y) = closure {b} := congrArg (fun A : IrreducibleCloseds Y => (A : Set Y)) he
      exact (inseparable_iff_closure_eq.2 this).eq
  have h1 := Order.coheight_le_coheight_apply_of_strictMono _ hmono y
  rw [hy] at h1
  have h2 := Order.height_add_coheight_le_krullDim (IrreducibleCloseds.closureSingleton y)
  have h3 : topologicalKrullDim (closure ({y} : Set Y)) =
      (Order.height (IrreducibleCloseds.closureSingleton y) : WithBot ℕ∞) :=
    Stacks.Algebraization.CurveThroughPoints.topologicalKrullDim_eq_height
      (IrreducibleCloseds.closureSingleton y)
  rw [h3]
  refine le_trans ?_ h2
  have : (1 : WithBot ℕ∞) ≤ ((Order.coheight (IrreducibleCloseds.closureSingleton y) : ℕ∞) : WithBot ℕ∞) := by
    exact_mod_cast h1
  push_cast at *
  exact add_le_add le_rfl this


/-- **Topological step**, in the general form: `q : X' ⟶ ℙᵐ` proper, `X'` integral of dimension
`m + 1`, fibres of dimension `≤ 1`, `y` of coheight one with irreducible fibre; then
`q⁻¹(closure {y})` is irreducible. -/
theorem irreducible_preimage_closure_of_proper [IsIntegral X']
    (q : X' ⟶ projectiveSpaceOver m (Spec (.of k))) (hq : IsProper q)
    (hdim : topologicalKrullDim X' = ((m + 1 : ℕ) : WithBot ℕ∞))
    (hfib : ∀ b, topologicalKrullDim (q ⁻¹' {b}) ≤ 1)
    {y : projectiveSpaceOver m (Spec (.of k))} (hy : coheight y = 1)
    (hirr : IsIrreducible (q ⁻¹' {y})) :
    IsIrreducible (q ⁻¹' closure {y}) := by
  set Z : Set (projectiveSpaceOver m (Spec (.of k))) := closure {y} with hZdef
  have hYdim : topologicalKrullDim (projectiveSpaceOver m (Spec (.of k))) = (m : WithBot ℕ∞) :=
    topologicalKrullDim_projectiveSpaceOverRing k m
  have hZdim : topologicalKrullDim Z + 1 ≤ (m : WithBot ℕ∞) := by
    rw [← hYdim]
    exact dim_closure_add_one_le (fun a b => Iff.rfl) hy
  have hZirr : IsIrreducible Z := isIrreducible_singleton.closure
  have hZc : IsClosed Z := isClosed_closure
  have hFc : IsClosed (q ⁻¹' Z) := hZc.preimage q.continuous
  have hGF : closure (q ⁻¹' {y}) ⊆ q ⁻¹' Z :=
    closure_minimal (Set.preimage_mono subset_closure) hFc
  have key : q ⁻¹' Z ⊆ closure (q ⁻¹' {y}) := by
    intro x hx
    obtain ⟨C, hxC, hmax⟩ := exists_maximal_irreducible hx
    suffices hCG : C ⊆ closure (q ⁻¹' {y}) from hCG hxC
    obtain ⟨hCF, hCirr⟩ := hmax.1
    have hCc : IsClosed C := by
      have : closure C ⊆ C := hmax.2 ⟨closure_minimal hCF hFc, hCirr.closure⟩ subset_closure
      exact closure_subset_iff_isClosed.1 this
    have h1 := dim_ge_of_isComp_preimage q hq hy hmax
    have h2 := dim_le_add_one_of_fibres q hq hfib hCirr hCc
    set T := closure (q '' C) with hTdef
    have hTirr : IsIrreducible T := (hCirr.image q q.continuous.continuousOn).closure
    have hTZ : T ⊆ Z := closure_minimal (by
      rw [Set.image_subset_iff]; exact hCF) hZc
    by_cases hTeq : T = Z
    · obtain ⟨ξ, hξ⟩ := QuasiSober.sober hCirr hCc
      have hξC : ξ ∈ C := by rw [← hξ.def]; exact subset_closure rfl
      have hqξ : q ξ ∈ Z := hCF hξC
      have hcl : closure {q ξ} = Z := by
        apply le_antisymm
        · exact closure_minimal (Set.singleton_subset_iff.2 hqξ) hZc
        · rw [← hTeq]
          refine closure_minimal ?_ isClosed_closure
          rintro _ ⟨c, hc, rfl⟩
          rw [← hξ.def] at hc
          have := image_closure_subset_closure_image q.continuous (s := {ξ}) ⟨c, hc, rfl⟩
          simpa using this
      have : q ξ = y := (inseparable_iff_closure_eq.2 (hcl.trans hZdef)).eq
      rw [← hξ.def]
      exact closure_mono (by simpa using this)
    · exfalso
      have hlt : T ⊂ Z := lt_of_le_of_ne hTZ hTeq
      have h3 := dim_add_one_le_of_ssubset hTirr isClosed_closure hZirr hZc hlt
      have h4 : (m : WithBot ℕ∞) + 1 ≤ m := by
        calc (m : WithBot ℕ∞) + 1 = ((m + 1 : ℕ) : WithBot ℕ∞) := by push_cast; rfl
          _ ≤ topologicalKrullDim C + 1 := hdim ▸ h1
          _ ≤ (topologicalKrullDim T + 1) + 1 := add_le_add h2 le_rfl
          _ ≤ topologicalKrullDim Z + 1 := add_le_add h3 le_rfl
          _ ≤ m := hZdim
      have h5 : m + 1 ≤ m := by exact_mod_cast h4
      omega
  have : q ⁻¹' Z = closure (q ⁻¹' {y}) := le_antisymm key hGF
  rw [this]
  exact hirr.closure

end KLOS.Ji.PreimageClosure

end
