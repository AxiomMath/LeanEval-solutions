module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.ConstantSimpleFiltration
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.LevelTrace
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.SimpleFiltrationDescent
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.LengthEulerGeometric
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.LengthEulerLongExact
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.LengthEulerComplex
public import StacksFrontier.CategoryTheory.FilteredDerived.Perfectness.CharSeries
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.MethodeDeLa.ConstantModuleFiltrationUnconditional
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportShortExactHomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CoverDeckRegularDescent
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.LevelComplexConstant
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.CoverLength
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ConstructibilityUnconditional
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicUpperVanishing
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicCompactSupport
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.ConstantFiniteModule
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.LengthEulerIso

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# CS-E Key: `χ(Z) = #H · χ(W)` for Galois covers with `ℓ`-group

Skeleton of notes/CS-E3.md §2.4 (steps 3–5).  For a finite étale Galois covering `Z → W`
of separated finite type `k`-schemes with group `H` an `ℓ`-group (`ℓ ≠ char k`), the `ℓ`-adic Euler
characteristic of the constant sheaf satisfies `χ(Z) = #H · χ(W)`.

The proof uses the *length Euler characteristic*
`λ_W(F) = ∑ᵢ (-1)ⁱ length_Λ Hⁱ_c(W_k̄, F)` for sheaves of `Λₙ = ℤ/ℓⁿ⁺¹`-modules on `W`:

* `lengthEuler_additive` (L3): `λ` is additive in short exact sequences;
* `descentSheaf_simple_filtration` (L2): `π_*Λₙ = D(Λₙ[H])` has a filtration by
  `(n+1)·#H` copies of `const(𝔽_ℓ)`;
* `lengthEuler_of_simpleSeries`: hence `λ_W(D(Λₙ[H])) = (n+1) #H · λ_W(𝔽_ℓ)`, and likewise
  `λ_W(Λₙ) = (n+1) · λ_W(𝔽_ℓ)`;
* `lengthEuler_cover`: `λ_Z(Λₙ) = λ_W(π_*Λₙ)`;
* `lengthEuler_constant_eq_mul_trace` (L1 bridge, with L0 of `LevelTrace.lean`):
  `λ(Λₙ) = (n+1)·r` where `r ≡ χ` mod `ℓⁿ⁺¹`.

Combining, `r_Z = #H · r_W` in `ℤ` for every `n`, whence `χ(Z) ≡ #H χ(W)` mod `ℓⁿ⁺¹` for all `n`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SmallEtale
open Stacks.Frobenius Stacks.InverseSystem CategoryTheory.FilteredDerived Stacks.Trace

universe u

namespace DirichletWeylBound.CharSum

open Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

section LengthEuler

variable (Λ : Type) [CommRing Λ] {k : Type u} [Field k] [Fintype k] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar]
  [Algebra k kbar]

/-- The length Euler characteristic `∑ᵢ (-1)ⁱ length_Λ Hⁱ_c(X_k̄, K)` of a bounded below complex
of sheaves of `Λ`-modules on `X_étale` (well-behaved when the lengths are finite and vanish
outside a finite range, see `HasFiniteLengthCohomology`). -/
noncomputable def lengthEulerPlus (K : CochainComplex.Plus (EtaleModules.{u, 0} Λ X)) : ℤ :=
  ∑ᶠ i : ℤ, (if Even i then (1 : ℤ) else -1) *
    ((Module.length Λ (compactSupportFrobeniusCohomologyGroup.{u, 0} Λ f j kbar K i)).toNat : ℤ)

/-- `lengthEulerPlus` is invariant under isomorphisms of complexes. -/
theorem lengthEulerPlus_congr_iso {Λ : Type} [CommRing Λ] {k : Type u} [Field k] [Fintype k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f))
    (kbar : Type u) [Field kbar] [Algebra k kbar]
    {K K' : CochainComplex.Plus (EtaleModules.{u, 0} Λ X)} (e : K ≅ K') :
    lengthEulerPlus Λ f j kbar K = lengthEulerPlus Λ f j kbar K' := by
  unfold lengthEulerPlus
  refine finsum_congr fun i => ?_
  rw [(compactSupportFrobeniusCohomologyGroupIso Λ f j kbar e i).toLinearEquiv.length_eq]

/-- All `Hⁱ_c(X_k̄, K)` have finite length, and only finitely many are nonzero. -/
def HasFiniteLengthCohomology (K : CochainComplex.Plus (EtaleModules.{u, 0} Λ X)) : Prop :=
  (∀ i : ℤ, Module.length Λ (compactSupportFrobeniusCohomologyGroup.{u, 0} Λ f j kbar K i) < ⊤) ∧
    (Function.support fun i : ℤ =>
      Module.length Λ (compactSupportFrobeniusCohomologyGroup.{u, 0} Λ f j kbar K i)).Finite

/-- The length Euler characteristic of a sheaf (placed in degree `0`). -/
noncomputable def lengthEuler (F : EtaleModules.{u, 0} Λ X) : ℤ :=
  lengthEulerPlus Λ f j kbar ((Stacks.DerivedIndexing.singlePlusFunctor _ 0).obj F)

/-- Finiteness of the cohomology of a sheaf (placed in degree `0`). -/
def HasFiniteLength (F : EtaleModules.{u, 0} Λ X) : Prop :=
  HasFiniteLengthCohomology Λ f j kbar ((Stacks.DerivedIndexing.singlePlusFunctor _ 0).obj F)

/-- **(L3)** The length Euler characteristic is additive along short exact sequences of sheaves
with finite length compactly supported cohomology.  (Long exact sequence of
`Stacks.EtaleCohomology.exact_homology_compactSupportFrobeniusFunctor_map` + connecting map of
`CompactSupportConnectingMap.lean`; algebra: alternating sum of lengths of a bounded exact
sequence of finite length modules vanishes.)  Finiteness of the middle term is part of the
conclusion. -/
theorem lengthEuler_additive {S : ShortComplex (EtaleModules.{u, 0} Λ X)} (hS : S.ShortExact)
    (h₁ : HasFiniteLength Λ f j kbar S.X₁) (h₃ : HasFiniteLength Λ f j kbar S.X₃) :
    HasFiniteLength Λ f j kbar S.X₂ ∧
      lengthEuler Λ f j kbar S.X₂ = lengthEuler Λ f j kbar S.X₁ + lengthEuler Λ f j kbar S.X₃ := by
  obtain ⟨δ, e₁, e₂, e₃⟩ := exists_longExact_compactSupportSheafCohomology Λ f j kbar hS
  let H : ℤ → EtaleModules.{u, 0} Λ X → ModuleCat.{u + 1} Λ :=
    fun i F => (compactSupportSheafCohomology Λ f j kbar i).obj F
  have hfin : ∀ {F : EtaleModules.{u, 0} Λ X}, HasFiniteLength Λ f j kbar F →
      (∀ i, IsFiniteLength Λ (H i F)) ∧ (Function.support fun i => flen Λ (H i F)).Finite := by
    intro F hF
    refine ⟨fun i => Module.length_ne_top_iff.mp (hF.1 i).ne, hF.2.subset fun i hi => ?_⟩
    simp only [Function.mem_support, flen] at hi ⊢
    intro h; apply hi
    have h' : Module.length Λ (H i F) = 0 := h
    simp [h']
  obtain ⟨hA, hAs⟩ := hfin h₁
  obtain ⟨hC, hCs⟩ := hfin h₃
  obtain ⟨hB, hBs, hsum⟩ := altSum_flen_longExactZ
    (A := fun i => H i S.X₁) (B := fun i => H i S.X₂) (C := fun i => H i S.X₃)
    (fun i => ((compactSupportSheafCohomology Λ f j kbar i).map S.f).hom)
    (fun i => ((compactSupportSheafCohomology Λ f j kbar i).map S.g).hom)
    (fun i => (δ i).hom) e₁ e₂ e₃ hA hC hAs hCs
  refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
  · exact lt_top_iff_ne_top.2 (Module.length_ne_top_iff.mpr (hB i))
  · refine hBs.subset fun i hi => ?_
    simp only [Function.mem_support, flen] at hi ⊢
    intro h
    apply hi
    have := Module.length_ne_top_iff.mpr (hB i)
    rw [ENat.toNat_eq_zero] at h
    rcases h with h | h
    · exact h
    · exact absurd h this
  · exact hsum

end LengthEuler

section SimpleSeries

variable (ℓ n : ℕ)

/-- The simple `ℤ/ℓⁿ⁺¹`-module `𝔽_ℓ = (ℤ/ℓⁿ⁺¹)/(ℓ)`. -/
abbrev residueModule : ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))) :=
  ModuleCat.of _ (ULift.{u + 1} (ZMod (ℓ ^ (n + 1)) ⧸ Ideal.span {((ℓ : ℕ) : ZMod (ℓ ^ (n + 1)))}))

/-- One step of a filtration of a sheaf of `ℤ/ℓⁿ⁺¹`-modules whose subquotient is `const(𝔽_ℓ)`. -/
def SimpleConstantStep {Y : Scheme.{u}}
    (A : Sheaf (smallEtaleTopology Y) (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))) :
    SetRel (Subobject A) (Subobject A) :=
  {p | ∃ h : p.1 ≤ p.2, Nonempty (cokernel (p.1.ofLE p.2 h) ≅
    (constantSheaf (smallEtaleTopology Y)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))).obj (residueModule.{u} ℓ n))}

/-- **(L2)** The descent sheaf `D(Λₙ[H])|_{Λₙ} = π_*Λₙ` of a Galois covering with `ℓ`-group `H`
has a filtration of length `(n+1)·#H` whose successive quotients are all `const(𝔽_ℓ)`.
(Refine `exists_relSeries_constantFiniteModuleStep_descentSheaf` by composition series of the
finite `Λₙ`-modules; the length count follows from the stalk at a geometric point, an exact
functor taking `D(Λₙ[H])` to `Λₙ[H]` and `const M` to `M`.) -/
theorem descentSheaf_simple_filtration {U : Scheme.{u}} {H : Type} [Group H] [Fintype H]
    (G : EtaleGaloisCovering U H) [ConnectedSpace G.cover.left] (ℓ n : ℕ) [Fact ℓ.Prime]
    (hH : IsPGroup ℓ H) :
    ∃ Xs : RelSeries (SimpleConstantStep.{u} ℓ n
        (G.regularDescentRestrictScalars (A := ZMod (ℓ ^ (n + 1))))),
      Xs.length = (n + 1) * Fintype.card H ∧
        IsZero (Subobject.underlying.obj Xs.head) ∧ IsIso Xs.last.arrow :=
  exists_relSeries_constantStepWith_regular ℓ n H G hH

/-- The constant sheaf `Λₙ` has a filtration of length `n+1` by `const(𝔽_ℓ)`
(the case of the trivial group in `descentSheaf_simple_filtration`; chain of ideals
`(ℓᵏ) ⊆ Λₙ`). -/
theorem constantSheaf_simple_filtration {U : Scheme.{u}} (ℓ n : ℕ) [Fact ℓ.Prime] :
    ∃ Xs : RelSeries (SimpleConstantStep.{u} ℓ n
        ((constantSheaf (smallEtaleTopology U)
          (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))).obj
            (ModuleCat.of _ (ULift.{u + 1} (ZMod (ℓ ^ (n + 1))))))),
      Xs.length = n + 1 ∧ IsZero (Subobject.underlying.obj Xs.head) ∧ IsIso Xs.last.arrow := by
  obtain ⟨S, hs, h0, h1⟩ := ConstantSimpleFiltration.exists_chain_map.{u} ℓ n
    (constantSheaf (smallEtaleTopology U) (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1)))))
  exact ⟨⟨n + 1, S, fun i => hs i⟩, rfl, h0, h1⟩

section SimpleSeriesAux

variable {Λ : Type} [CommRing Λ] {k : Type u} [Field k] [Fintype k] {X : Scheme.{u}}
  {f : X ⟶ Spec (.of k)} {j : CompactificationOf (Over.mk f)} {kbar : Type u} [Field kbar]
  [Algebra k kbar]

theorem hasFiniteLength_of_iso {F G : EtaleModules.{u, 0} Λ X} (e : F ≅ G)
    (h : HasFiniteLength Λ f j kbar F) : HasFiniteLength Λ f j kbar G := by
  have := fun i => compactSupportGroup_length_eq Λ f j kbar
    ((Stacks.DerivedIndexing.singlePlusFunctor _ 0).mapIso e) i
  unfold HasFiniteLength HasFiniteLengthCohomology at *
  simp only [← this]
  exact h

theorem lengthEuler_of_iso {F G : EtaleModules.{u, 0} Λ X} (e : F ≅ G) :
    lengthEuler Λ f j kbar F = lengthEuler Λ f j kbar G := by
  have := fun i => compactSupportGroup_length_eq Λ f j kbar
    ((Stacks.DerivedIndexing.singlePlusFunctor _ 0).mapIso e) i
  unfold lengthEuler lengthEulerPlus
  simp only [this]

theorem hasFiniteLengthCohomology_of_isZero {K : CochainComplex.Plus (EtaleModules.{u, 0} Λ X)}
    (hK : IsZero K) :
    HasFiniteLengthCohomology Λ f j kbar K ∧ lengthEulerPlus Λ f j kbar K = 0 := by
  have hz := fun i : ℤ => compactSupportGroup_length_eq_zero_of_isZero Λ f j kbar hK i
  refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
  · rw [hz i]; simp
  · rw [show (fun i : ℤ => Module.length Λ
      (compactSupportFrobeniusCohomologyGroup.{u, 0} Λ f j kbar K i)) = fun _ => 0 from
      funext hz]
    simp
  · unfold lengthEulerPlus
    simp only [hz]
    simp

theorem hasFiniteLength_of_isZero {F : EtaleModules.{u, 0} Λ X} (hF : IsZero F) :
    HasFiniteLength Λ f j kbar F ∧ lengthEuler Λ f j kbar F = 0 :=
  hasFiniteLengthCohomology_of_isZero (Λ := Λ) (f := f) (j := j) (kbar := kbar)
    (isZero_singlePlusFunctor_obj hF)

/-- One step `U ≤ V` of a filtration with quotient `c`: additivity from `0 → U → V → V/U → 0`. -/
theorem lengthEuler_step {A : EtaleModules.{u, 0} Λ X} {U V : Subobject A} (h : U ≤ V)
    {c : EtaleModules.{u, 0} Λ X} (e : cokernel (U.ofLE V h) ≅ c)
    (hU : HasFiniteLength Λ f j kbar (Subobject.underlying.obj U))
    (hc : HasFiniteLength Λ f j kbar c) :
    HasFiniteLength Λ f j kbar (Subobject.underlying.obj V) ∧
      lengthEuler Λ f j kbar (Subobject.underlying.obj V) =
        lengthEuler Λ f j kbar (Subobject.underlying.obj U) + lengthEuler Λ f j kbar c := by
  have hS : (ShortComplex.mk (U.ofLE V h) (cokernel.π (U.ofLE V h))
    (cokernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_cokernel _ }
  have h3 : HasFiniteLength Λ f j kbar (cokernel (U.ofLE V h)) :=
    hasFiniteLength_of_iso e.symm hc
  obtain ⟨h2, h2'⟩ := lengthEuler_additive Λ f j kbar hS hU h3
  exact ⟨h2, by rw [h2']; simp only; rw [lengthEuler_of_iso e]⟩

end SimpleSeriesAux

/-- **Counting along a simple series.**  If `A` has a filtration with `s` steps, each with
quotient `const(𝔽_ℓ)`, and `RΓ_c(X_k̄, 𝔽_ℓ)` has finite length cohomology, then so does `A` and
`λ(A) = s · λ(𝔽_ℓ)`.  (Induction on `s` with `lengthEuler_additive` applied to
`0 → Fᵢ → Fᵢ₊₁ → const(𝔽_ℓ) → 0`.) -/
theorem lengthEuler_of_simpleSeries {k : Type u} [Field k] [Fintype k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar]
    [Algebra k kbar] (ℓ n : ℕ)
    (A : EtaleModules.{u, 0} (ZMod (ℓ ^ (n + 1))) X)
    (hS : HasFiniteLength (ZMod (ℓ ^ (n + 1))) f j kbar
      ((constantSheaf (smallEtaleTopology X)
        (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))).obj (residueModule.{u} ℓ n)))
    (Xs : RelSeries (SimpleConstantStep.{u} ℓ n A))
    (h0 : IsZero (Subobject.underlying.obj Xs.head)) (h1 : IsIso Xs.last.arrow) :
    HasFiniteLength (ZMod (ℓ ^ (n + 1))) f j kbar A ∧
      lengthEuler (ZMod (ℓ ^ (n + 1))) f j kbar A =
        Xs.length * lengthEuler (ZMod (ℓ ^ (n + 1))) f j kbar
          ((constantSheaf (smallEtaleTopology X)
            (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))).obj (residueModule.{u} ℓ n)) := by
  set c := (constantSheaf (smallEtaleTopology X)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))).obj (residueModule.{u} ℓ n) with hc
  have key : ∀ Ys : RelSeries (SimpleConstantStep.{u} ℓ n A),
      HasFiniteLength _ f j kbar (Subobject.underlying.obj Ys.head) →
      HasFiniteLength _ f j kbar (Subobject.underlying.obj Ys.last) ∧
        lengthEuler _ f j kbar (Subobject.underlying.obj Ys.last) =
          lengthEuler _ f j kbar (Subobject.underlying.obj Ys.head) + Ys.length * lengthEuler _ f j
            kbar c := by
    intro Ys
    induction Ys using RelSeries.inductionOn' with
    | singleton x => intro h; simpa using h
    | snoc p x hx ih =>
      intro h
      obtain ⟨ih1, ih2⟩ := ih (by simpa using h)
      obtain ⟨hle, ⟨e⟩⟩ := id hx
      obtain ⟨s1, s2⟩ := lengthEuler_step hle e ih1 hS
      have hl : (p.snoc x hx).last = x := RelSeries.last_snoc p x hx
      have hh : (p.snoc x hx).head = p.head := RelSeries.head_snoc p x hx
      have hn : (p.snoc x hx).length = p.length + 1 := RelSeries.snoc_length p x hx
      rw [hl, hh, hn]
      refine ⟨s1, ?_⟩
      rw [s2, ih2]; push_cast; ring
  obtain ⟨z1, z2⟩ := hasFiniteLength_of_isZero (Λ := ZMod (ℓ ^ (n + 1))) (f := f) (j := j)
    (kbar := kbar) h0
  obtain ⟨k1, k2⟩ := key Xs z1
  rw [z2, zero_add] at k2
  have e : Subobject.underlying.obj Xs.last ≅ A := asIso Xs.last.arrow
  exact ⟨hasFiniteLength_of_iso e k1, by rw [← lengthEuler_of_iso e, k2]⟩

end SimpleSeries

section Key

variable (B : BigEtaleSite.{u}) (ℓ : ℕ)

variable [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
  ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
    (SmallEtale.topology B S.1 S.property)
    (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
variable [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
  HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
variable [Fact ℓ.Prime]

variable {k : Type u} [Field k] [Fintype k] (kbar : Type u) [Field kbar] [Algebra k kbar]
  (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)

section PerScheme

variable (X : B.Scheme)
  [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B X.1 X.property)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [AlgebraicGeometry.IsNoetherian X.1]
  (f : X.1 ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (j : CompactificationOf (Over.mk f))

omit [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] in
/-- **(L1 bridge)** For the constant system on `X`, the length Euler characteristic of the level
`Λₙ` is `(n+1)·r` with `r ∈ ℤ` the alternating rank of a bounded free model of `RΓ_c(X_k̄, Λₙ)`,
i.e. `r ≡ Tr(id | Kₙ)` modulo `ℓⁿ⁺¹` (see `LengthEuler.lean`, for the pure algebra:
length is additive on bounded complexes of finite free modules and `length Λₙ = n+1`). -/
theorem lengthEuler_levelComplex_eq_mul_trace
    (hF : ∀ n, PowExact ℓ (n + 1)
      (LAdicSheaf.etaleLevel B X ℓ (LAdicSheaf.constantSystem B X ℓ) n))
    (hP : ∀ n, StacksDraft.Perfect.IsPerfect (DerivedCategory.Plus.ι.obj
      (compactSupportFrobeniusCohomology.{u, 0} (ZMod (ℓ ^ (n + 1))) f j kbar
        (LAdicSheaf.levelComplex B X ℓ (LAdicSheaf.constantSystem B X ℓ) n)))) (n : ℕ) :
    ∃ r : ℤ, lengthEulerPlus (ZMod (ℓ ^ (n + 1))) f j kbar
        (LAdicSheaf.levelComplex B X ℓ (LAdicSheaf.constantSystem B X ℓ) n) = (n + 1) * r ∧
      (r : ZMod (ℓ ^ (n + 1))) = traceAtLevel ((LAdicSheaf.geometricPerfectTower B X ℓ f j kbar
        p q hcard (LAdicSheaf.constantSystem B X ℓ) hF hP).pow 0) n := by
  have : Fact (1 < ℓ ^ (n + 1)) :=
    ⟨Nat.one_lt_pow (Nat.succ_ne_zero n) (Fact.out : ℓ.Prime).one_lt⟩
  have : Nontrivial (ZMod (ℓ ^ (n + 1))) := ZMod.nontrivial _
  have : IsLocalRing (ZMod (ℓ ^ (n + 1))) :=
    IsLocalRing.of_surjective' (PadicInt.toZModPow (p := ℓ) (n + 1)) (ZMod.ringHom_surjective _)
  set K := DerivedCategory.Plus.ι.obj
      (compactSupportFrobeniusCohomology.{u, 0} (ZMod (ℓ ^ (n + 1))) f j kbar
        (LAdicSheaf.levelComplex B X ℓ (LAdicSheaf.constantSystem B X ℓ) n)) with hK
  obtain ⟨P, a, b, ha, hb, hfinite, hproj, ⟨e0⟩⟩ := hP n
  let e := e0.symm
  have : P.IsStrictlyGE a := ha
  have : P.IsStrictlyLE b := hb
  have : ∀ i, Module.Finite (ZMod (ℓ ^ (n + 1))) (P.X i) := fun i => hfinite i
  have : ∀ i, Module.Projective (ZMod (ℓ ^ (n + 1))) (P.X i) := fun i => hproj i
  have hfree : ∀ i, Module.Free (ZMod (ℓ ^ (n + 1))) (P.X i) := fun i =>
    Module.free_of_flat_of_isLocalRing
  have hfin_supp : (Function.support fun i : ℤ =>
      altSign i * (Module.finrank (ZMod (ℓ ^ (n + 1))) (P.X i) : ℤ)).Finite := by
    refine (Set.finite_Icc a b).subset fun i hi => ?_
    by_contra hni
    apply hi
    have : Limits.IsZero (P.X i) := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hni
      rcases hni with hni | hni
      · exact P.isZero_of_isStrictlyGE a i hni
      · exact P.isZero_of_isStrictlyLE b i hni
    have : Subsingleton (P.X i) := ModuleCat.isZero_iff_subsingleton.mp this
    simp [Module.finrank_zero_of_subsingleton]
  have hH : ∀ i : ℤ, Module.length (ZMod (ℓ ^ (n + 1)))
      (compactSupportFrobeniusCohomologyGroup.{u, 0} (ZMod (ℓ ^ (n + 1))) f j kbar
        (LAdicSheaf.levelComplex B X ℓ (LAdicSheaf.constantSystem B X ℓ) n) i) =
      Module.length (ZMod (ℓ ^ (n + 1))) (P.homology i) := by
    intro i
    have e1 : (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1)))) i).obj
        K ≅ P.homology i :=
      (DerivedCategory.homologyFunctor _ i).mapIso e.symm ≪≫
        (DerivedCategory.homologyFunctorFactors _ i).app P
    exact e1.toLinearEquiv.length_eq
  refine ⟨∑ᶠ i : ℤ, altSign i * (Module.finrank (ZMod (ℓ ^ (n + 1))) (P.X i) : ℤ), ?_, ?_⟩
  · have := finsum_alt_flen_homology_free ℓ n P a b
    rw [← this]
    unfold lengthEulerPlus
    refine finsum_congr fun i => ?_
    rw [hH i]
    simp only [altSign, flen]
  · rw [traceAtLevel_pow_zero_eq_alternating_rank _ n P
      ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, fun i => ⟨hproj i, hfinite i⟩⟩ e hfree]
    refine Eq.trans (map_finsum (Int.castRingHom (ZMod (ℓ ^ (n + 1)))) hfin_supp) ?_
    refine finsum_congr fun i => ?_
    by_cases hi : Even i <;> simp [altSign, hi]

omit [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] in
/-- **The constant level `Λₙ` is `n+1` copies of `𝔽_ℓ`:** `λ(Λₙ) = (n+1) · λ(𝔽_ℓ)`, from
`constantSheaf_simple_filtration` and `lengthEuler_of_simpleSeries`, via the identification of the
level complex of `constantSystem` with the constant sheaf `Λₙ`. -/
theorem lengthEuler_levelComplex_eq_mul_residue (n : ℕ)
    (hS : HasFiniteLength (ZMod (ℓ ^ (n + 1))) f j kbar
      ((constantSheaf (smallEtaleTopology X.1) (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))).obj
        (residueModule.{u} ℓ n))) :
    lengthEulerPlus (ZMod (ℓ ^ (n + 1))) f j kbar
        (LAdicSheaf.levelComplex B X ℓ (LAdicSheaf.constantSystem B X ℓ) n) =
      (n + 1) * lengthEuler (ZMod (ℓ ^ (n + 1))) f j kbar
        ((constantSheaf (smallEtaleTopology X.1) (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))).obj
          (residueModule.{u} ℓ n)) := by
  set Λn := ZMod (ℓ ^ (n + 1))
  let C : EtaleModules.{u, 0} Λn X.1 :=
    (constantSheaf (smallEtaleTopology X.1) (ModuleCat.{u + 1} Λn)).obj
      (ModuleCat.of _ (ULift.{u + 1} Λn))
  let e : LAdicSheaf.etaleLevel B X ℓ (LAdicSheaf.constantSystem B X ℓ) n ≅ C :=
    LAdicSheaf.etaleLevelConstantSystemIso B X ℓ n
  have h1 : lengthEulerPlus Λn f j kbar
      (LAdicSheaf.levelComplex B X ℓ (LAdicSheaf.constantSystem B X ℓ) n) =
      lengthEuler Λn f j kbar C := by
    refine lengthEulerPlus_congr_iso f j kbar ?_
    exact (Stacks.DerivedIndexing.singlePlusFunctor _ 0).mapIso e
  obtain ⟨Xs, hlen, h0, h1'⟩ := constantSheaf_simple_filtration.{u} (U := X.1) ℓ n
  obtain ⟨_, h2⟩ := lengthEuler_of_simpleSeries f j kbar ℓ n C hS Xs h0 h1'
  rw [h1, h2, hlen]
  push_cast
  rfl

end PerScheme

section Finiteness

variable [IsAlgClosed kbar] [Algebra.IsAlgebraic k kbar]
  (X : B.Scheme) [AlgebraicGeometry.IsNoetherian X.1]
  (f : X.1 ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (j : CompactificationOf (Over.mk f))

/-- **`Hⁱ_c(X_k̄, G)` is finite, and zero outside `[0, 2 d]`**, for a constructible sheaf `G` of
`ℤ/ℓᵐ`-modules on a separated finite type `k`-scheme `X` (`k` finite): finiteness is Stacks 0GL0
over `k̄` (`finite_compactSupportSheafCohomology_zmod_of_isConstructible`, with 0GKV over
Noetherian bases), vanishing above `2 dim X` is Tag 095U, and below `0` is trivial. -/
theorem hasFiniteLength_of_isConstructible (N : ℕ)
    (G : EtaleModules.{u, 0} (ZMod (ℓ ^ N)) X.1)
    (hG : IsBigSiteConstructibleEtaleModule B X (ZMod (ℓ ^ N)) G) :
    HasFiniteLength (ZMod (ℓ ^ N)) f j kbar G := by
  have : NeZero (ℓ ^ N) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  have hfin : ∀ i : ℤ, Finite (compactSupportFrobeniusCohomologyGroup.{u, 0} (ZMod (ℓ ^ N)) f j
      kbar ((Stacks.DerivedIndexing.singlePlusFunctor _ 0).obj G) i) := fun i =>
    finite_compactSupportSheafCohomology_zmod_of_isConstructible B X f j kbar ℓ N
      (fun _ _ f _ _ _ hdim _ ℓ _ q =>
        isConstructibleEtaleModule_rightDerivedConstantUnit_of_isNoetherian _ f hdim ℓ q) G hG i
  refine ⟨fun i => ?_, ?_⟩
  · have := hfin i
    exact lt_top_iff_ne_top.2 (Module.length_ne_top_iff.2
      (isFiniteLength_iff_isNoetherian_isArtinian.2 ⟨inferInstance, inferInstance⟩))
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, topologicalKrullDim X.1 ≤ d := by
      by_cases hX : IsEmpty X.1
      · exact ⟨0, by rw [(topologicalKrullDim_eq_bot_iff_isEmpty _).2 hX]; exact bot_le⟩
      · rw [not_isEmpty_iff] at hX
        have : IsProper j.toBase := j.property.2
        have hne : Nonempty (j.obj.right.left : Scheme.{u}) := ⟨j.immersion hX.some⟩
        obtain ⟨d', hd'⟩ := exists_topologicalKrullDim_eq_natCast_of_isProper k j.toBase hne
        exact ⟨d', hd' ▸ j.immersion.isOpenEmbedding.isInducing.topologicalKrullDim_le⟩
    refine (Set.finite_Icc (0 : ℤ) (2 * (d : ℤ))).subset fun i hi => ?_
    by_contra hni
    apply hi
    have hz : IsZero (compactSupportFrobeniusCohomologyGroup.{u, 0} (ZMod (ℓ ^ N)) f j kbar
        ((Stacks.DerivedIndexing.singlePlusFunctor _ 0).obj G) i) := by
      by_cases hneg : i < 0
      · have : ((sheafSingleComplex (ZMod (ℓ ^ N))).obj G).obj.IsStrictlyGE 0 := by
          change CochainComplex.IsStrictlyGE ((HomologicalComplex.single _
            (ComplexShape.up ℤ) 0).obj G) 0
          infer_instance
        have : (compactSupportFrobeniusCohomology.{u, 0} (ZMod (ℓ ^ N)) f j kbar
            ((Stacks.DerivedIndexing.singlePlusFunctor _ 0).obj G)).IsGE 0 :=
          isGE_compactSupportFrobeniusFunctor_obj.{u, 0} (ZMod (ℓ ^ N)) f j kbar
            ((sheafSingleComplex (ZMod (ℓ ^ N))).obj G) 0
        exact DerivedCategory.Plus.isZero_homology_of_isGE _ 0 i hneg
      · exact isZero_compactSupportFrobeniusCohomologyGroup_single_of_topologicalKrullDim_le f j
          kbar (ℓ ^ N) G d hd i (by simp only [Set.mem_Icc, not_and, not_le] at hni; omega)
    have : Subsingleton (compactSupportFrobeniusCohomologyGroup.{u, 0} (ZMod (ℓ ^ N)) f j kbar
        ((Stacks.DerivedIndexing.singlePlusFunctor _ 0).obj G) i) :=
      ModuleCat.subsingleton_of_isZero hz
    exact Module.length_eq_zero

/-- **Discharge of the finiteness hypothesis `hS` of `chi_mul_of_qGroupCover`**: for `X` separated
of finite type over a finite field `k`, the groups `Hⁱ_c(X_k̄, const 𝔽_ℓ)` are finite (as
`Λₙ`-modules, of finite length) and vanish outside `[0, 2 dim X]` (finitely many nonzero). -/
theorem hasFiniteLength_constantSheaf_residue (n : ℕ) :
    HasFiniteLength (ZMod (ℓ ^ (n + 1))) f j kbar
      ((constantSheaf (smallEtaleTopology X.1) (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))).obj
        (residueModule.{u} ℓ n)) := by
  have : NeZero (ℓ ^ (n + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  have hM : Module.Finite (ZMod (ℓ ^ (n + 1))) (residueModule.{u} ℓ n) :=
    Module.Finite.equiv (ULift.moduleEquiv (R := ZMod (ℓ ^ (n + 1)))).symm
  exact hasFiniteLength_of_isConstructible B ℓ kbar X f j (n + 1) _
    (isConstructibleEtaleModule_constantSheaf_of_finite B X (ZMod (ℓ ^ (n + 1))) _ hM)

end Finiteness

/-- **`RΓ_c(Z, Λₙ) ≅ RΓ_c(W, π_*Λₙ)`, `π_*Λₙ ≅ D(Λₙ[H])|_{Λₙ}`** at the level of lengths:
`H^i_c(Z_k̄, Λₙ) ≅ H^i_c(W_k̄, G.regularDescentRestrictScalars)` for a finite étale Galois covering
`G` of `W` with `Z ≅ G.cover.left` over `k`.  (Compact support for the finite morphism `π`:
the compactification of `Z` is the normalisation of `W̄` in `Z` / see `CoverCompactification.lean`;
independence of the compactification; `coverDescentIso` of `CoverDeckRegularDescent.lean`.) -/
theorem lengthEuler_cover (W Z : B.Scheme)
    [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B W.1 W.property)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
    [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B Z.1 Z.property)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
    [AlgebraicGeometry.IsNoetherian W.1] [AlgebraicGeometry.IsNoetherian Z.1]
    (fW : W.1 ⟶ Spec (.of k)) [LocallyOfFiniteType fW] [QuasiCompact fW] [IsSeparated fW]
    (jW : CompactificationOf (Over.mk fW))
    (fZ : Z.1 ⟶ Spec (.of k)) [LocallyOfFiniteType fZ] [QuasiCompact fZ] [IsSeparated fZ]
    (jZ : CompactificationOf (Over.mk fZ))
    {H : Type} [Group H] [Fintype H] (G : EtaleGaloisCovering W.1 H) [IsFinite G.cover.hom]
    [IsReduced Z.1] (e : Z.1 ≅ G.cover.left)
    (he : fZ = e.hom ≫ G.cover.hom ≫ fW) (n : ℕ) :
    lengthEulerPlus (ZMod (ℓ ^ (n + 1))) fZ jZ kbar
        (LAdicSheaf.levelComplex B Z ℓ (LAdicSheaf.constantSystem B Z ℓ) n) =
      lengthEuler (ZMod (ℓ ^ (n + 1))) fW jW kbar
        (G.regularDescentRestrictScalars (A := ZMod (ℓ ^ (n + 1)))) := by
  set Λn := ZMod (ℓ ^ (n + 1))
  let φ : Z.1 ⟶ W.1 := e.hom ≫ G.cover.hom
  have hf : fZ = φ ≫ fW := by rw [he, Category.assoc]
  let K := LAdicSheaf.levelComplex B Z ℓ (LAdicSheaf.constantSystem B Z ℓ) n
  have hK : ∀ m, ∃ r : ℕ, 0 < r ∧ r • 𝟙 (K.obj.X m) = 0 := fun m =>
    ⟨ℓ ^ (n + 1), pow_pos (Fact.out : ℓ.Prime).pos _,
      etaleModules_pow_nsmul_id (p := ℓ) (m := n + 1) _⟩
  have h1 : lengthEulerPlus Λn fZ jZ kbar K =
      lengthEulerPlus Λn fW jW kbar ((etaleModuleDirectImage.{u, 0} Λn
        φ).mapCochainComplexPlus.obj K) := by
    unfold lengthEulerPlus
    refine finsum_congr fun i => ?_
    obtain ⟨e'⟩ := exists_compactSupportCohomologyGroupIso_directImage fW jW kbar φ fZ hf jZ K hK i
    rw [e'.toLinearEquiv.length_eq]
  rw [h1]
  let eL : LAdicSheaf.etaleLevel B Z ℓ (LAdicSheaf.constantSystem B Z ℓ) n ≅
      (constantSheaf (smallEtaleTopology Z.1) (ModuleCat.{u + 1} Λn)).obj
        (ModuleCat.of _ (ULift.{u + 1} Λn)) :=
    LAdicSheaf.etaleLevelConstantSystemIso B Z ℓ n
  refine lengthEulerPlus_congr_iso fW jW kbar ?_
  exact (etaleModuleDirectImage.{u, 0} Λn φ).mapCochainComplexPlus.mapIso
      ((Stacks.DerivedIndexing.singlePlusFunctor _ 0).mapIso eL) ≪≫
    mapCochainComplexPlusSinglePlusIso (etaleModuleDirectImage.{u, 0} Λn φ) _ ≪≫
    (Stacks.DerivedIndexing.singlePlusFunctor _ 0).mapIso
      (directImage_constantSheaf_iso_regularDescent Λn G e)

include hcard in
/-- **(Key) `χ(Z) = #H · χ(W)`** for a finite étale Galois covering `Z → W` of separated finite type
`k`-schemes whose group `H` is an `ℓ`-group, `Z` connected, `ℓ ≠ char k` (the latter is hidden in
the perfectness/`PowExact` hypotheses `hF*`, `hP*`, to be discharged for the constant system by
), and `RΓ_c(W_k̄, 𝔽_ℓ)` of finite length cohomology (`hS`).

Proof (notes/CS-E3.md §2.4): at each level `n`, `(n+1) r_Z = λ_Z(Λₙ) = λ_W(D(Λₙ[H])) =
(n+1) #H λ_W(𝔽_ℓ) = #H λ_W(Λₙ) = (n+1) #H r_W`, so `r_Z = #H r_W` in `ℤ`; and `χ ≡ r` mod
`ℓⁿ⁺¹` by L0. Hence `ℓⁿ⁺¹ ∣ χ(Z) - #H χ(W)` for all `n`. -/
theorem chi_mul_of_qGroupCover (W Z : B.Scheme)
    [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B W.1 W.property)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
    [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B Z.1 Z.property)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
    [AlgebraicGeometry.IsNoetherian W.1] [AlgebraicGeometry.IsNoetherian Z.1]
    (fW : W.1 ⟶ Spec (.of k)) [LocallyOfFiniteType fW] [QuasiCompact fW] [IsSeparated fW]
    (jW : CompactificationOf (Over.mk fW))
    (fZ : Z.1 ⟶ Spec (.of k)) [LocallyOfFiniteType fZ] [QuasiCompact fZ] [IsSeparated fZ]
    (jZ : CompactificationOf (Over.mk fZ))
    {H : Type} [Group H] [Fintype H] (G : EtaleGaloisCovering W.1 H) [ConnectedSpace G.cover.left]
    [IsFinite G.cover.hom] [IsReduced Z.1] (e : Z.1 ≅ G.cover.left)
      (he : fZ = e.hom ≫ G.cover.hom ≫ fW) (hH : IsPGroup ℓ H)
    (hFW : ∀ n, PowExact ℓ (n + 1)
      (LAdicSheaf.etaleLevel B W ℓ (LAdicSheaf.constantSystem B W ℓ) n))
    (hPW : ∀ n, StacksDraft.Perfect.IsPerfect (DerivedCategory.Plus.ι.obj
      (compactSupportFrobeniusCohomology.{u, 0} (ZMod (ℓ ^ (n + 1))) fW jW kbar
        (LAdicSheaf.levelComplex B W ℓ (LAdicSheaf.constantSystem B W ℓ) n))))
    (hFZ : ∀ n, PowExact ℓ (n + 1)
      (LAdicSheaf.etaleLevel B Z ℓ (LAdicSheaf.constantSystem B Z ℓ) n))
    (hPZ : ∀ n, StacksDraft.Perfect.IsPerfect (DerivedCategory.Plus.ι.obj
      (compactSupportFrobeniusCohomology.{u, 0} (ZMod (ℓ ^ (n + 1))) fZ jZ kbar
        (LAdicSheaf.levelComplex B Z ℓ (LAdicSheaf.constantSystem B Z ℓ) n))))
    (hS : ∀ n : ℕ, HasFiniteLength (ZMod (ℓ ^ (n + 1))) fW jW kbar
      ((constantSheaf (smallEtaleTopology W.1) (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))).obj
        (residueModule.{u} ℓ n))) :
    eulerChar B Z ℓ fZ jZ kbar (LAdicSheaf.constantSystem B Z ℓ) =
      Fintype.card H * eulerChar B W ℓ fW jW kbar (LAdicSheaf.constantSystem B W ℓ) := by
  have hℓ : 1 < ℓ := (Fact.out : ℓ.Prime).one_lt
  have key : ∀ n : ℕ, ((eulerChar B Z ℓ fZ jZ kbar (LAdicSheaf.constantSystem B Z ℓ) -
      Fintype.card H * eulerChar B W ℓ fW jW kbar (LAdicSheaf.constantSystem B W ℓ) : ℤ) :
        ZMod (ℓ ^ (n + 1))) = 0 := by
    intro n
    obtain ⟨rZ, hZ1, hZ2⟩ := lengthEuler_levelComplex_eq_mul_trace B ℓ kbar p q hcard Z fZ jZ
      hFZ hPZ n
    obtain ⟨rW, hW1, hW2⟩ := lengthEuler_levelComplex_eq_mul_trace B ℓ kbar p q hcard W fW jW
      hFW hPW n
    obtain ⟨Xs, hlen, h0, h1⟩ := descentSheaf_simple_filtration G ℓ n hH
    obtain ⟨-, hD⟩ := lengthEuler_of_simpleSeries fW jW kbar ℓ n _ (hS n) Xs h0 h1
    have hc := lengthEuler_cover B ℓ kbar W Z fW jW fZ jZ G e he n
    have hconst := lengthEuler_levelComplex_eq_mul_residue B ℓ kbar W fW jW n (hS n)
    have hr : rZ = Fintype.card H * rW := by
      have h : ((n : ℤ) + 1) * rZ = ((n : ℤ) + 1) * (Fintype.card H * rW) := by
        rw [← hZ1, hc, hD, hlen, ← mul_assoc, mul_comm _ (Fintype.card H : ℤ) ]
        push_cast
        rw [mul_comm ((n : ℤ) + 1) (Fintype.card H : ℤ), mul_assoc, ← hconst, hW1]
        ring
      exact mul_left_cancel₀ (by positivity) h
    have hL0Z := eulerChar_constantSystem_cast_eq_traceAtLevel B Z ℓ fZ jZ kbar p q hcard
      hFZ hPZ n
    have hL0W := eulerChar_constantSystem_cast_eq_traceAtLevel B W ℓ fW jW kbar p q hcard
      hFW hPW n
    push_cast
    rw [hL0Z, hL0W, ← hZ2, ← hW2, hr]
    push_cast
    ring
  set d := eulerChar B Z ℓ fZ jZ kbar (LAdicSheaf.constantSystem B Z ℓ) -
      Fintype.card H * eulerChar B W ℓ fW jW kbar (LAdicSheaf.constantSystem B W ℓ) with hd
  have hdvd : ((ℓ ^ (d.natAbs + 1) : ℕ) : ℤ) ∣ d :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (key d.natAbs)
  have hlt : d.natAbs < ((ℓ ^ (d.natAbs + 1) : ℕ) : ℤ).natAbs := by
    rw [Int.natAbs_natCast]
    exact lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_left hℓ _ |>.trans' (by
      exact (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)))) 
  have : d = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hlt
  linarith

end Key

end DirichletWeylBound.CharSum
