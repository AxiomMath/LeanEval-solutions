module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ULA
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ExtensionByZero
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.GenericPoint
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocalAcyclicity.ProperLocallyAcyclicSpecialization
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocalAcyclicity.BaseChangeTransfer
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.SmallEtaleDerivedIdentity
public import StacksFrontier.AlgebraicGeometry.PseudoCoherent.PushforwardClosedImmersion
public import StacksFrontier.CategoryTheory.Sites.Cohomology.ChaoticSite.DerivedColimitAlongAnEquivalence

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The generic fibre of the pencil has the cohomology of the monic interval (SS21, Lemma 2.5)

Combining universal local acyclicity of `π : ℙ^t_{B°} → B°` relative to `K = j_!(cover_* Λ)`
(`pencil_isUniversallyLocallyAcyclicRelative`) with the Stacks theorem 0GJU/0GJW
(`isIso_specializationStalk_and_cospecializationMap_of_isProper`), every specialization map of `Rπ_* K` over
`B°` is an isomorphism. As `B°` is irreducible (nonempty open of `𝔸²`) and contains the monic point `(0, 1)`,
all geometric fibres `H^i_c(U_{b̄}, K)` over `B°` are isomorphic to `H^i_c(U_{(0,1)}, K)` (by proper base change,
the stalk of `Rπ_* K` at `b̄` is `RΓ(ℙ^t_{b̄}, K) = RΓ_c(U_{b̄}, ·)`), compare node MON of BLUEPRINT-SS21.
In particular on the `l₂`-line `c ↦ (1, c)` the geometric generic fibre at `c = 0` has the cohomology of the
monic interval.
-/

@[expose] public noncomputable section

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard

universe u

namespace ChowlaDraft.Pencil

/-- Derived inverse image along a section followed by a retraction is isomorphic to the
identity. -/
def derivedPullbackCompIdIso {X Y : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ X) (h : a ≫ b = 𝟙 X) :
    smallEtaleDerivedPullbackAb b ⋙ smallEtaleDerivedPullbackAb a ≅
      𝟭 (smallEtaleDerivedCategory X) :=
  have e0 : smallEtalePullbackAb b ⋙ smallEtalePullbackAb a ≅
      𝟭 (Sheaf (smallEtaleTopology X) Ab.{u + 1}) :=
    smallEtalePullbackAbCompIso a b ≪≫ eqToIso (congrArg smallEtalePullbackAb h) ≪≫ smallEtalePullbackAbIdOf _ rfl
  (Stacks.DerivedCategoryComparisons.mapDerivedCategoryCompIso _ _).symm ≪≫
    Stacks.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _ e0 ≪≫
    Stacks.CategoryHomology.mapDerivedCategoryIdIso

/-- Universal local acyclicity implies local acyclicity (base change along the identity of `S`). -/
theorem isLocallyAcyclicRelative_of_isUniversallyLocallyAcyclicRelative
    (B : BigEtaleSite.{u}) {X S : Scheme.{u}} (hX : B.Contains X) (hS : B.Contains S) (f : X ⟶ S)
    (K : smallEtaleDerivedCategory X) (h : IsUniversallyLocallyAcyclicRelative f K) :
    IsLocallyAcyclicRelative B hX hS f K := by
  obtain ⟨e, he, he2⟩ : ∃ e : X ⟶ pullback f (𝟙 S),
      e ≫ pullback.fst f (𝟙 S) = 𝟙 X ∧ e ≫ pullback.snd f (𝟙 S) = f :=
    ⟨pullback.lift (𝟙 X) f (by simp), pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have hXP : B.Contains (pullback f (𝟙 S)) := by
    have : IsIso (pullback.fst f (𝟙 S)) := inferInstance
    unfold BigEtaleSite.Contains at *
    rwa [Scheme.size_congr (asIso (pullback.fst f (𝟙 S)))]
  have hsq : IsPullback e f (pullback.snd f (𝟙 S)) (𝟙 S) := by
    have : IsIso e := ⟨pullback.fst f (𝟙 S), he, by
      apply pullback.hom_ext
      · rw [Category.assoc, he]; simp
      · rw [Category.assoc, he2, pullback.condition]; simp⟩
    exact IsPullback.of_horiz_isIso ⟨by simp [he2]⟩
  intro x t
  have h1 := h S (𝟙 S) B hXP hS
  have h2 := isLocallyAcyclicAt_of_isIntegralHom B hXP hS hS hX hsq
    ((smallEtaleDerivedPullbackAb (pullback.fst f (𝟙 S))).obj K) (x' := x) (h1 (x.map e))
  exact (NatTrans.isIso_app_iff_of_iso _ ((derivedPullbackCompIdIso e _ he).app K)).1 (h2 t)

section Pencil

variable (k : Type u) [Field k] [DecidableEq k] (f g : k[X]) (t : ℕ)

/-- **Lemma 2.5 (specialization maps over the good locus are isomorphisms).** In the situation of
`pencil_isUniversallyLocallyAcyclicRelative`, for every geometric point `s` of the good open `V` and every
geometric point `t'` of `Spec 𝒪^{sh}_{V,s}`, the specialization map `(Rπ_* K)_s ⟶ (Rπ_* K)_{t'}` is an
isomorphism (Stacks 0GJW applied to the proper morphism `ℙ^t_V → V`).
(Boundedness below and torsion of `K = j_!(cover_* Λ)` are hypotheses here; they follow from the
construction of `K`.) -/
theorem pencil_isIso_specialization [IsAlgClosed k] (hg : g.Monic) (h2 : (2 : k) ≠ 0)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (hℓ : IsUnit (ℓ : k))
    (C : PencilCompactification k f g t) (K : smallEtaleDerivedCategory C.Xbar)
    (hK : IsExtensionByZero C.j K
      (kummerSheafComplex (algebraMap (FibreRing k t) (AffineRing k f g t) (pencilNorm k f g t)) ℓ))
    (V : (pencilBase k).Opens) (hV : IsGoodOpen k f g t V)
    (m : ℤ) (hKm : ((smallEtaleDerivedPullbackAb (C.π ⁻¹ᵁ V).ι).obj K).IsGE m)
    (hKt : Stacks.Torsion.torsionCohomologyProperty.{u + 1} (smallEtaleTopology (C.π ⁻¹ᵁ V : Scheme.{u}))
      ((smallEtaleDerivedPullbackAb (C.π ⁻¹ᵁ V).ι).obj K))
    (B : BigEtaleSite.{u}) (hX : B.Contains (C.π ⁻¹ᵁ V : Scheme.{u})) (hS : B.Contains (V : Scheme.{u}))
    (s : GeometricPoint (V : Scheme.{u})) (t' : GeometricPoint (strictHenselization B (V : Scheme.{u}) hS s)) :
    IsIso ((smallEtaleDerivedSpecializationStalkAbAt B (V : Scheme.{u}) hS s t').app
      ((smallEtaleDerivedPushforwardAb (C.π ∣_ V)).obj
        ((smallEtaleDerivedPullbackAb (C.π ⁻¹ᵁ V).ι).obj K))) := by
  have hula := pencil_isUniversallyLocallyAcyclicRelative k f g t hg h2 ℓ hℓ2 hℓ C K hK V hV
  have hla := isLocallyAcyclicRelative_of_isUniversallyLocallyAcyclicRelative B hX hS (C.π ∣_ V) _ hula
  haveI : IsProper (C.π ∣_ V) := inferInstance
  exact (isIso_specializationStalk_and_cospecializationMap_of_isProper B hX hS (C.π ∣_ V) s t' _ m hKm
    hla hKt).1

/-- **Existence of `K = j_! L`** on the compactification `X̄ = ℙ^t_B`, bounded below (`≥ 0`) with
torsion cohomology sheaves. -/
theorem exists_pencil_K (ℓ : ℕ) [Fact ℓ.Prime] (C : PencilCompactification k f g t) :
    ∃ K : smallEtaleDerivedCategory C.Xbar,
      IsExtensionByZero C.j K
        (kummerSheafComplex (algebraMap (FibreRing k t) (AffineRing k f g t) (pencilNorm k f g t)) ℓ) ∧
      K.IsGE 0 ∧
      Stacks.Torsion.torsionCohomologyProperty.{u + 1} C.Xbar.smallEtaleTopology K :=
  exists_isExtensionByZero C.j _ 0 (isGE_kummerSheafComplex _ ℓ)
    (torsionCohomologyProperty_kummerSheafComplex _ ℓ)

/-- The restriction of `K` to `ℙ^t_V` is bounded below and has torsion cohomology sheaves. -/
theorem pencil_K_restriction (C : PencilCompactification k f g t) (V : (pencilBase k).Opens)
    (K : smallEtaleDerivedCategory C.Xbar) (hK0 : K.IsGE 0)
    (hKt : Stacks.Torsion.torsionCohomologyProperty.{u + 1} C.Xbar.smallEtaleTopology K) :
    ((smallEtaleDerivedPullbackAb (C.π ⁻¹ᵁ V).ι).obj K).IsGE 0 ∧
      Stacks.Torsion.torsionCohomologyProperty.{u + 1} (C.π ⁻¹ᵁ V : Scheme.{u}).smallEtaleTopology
        ((smallEtaleDerivedPullbackAb (C.π ⁻¹ᵁ V).ι).obj K) :=
  ⟨isGE_mapDerivedCategory_obj _ K 0 hK0, torsionCohomologyProperty_smallEtaleDerivedPullbackAb _ K hKt⟩

/-- A good open (nonempty, containing the monic point `(0,1)`) of the base is irreducible. -/
theorem irreducibleSpace_of_isGoodOpen (V : (pencilBase k).Opens) (hV : IsGoodOpen k f g t V) :
    IrreducibleSpace (V : Scheme.{u}) := by
  have hne : Nonempty V := ⟨⟨baseClosedPoint k (0, 1), (hV _).2 (zero_one_mem_goodLocus f g t)⟩⟩
  have : IsIntegral (pencilBase k) := by unfold pencilBase; infer_instance
  have : IsIntegral (V : Scheme.{u}) := inferInstance
  exact irreducibleSpace_of_isIntegral _

/-- **Cohomological GEN consequence (SS21 Lemma 2.5).** Let `V` be a good open of the base (irreducible, containing
the monic point `(0,1)`), `K = j_!(cover_* Λ)` on `ℙ^t_B` (bounded below with torsion cohomology sheaves). Then for
any two geometric points `s₁, s₂` of `V` the cohomology of the geometric fibres of `ℙ^t_V ⟶ V` with coefficients in
`K` agree: `RΓ(ℙ^t_{s₁}, K) ≅ RΓ(ℙ^t_{s₂}, K)`.

Proof: both specialize from geometric generic points (`pencil_isIso_specialization`, stalks of `Rπ_* K` are
unchanged), whose stalks are isomorphic (`exists_stalk_iso_specializations`); and the stalk of `Rπ_* K` at `s` is
`RΓ(ℙ^t_s, K)` by proper base change (`nonempty_stalk_iso_globalSections_geometricFibre`). -/
theorem pencil_fibre_cohomology_iso [IsAlgClosed k] (hg : g.Monic) (h2 : (2 : k) ≠ 0)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (hℓ : IsUnit (ℓ : k))
    (C : PencilCompactification k f g t) (K : smallEtaleDerivedCategory C.Xbar)
    (hK : IsExtensionByZero C.j K
      (kummerSheafComplex (algebraMap (FibreRing k t) (AffineRing k f g t) (pencilNorm k f g t)) ℓ))
    (V : (pencilBase k).Opens) (hV : IsGoodOpen k f g t V)
    (hK0 : K.IsGE 0)
    (hKt : Stacks.Torsion.torsionCohomologyProperty.{u + 1} C.Xbar.smallEtaleTopology K)
    (s₁ s₂ : GeometricPoint (V : Scheme.{u})) :
    Nonempty ((smallEtaleDerivedGlobalSections (geometricFibre (C.π ∣_ V) s₁)).obj
        ((smallEtaleDerivedPullbackAb (geometricFibreToSource (C.π ∣_ V) s₁)).obj
          ((smallEtaleDerivedPullbackAb (C.π ⁻¹ᵁ V).ι).obj K)) ≅
      (smallEtaleDerivedGlobalSections (geometricFibre (C.π ∣_ V) s₂)).obj
        ((smallEtaleDerivedPullbackAb (geometricFibreToSource (C.π ∣_ V) s₂)).obj
          ((smallEtaleDerivedPullbackAb (C.π ⁻¹ᵁ V).ι).obj K))) := by
  haveI := irreducibleSpace_of_isGoodOpen k f g t V hV
  obtain ⟨hKm, hKt'⟩ := pencil_K_restriction k f g t C V K hK0 hKt
  have := small_pair.{u} (C.π ⁻¹ᵁ V : Scheme.{u}) (V : Scheme.{u})
  let B : BigEtaleSite.{u} := BigEtaleSite.ofSet {(C.π ⁻¹ᵁ V : Scheme.{u}), (V : Scheme.{u})}
  have hX : B.Contains (C.π ⁻¹ᵁ V : Scheme.{u}) := BigEtaleSite.contains_ofSet _ (by simp)
  have hS : B.Contains (V : Scheme.{u}) := BigEtaleSite.contains_ofSet _ (by simp)
  obtain ⟨t₁, t₂, ⟨e⟩⟩ := exists_stalk_iso_specializations B hS s₁ s₂
  haveI : IsProper (C.π ∣_ V) := inferInstance
  have i₁ := pencil_isIso_specialization k f g t hg h2 ℓ hℓ2 hℓ C K hK V hV 0 hKm hKt' B hX hS s₁ t₁
  have i₂ := pencil_isIso_specialization k f g t hg h2 ℓ hℓ2 hℓ C K hK V hV 0 hKm hKt' B hX hS s₂ t₂
  obtain ⟨a₁⟩ := nonempty_stalk_iso_globalSections_geometricFibre (C.π ∣_ V) _ 0 hKm hKt' s₁
  obtain ⟨a₂⟩ := nonempty_stalk_iso_globalSections_geometricFibre (C.π ∣_ V) _ 0 hKm hKt' s₂
  exact ⟨a₁.symm ≪≫ @asIso _ _ _ _ _ i₁ ≪≫ e.app _ ≪≫ (@asIso _ _ _ _ _ i₂).symm ≪≫ a₂⟩

end Pencil

end ChowlaDraft.Pencil
