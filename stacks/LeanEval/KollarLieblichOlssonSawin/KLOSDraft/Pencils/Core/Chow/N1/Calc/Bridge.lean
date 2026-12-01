module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.NeUnivAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Geometry
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Universal
public import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.OverField
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen

set_option maxSynthPendingDepth 3

/-!
# The component bridge: pieces

Auxiliary lemmas for `KLOS.Chow.N1.Calc.Emb.component_bridge`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits Stacks.ProjectiveCohomology

universe u

namespace KLOS.Chow.N1.Calc.Bridge

open KLOS.Chow.N1 KLOS.Chow.N1.Calc

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)} {m : ℕ}

theorem trdeg_codimOne (hX : NPVar X k f) (d : ℕ) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (y : CodimOne X) :
    letI : Algebra k (X.residueField y.1) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation y.1).hom.toAlgebra
    (Cardinal.toENat (Algebra.trdeg k (X.residueField y.1)) : WithBot ℕ∞) = (d : ℕ) := by
  haveI := hX.isProper
  haveI : IrreducibleSpace X := hX.irreducible
  haveI : LocallyOfFiniteType f := inferInstance
  letI : Algebra k (X.residueField y.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation y.1).hom.toAlgebra
  have h1 := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X f y.1
  have h2 := topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X f y.1
  have h3 : ringKrullDim (X.presheaf.stalk y.1) = 1 := by
    rw [ringKrullDim_stalk_eq_coheight, y.2]; simp
  rw [← h2, hdX, h3] at h1
  generalize Cardinal.toENat (Algebra.trdeg k (X.residueField y.1)) = t at h1 ⊢
  induction t using ENat.recTopCoe with
  | top =>
    simp at h1
    first
      | exact absurd h1 (by simp)
      | exact absurd (WithBot.coe_injective (by simpa using h1 : ((d : ℕ∞) : WithBot ℕ∞) = ((⊤ : ℕ∞) : WithBot ℕ∞))) (by simp)
      | exact absurd h1 (ENat.natCast_ne_top (d + 1))
      | exact absurd h1 (WithTop.natCast_ne_top (d + 1))
      | (norm_cast at h1; exact absurd h1 (ENat.natCast_ne_top (d + 1)))
      | (norm_cast at h1; exact absurd h1 (ENat.coe_ne_top (d + 1)))
      | (cases h1)
      | (norm_cast at h1; cases h1)
  | coe n =>
    have : ((d + 1 : ℕ) : WithBot ℕ∞) = ((n + 1 : ℕ) : WithBot ℕ∞) := by
      rw [h1]; norm_cast
    have h4 : d + 1 = n + 1 := by exact_mod_cast this
    have : n = d := by omega
    subst this; rfl

/-- Some component of `D_y ⊗ Ω` has dimension exactly `d`: Stacks 02FY(3) gives a point `w` of
`X_Ω` over `y` with `trdeg_Ω κ(w) = trdeg_k κ(y) = d`; `closure {w} ⊆ D_y ⊗ Ω`. -/
theorem exists_comp_dim (hX : NPVar X k f) (d : ℕ) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (Ω : Type u) [Field Ω] [Algebra k Ω] (y : CodimOne X) :
    ∃ C : Set (XA f Ω), IsComp (divA f Ω y.1) C ∧ topologicalKrullDim C = (d : ℕ) := by
  haveI := hX.isProper
  haveI : LocallyOfFiniteType f := inferInstance
  haveI : LocallyOfFiniteType (pullback.snd f (specOver k Ω)) := inferInstance
  have hP : IsPullback (pullback.fst f (specOver k Ω)) (pullback.snd f (specOver k Ω)) f
      (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) := IsPullback.of_hasPullback f _
  obtain ⟨w, hw1, -, hw3⟩ :=
    exists_point_eq_ringKrullDim_stalk_and_trdeg_of_isPullback_over_field f hP y.1
  have hty := trdeg_codimOne hX d hdX y
  have hcl := topologicalKrullDim_closure_singleton_eq_trdeg Ω (XA f Ω)
    (pullback.snd f (specOver k Ω)) w
  have hdw : topologicalKrullDim (closure ({w} : Set (XA f Ω))) = (d : ℕ) := by
    rw [hcl, ← hty]
    exact congrArg (fun t : ℕ∞ => (t : WithBot ℕ∞)) hw3.symm
  have hwdiv : closure ({w} : Set (XA f Ω)) ⊆ divA f Ω y.1 := by
    refine closure_minimal ?_ (isClosed_divA hX d hdX Ω y)
    intro z hz
    rw [Set.mem_singleton_iff.1 hz]
    show pullback.fst f (specOver k Ω) w ∈ closure {y.1}
    rw [hw1]; exact subset_closure rfl
  obtain ⟨C, hC, hwC⟩ := IsComp.exists_superset (isIrreducible_singleton.closure) hwdiv
  refine ⟨C, hC, le_antisymm ?_ ?_⟩
  · exact dim_le_divA hX d hdX Ω y C hC.2.1
  · rw [← hdw]; exact topologicalKrullDim_le_of_subset hwC

/-- Every component of `D_y ⊗ Ω` has dimension `d` (Galois-conjugate to the one of `exists_comp_dim`). -/
theorem dim_comp_eq (hX : NPVar X k f) (d : ℕ) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (y : CodimOne X) (Γ : Set (XA f Ω))
    (hΓ : IsComp (divA f Ω y.1) Γ) : topologicalKrullDim Γ = (d : ℕ) := by
  obtain ⟨C, hC, hCd⟩ := exists_comp_dim hX d hdX Ω y
  obtain ⟨σ, hσ⟩ := exists_aut_comp hX d hdX Ω y Γ C hΓ hC
  rw [← hσ, ← hCd]
  exact dim_image_embedding (xmapHomeo (f := f) σ).isEmbedding C

section Closed

variable (ι : X ⟶ PS m k) (hf : f = ι ≫ projModelToSpec k m)
  (Ω : Type u) [Field Ω] [Algebra k Ω]

theorem isClosedImmersion_jA (hι : IsClosedImmersion ι) : IsClosedImmersion (jA ι hf Ω) :=
  MorphismProperty.of_isPullback (jA_isPullback Ω ι hf).flip hι

theorem isClosedEmbedding_jA (hι : IsClosedImmersion ι) :
    Topology.IsClosedEmbedding (jA ι hf Ω).base :=
  haveI := isClosedImmersion_jA ι hf Ω hι
  IsClosedImmersion.isClosedEmbedding (jA ι hf Ω)

variable {Ω}

/-- Specialisation in `X_Ω` is inclusion of the attached homogeneous primes. -/
theorem specializes_iff_ptA_le (hι : IsClosedImmersion ι) {a b : XA f Ω} :
    a ⤳ b ↔ ptA ι hf Ω a ≤ ptA ι hf Ω b := by
  rw [← (isClosedEmbedding_jA ι hf Ω hι).isInducing.specializes_iff, specializes_iff_mem_closure]
  exact (ProjectiveSpectrum.le_iff_mem_closure _ _ _).symm

end Closed

/-- `map φ 𝔭 ≤ core Q` for a prime `Q ⊇ map φ 𝔭` and `𝔭` homogeneous. -/
theorem map_le_homogeneousCore (𝔭 : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k))
    (Ω : Type u) [Field Ω] [Algebra k Ω] (Q : Ideal (Poly m Ω))
    (hQ : Ideal.map (MvPolynomial.map (algebraMap k Ω)) 𝔭.toIdeal ≤ Q) :
    Ideal.map (MvPolynomial.map (algebraMap k Ω)) 𝔭.toIdeal ≤
      (Ideal.homogeneousCore (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) Ω) Q).toIdeal := by
  rw [Ideal.map_le_iff_le_comap]
  intro g hg
  rw [Ideal.mem_comap, ← MvPolynomial.sum_homogeneousComponent g, map_sum]
  refine Ideal.sum_mem _ fun i _ => ?_
  have hgi : MvPolynomial.homogeneousComponent i g ∈ 𝔭.toIdeal := by
    have := 𝔭.isHomogeneous i hg
    rw [← MvPolynomial.decomposition.decompose'_apply]; exact this
  refine Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨i, ?_⟩
    (hQ (Ideal.mem_map_of_mem _ hgi))
  exact (MvPolynomial.homogeneousComponent_isHomogeneous i g).map _

theorem minimal_of_comp (hX : NPVar X k f) (d : ℕ) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (ι : X ⟶ PS m k) (hι : IsClosedImmersion ι) (hf : f = ι ≫ projModelToSpec k m)
    (y : CodimOne X) (Ω : Type u) [Field Ω] [Algebra k Ω] (Γ : Set (XA f Ω))
    (hΓ : IsComp (divA f Ω y.1) Γ) (γ : XA f Ω) (hγ : closure {γ} = Γ) :
    ptA ι hf Ω γ ∈ (Ideal.map (MvPolynomial.map (algebraMap k Ω))
          (ι.base y.1).asHomogeneousIdeal.toIdeal).minimalPrimes := by
  have hyγ : pullback.fst f (specOver k Ω) γ = y.1 := fst_generic_comp hX d hdX Ω y Γ hΓ γ hγ
  have hPc : (ptA ι hf Ω γ).comap (MvPolynomial.map (algebraMap k Ω)) =
      (ι.base y.1).asHomogeneousIdeal.toIdeal := by rw [ptA_comap_algebraMap, hyγ]
  have hmem : ∀ w : XA f Ω, w ∈ Γ ↔ ptA ι hf Ω γ ≤ ptA ι hf Ω w := fun w => by
    rw [← hγ, ← specializes_iff_mem_closure, specializes_iff_ptA_le ι hf hι]
  haveI : (ptA ι hf Ω γ).IsPrime := ((jA ι hf Ω).base γ).isPrime
  refine ⟨⟨inferInstance, Ideal.map_le_iff_le_comap.2 hPc.ge⟩, ?_⟩
  rintro Q ⟨hQp, hQle⟩ hQP
  set 𝔭 := (ι.base y.1).asHomogeneousIdeal
  set 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (m + 1)) Ω
  set Q' := Ideal.homogeneousCore 𝒜 Q with hQ'
  have hQ'le : Q'.toIdeal ≤ Q := Ideal.toIdeal_homogeneousCore_le 𝒜 Q
  have hQ'p : Q'.toIdeal.IsPrime := Ideal.IsPrime.homogeneousCore hQp
  have hmapQ' := map_le_homogeneousCore 𝔭 Ω Q hQle
  have hJ : (Jall ι).map (MvPolynomial.map (algebraMap k Ω)) ≤ Q'.toIdeal := by
    refine le_trans (Ideal.map_mono ?_) hmapQ'
    intro g hg
    exact (mem_Jall_iff ι g).1 hg y.1
  have hrel : ¬ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ Q'.toIdeal := fun h =>
    ((jA ι hf Ω).base γ).not_irrelevant_le (h.trans (hQ'le.trans hQP))
  obtain ⟨w, hw⟩ := exists_ptA_eq Ω ι hι hf Q'.toIdeal Q'.isHomogeneous hQ'p hJ hrel
  have hfw : pullback.fst f (specOver k Ω) w = y.1 := by
    have h1 := ptA_comap_algebraMap ι hf Ω w
    rw [hw] at h1
    have h2 : (ι.base (pullback.fst f (specOver k Ω) w)).asHomogeneousIdeal.toIdeal = 𝔭.toIdeal := by
      rw [← h1]
      apply le_antisymm
      · exact (Ideal.comap_mono (hQ'le.trans hQP)).trans hPc.le
      · exact Ideal.map_le_iff_le_comap.1 hmapQ'
    have h3 : ι.base (pullback.fst f (specOver k Ω) w) = ι.base y.1 :=
      ProjectiveSpectrum.ext (HomogeneousIdeal.ext h2)
    exact hι.isClosedEmbedding.injective h3
  have hwdiv : w ∈ divA f Ω y.1 := by
    show pullback.fst f (specOver k Ω) w ∈ closure {y.1}
    rw [hfw]; exact subset_closure rfl
  have hwγ : w ⤳ γ := (specializes_iff_ptA_le ι hf hι).2 (by
    show ptA ι hf Ω w ≤ ptA ι hf Ω γ
    rw [hw]; exact hQ'le.trans hQP)
  have hcl : closure {w} ⊆ divA f Ω y.1 :=
    closure_minimal (Set.singleton_subset_iff.2 hwdiv) (isClosed_divA hX d hdX Ω y)
  have hΓw : Γ ⊆ closure {w} := by
    rw [← hγ]; exact closure_minimal (Set.singleton_subset_iff.2 (specializes_iff_mem_closure.1 hwγ))
      isClosed_closure
  have heq := hΓ.2.2 _ isIrreducible_singleton.closure hcl hΓw
  have hwΓ : w ∈ Γ := heq ▸ subset_closure rfl
  have := (hmem w).1 hwΓ
  rw [show ptA ι hf Ω w = Q'.toIdeal from hw] at this
  exact this.trans hQ'le

/-- The bridge, proved. -/
theorem component_bridge_core (hX : NPVar X k f) (d : ℕ)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (ι : X ⟶ PS m k) (hι : IsClosedImmersion ι) (hf : f = ι ≫ projModelToSpec k m)
    (y : CodimOne X) (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (Γ : Set (XA f Ω))
    (hΓ : IsComp (divA f Ω y.1) Γ) :
    ∃ P : PS m Ω, (∀ w : XA f Ω, w ∈ Γ ↔ P.asHomogeneousIdeal.toIdeal ≤ ptA ι hf Ω w) ∧
      P.asHomogeneousIdeal.toIdeal ∈
        (Ideal.map (MvPolynomial.map (algebraMap k Ω))
          (ι.base y.1).asHomogeneousIdeal.toIdeal).minimalPrimes ∧
      topologicalKrullDim (closure ({P} : Set (PS m Ω))) = d := by
  obtain ⟨γ, hγ⟩ := hΓ.exists_generic (isClosed_divA hX d hdX Ω y)
  refine ⟨(jA ι hf Ω).base γ, fun w => ?_, minimal_of_comp hX d hdX ι hι hf y Ω Γ hΓ γ hγ, ?_⟩
  · rw [← hγ, ← specializes_iff_mem_closure, specializes_iff_ptA_le ι hf hι]
    rfl
  · have hemb := isClosedEmbedding_jA ι hf Ω hι
    rw [← Set.image_singleton, hemb.closure_image_eq, hγ,
      dim_image_embedding hemb.isEmbedding Γ]
    exact dim_comp_eq hX d hdX Ω y Γ hΓ

end KLOS.Chow.N1.Calc.Bridge

end
