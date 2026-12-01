module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.Koszul
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.GoodPairsKrull
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.Definable
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.GoodPairsFamily
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.GoodPairsBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.KrullDimComponents

set_option maxSynthPendingDepth 3

/-!
# Openness of the locus of good pairs (KLOS N3.3.a)

Via the universal divisor `𝒟 ⊂ ℙ(Γ) × X` (flat, proper, finitely presented): the geometrically
reduced fibres are open (Stacks 37.26.7 = 0C0E, `StacksDraft/.../ReducedFibre/OpenLocus`); on
that locus the dimension of `D ∩ E` is upper semicontinuous (EF-9), `s_E` is then a nonzerodivisor on
the fibres, so `Z(s_E) ⊂ 𝒟 × ℙ` is flat (EF-10), and EF-8 applies again.  Finally pass from open
subsets of the scheme `ℙ(Γ)` to Zariski-open subsets of the vector space `L κ E` (coordinates).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
variable {κ : Type u} [Field κ] [Algebra κ X.functionField] {S : KStr X κ} {E : Div X}

theorem sectionOfCoords_repr {n : ℕ} (b : Module.Basis (Fin n) κ (L κ E)) (f : L κ E) :
    sectionOfCoords b (fun i => b.repr f i) = f :=
  b.sum_repr f

/-- N3.3.a (a): the geometrically reduced sections form a Zariski-open subset of `L κ E`. -/
theorem SheafModel.isZariskiOpen_reducedMembers (Mo : SheafModel S E) :
    IsZariskiOpen (k := κ) {f : L κ E | Mo.IsReducedMember f} := by
  haveI := Mo.finiteDimensional
  let b := Module.finBasis κ (L κ E)
  obtain ⟨Z, π, hpr, hfp, hfl, hfib⟩ := Mo.exists_universalDivisor b
  have hopen : IsOpen {y : (punctured κ _ : Scheme.{u}) |
      GeometricallyReduced (π.fiberToSpecResidueField y)} :=
    isOpen_geometricallyReduced_fiber π hfp
  have hW : IsOpen (Subtype.val '' {y : (punctured κ _ : Scheme.{u}) |
      GeometricallyReduced (π.fiberToSpecResidueField y)}) :=
    (punctured κ _).isOpenEmbedding.isOpenMap _ hopen
  convert isZariskiOpen_preimage_pointOfVec b hW using 1
  ext f
  have hrepr : ((fun i => b.repr f i) = 0) ↔ f = 0 := by
    rw [← b.repr.map_eq_zero_iff, Finsupp.ext_iff, funext_iff]; simp
  constructor
  · rintro ⟨hf0, hred⟩
    have hc : pointOfCoords (fun i => b.repr f i) ∈ punctured κ _ :=
      (pointOfCoords_mem_punctured _).2 (fun h => hf0 (hrepr.1 h))
    exact ⟨⟨_, hc⟩, (hfib _ hc).2 (by rw [sectionOfCoords_repr]; exact hred), rfl⟩
  · rintro ⟨⟨y, hy⟩, hyred, hyeq⟩
    have hc : pointOfCoords (fun i => b.repr f i) ∈ punctured κ _ := by have h2 : y = pointOfCoords (fun i => b.repr f i) := hyeq; exact h2 ▸ hy
    have hf0 : f ≠ 0 := fun h => ((pointOfCoords_mem_punctured _).1 hc) (hrepr.2 h)
    refine ⟨hf0, ?_⟩
    have : (⟨y, hy⟩ : (punctured κ _ : Scheme.{u})) = ⟨pointOfCoords (fun i => b.repr f i), hc⟩ :=
      Subtype.ext hyeq
    rw [this] at hyred
    have := (hfib _ hc).1 hyred
    rwa [sectionOfCoords_repr] at this

/-- KLOS 3.3.12 (1), reducedness part: a good pair has both members geometrically reduced.
(`X` normal of dimension `≥ 2`; Cartier divisors in the `S₂` scheme `X_κ̄` are `S₁`, the component of
`Z(f)` meets `Z(g)` in a component of `B`, which is reduced of the right dimension, so `Z(f)` is
generically reduced.) -/
theorem SheafModel.isReducedMember_fst_of_isGoodPair [CharZero κ] (hnorm : IsNormalScheme X)
    (hdim : 2 ≤ topologicalKrullDim X) (Mo : SheafModel S E) {f g : L κ E}
    (h : Mo.IsGoodPair f g) : Mo.IsReducedMember f :=
  Mo.isReducedMember_of_isGoodPair hnorm hdim h

/-- Krull: every irreducible component of `Z(f) ∩ Z(g)` has dimension `≥ dim X - 2`. -/
theorem SheafModel.dim_ge_of_mem_irreducibleComponents_base (Mo : SheafModel S E) {f g : L κ E}
    (hf : f ≠ 0) (hg : g ≠ 0) {Z : Set (Mo.base f g)} (hZ : Z ∈ irreducibleComponents (Mo.base f g)) :
    topologicalKrullDim X ≤ topologicalKrullDim Z + 2 :=
  Mo.dim_ge_of_mem_irreducibleComponents_base_aux hZ

theorem topologicalKrullDim_le_of_mem_irreducibleComponents {T : Type*} [TopologicalSpace T]
    {Z : Set T} (_hZ : Z ∈ irreducibleComponents T) : topologicalKrullDim Z ≤ topologicalKrullDim T :=
  topologicalKrullDim_subspace_le T Z

/-- N3.3.a (b), with the standing hypotheses of the package (`X` normal of dimension `≥ 2`): the
book's proof needs them, since a good pair has `Z(f)` reduced only by `S₂`-ness of `X`. -/
theorem SheafModel.isZariskiOpen_goodPairs_of_normal [CharZero κ] (hnorm : IsNormalScheme X)
    (hdim : 2 ≤ topologicalKrullDim X) (Mo : SheafModel S E) :
    IsZariskiOpen (k := κ) {p : L κ E × L κ E | Mo.IsGoodPair p.1 p.2} := by
  haveI := Mo.finiteDimensional
  let b := Module.finBasis κ (L κ E)
  obtain ⟨B, hB⟩ := exists_pairBasis b
  obtain ⟨D, πD, Bs, πB, hDp, hDfp, hBp, hBfp, hDfl, hfib, hflat⟩ := Mo.exists_pairFamily b
  let P := puncturedFst κ (Module.finrank κ (L κ E))
  have hW1 : IsOpen {y : (P : Scheme.{u}) | GeometricallyReduced (πD.fiberToSpecResidueField y.1)} := by
    have := isOpen_geometricallyReduced_fiber (πD ∣_ P) (finitePresentation_morphismRestrict _ hDfp _)
    have e : {y : (P : Scheme.{u}) | GeometricallyReduced ((πD ∣_ P).fiberToSpecResidueField y)} =
        {y : (P : Scheme.{u}) | GeometricallyReduced (πD.fiberToSpecResidueField y.1)} :=
      Set.ext fun y => geometricallyReduced_fiber_morphismRestrict_iff _ _ y
    rwa [e] at this
  have hW1' := P.isOpenEmbedding.isOpenMap _ hW1
  have hD1 := isOpen_fiberDimension_add_two_le πB (topologicalKrullDim X)
  let U : (Spec (CommRingCat.of (MvPolynomial (Fin (Module.finrank κ (L κ E) + Module.finrank κ (L κ E))) κ))).Opens :=
    ⟨_, hW1'.inter hD1⟩
  have hFlat : Flat (πB ∣_ U) := hflat U (fun y hy => by
    obtain ⟨⟨z, hz, rfl⟩, hd⟩ := hy
    exact z.2) (fun y hy => by
    obtain ⟨⟨z, hz, rfl⟩, hd⟩ := hy
    exact ⟨hz, hd⟩)
  have hW2 : IsOpen {y : (U : Scheme.{u}) | GeometricallyReduced ((πB ∣_ U).fiberToSpecResidueField y)} :=
    isOpen_geometricallyReduced_fiber (πB ∣_ U) (finitePresentation_morphismRestrict _ hBfp _)
  have hWo : IsOpen ((independentLocus κ (Module.finrank κ (L κ E)) : Set _) ∩ Subtype.val ''
      {y : (U : Scheme.{u}) | GeometricallyReduced ((πB ∣_ U).fiberToSpecResidueField y)}) :=
    (independentLocus κ (Module.finrank κ (L κ E))).isOpen.inter (U.isOpen.isOpenMap_subtype_val _ hW2)
  convert isZariskiOpen_preimage_pointOfVec B hWo using 1
  ext ⟨f, g⟩
  set c : Fin _ → κ := fun i => B.repr (f, g) i with hcdef
  have hc : pairOfCoords b c = (f, g) := hB (f, g)
  have hpt : pointOfVec B (f, g) = pointOfCoords c := rfl
  obtain ⟨hf1, hf2, hf3⟩ := hfib c
  rw [hc] at hf1 hf2 hf3
  simp only [Set.mem_setOf_eq, hpt]
  constructor
  · intro hgood
    have hind := hgood.1
    have hred := Mo.isReducedMember_fst_of_isGoodPair hnorm hdim hgood
    have hptI : pointOfCoords c ∈ independentLocus κ _ :=
      (pointOfCoords_mem_independentLocus b c).2 (by rw [hc]; exact hind)
    have hptP : pointOfCoords c ∈ P := (pointOfCoords_mem_puncturedFst b c).2 (by rw [hc]; exact hred.1)
    have hdimle : topologicalKrullDim (Mo.base f g) + 2 ≤ topologicalKrullDim X :=
      topologicalKrullDim_add_two_le_of_components hgood.2.2
    have hptU : pointOfCoords c ∈ U :=
      ⟨⟨⟨_, hptP⟩, hf1.2 hred.2, rfl⟩, by
        show (πB.fiberDimension _) + 2 ≤ _
        rw [hf3]; exact hdimle⟩
    refine ⟨hptI, ⟨_, hptU⟩, ?_, rfl⟩
    exact (geometricallyReduced_fiber_morphismRestrict_iff _ _ ⟨_, hptU⟩).2 (hf2.2 hgood.2.1)
  · rintro ⟨hptI, ⟨y, hyU⟩, hBred, hyeq⟩
    have hind : LinearIndependent κ ![f, g] := by
      have := (pointOfCoords_mem_independentLocus b c).1 hptI
      rwa [hc] at this
    have hBred' := (geometricallyReduced_fiber_morphismRestrict_iff _ _ _).1 hBred
    have hyeq' : y = pointOfCoords c := hyeq
    subst hyeq'
    have hdimle : topologicalKrullDim (Mo.base f g) + 2 ≤ topologicalKrullDim X := by
      have : Scheme.Hom.fiberDimension πB (pointOfCoords c) + 2 ≤ topologicalKrullDim X := hyU.2
      rwa [hf3] at this
    obtain ⟨⟨z, hzP⟩, -, hzy⟩ := hyU.1
    have hzy' : z = pointOfCoords c := hzy
    subst hzy'
    have hf0 : f ≠ 0 := by
      have := (pointOfCoords_mem_puncturedFst b _).1 hzP
      rwa [hc] at this
    have hg0 : g ≠ 0 := hind.ne_zero 1
    refine ⟨hind, hf2.1 hBred', fun Z hZ => le_antisymm ?_ ?_⟩
    · exact (by gcongr; exact topologicalKrullDim_le_of_mem_irreducibleComponents hZ : _ ≤ topologicalKrullDim (Mo.base f g) + 2).trans hdimle
    · exact Mo.dim_ge_of_mem_irreducibleComponents_base hf0 hg0 hZ

/-- N3.3.a (b): the good pairs form a Zariski-open subset of `L κ E × L κ E`. -/
theorem SheafModel.isZariskiOpen_goodPairs [CharZero κ] (hnorm : IsNormalScheme X)
    (hdim : 2 ≤ topologicalKrullDim X) (Mo : SheafModel S E) :
    IsZariskiOpen (k := κ) {p : L κ E × L κ E | Mo.IsGoodPair p.1 p.2} :=
  Mo.isZariskiOpen_goodPairs_of_normal hnorm hdim

end KLOS

end
