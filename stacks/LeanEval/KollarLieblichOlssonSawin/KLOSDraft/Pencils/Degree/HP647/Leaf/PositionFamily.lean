module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.GoodPairs

set_option maxSynthPendingDepth 3

/-!
# The pair family over `𝔸²ⁿ` for an arbitrary proper `κ`-scheme with an invertible module

Fibre dimension of `Z(s_f) ∩ Z(s_g)` is upper semicontinuous in the pair `(f,g)`:
`famπB` is proper, and its fibre over the rational point `pointOfCoords c` is the pullback of the
two zero schemes of `Σ cᵢ bᵢ`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace KLOS.HP647.Leaf

open KLOS KLOS.Family

variable {Y : Scheme.{u}} {κ : Type u} [Field κ] (g : Y ⟶ Spec (.of κ)) (M : Y.Modules)
  [SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property M]

/-- The fibre family of `Z(s_f) ∩ Z(s_g)` over `𝔸²ⁿ`. -/
abbrev piB {n : ℕ} (b : Fin n → Γ(M, ⊤)) :=
  famπB g M b (affH κ (n + n)) (fun i => coordSpec (Fin.castAdd n i)) (fun i => coordSpec (Fin.natAdd n i))

theorem isProper_piB [IsProper g] [LocallyOfFiniteType g] {n : ℕ} (b : Fin n → Γ(M, ⊤)) :
    IsProper (piB g M b) := by
  have := (props_of_closedImmersion (g := g) (affH κ (n + n))
      (pullback.fst (fam g M b (affH κ (n + n)) (fun i => coordSpec (Fin.castAdd n i))).subschemeι
        (fam g M b (affH κ (n + n)) (fun i => coordSpec (Fin.natAdd n i))).subschemeι ≫
        (fam g M b (affH κ (n + n)) (fun i => coordSpec (Fin.castAdd n i))).subschemeι)).1
  simpa [piB, famπB, famπD, Category.assoc] using this

theorem fiberDimension_piB {n : ℕ} (b : Fin n → Γ(M, ⊤)) (c : Fin (n + n) → κ) :
    (piB g M b).fiberDimension (pointOfCoords c) =
      topologicalKrullDim (pullback
        (zeroScheme Y M (∑ i, algOf g (c (Fin.castAdd n i)) • b i)).subschemeι
        (zeroScheme Y M (∑ i, algOf g (c (Fin.natAdd n i)) • b i)).subschemeι : Scheme.{u}) := by
  obtain ⟨j, e, hj, he, hjc⟩ := exists_rationalPointSpec (κ := κ) c
  have hjf : ∀ i, j.appTop (coordSpec (Fin.castAdd n i)) =
      (Scheme.ΓSpecIso (.of κ)).inv (c (Fin.castAdd n i)) := fun i => hjc _
  have hjg : ∀ i, j.appTop (coordSpec (Fin.natAdd n i)) =
      (Scheme.ΓSpecIso (.of κ)).inv (c (Fin.natAdd n i)) := fun i => hjc _
  obtain ⟨φ, -⟩ := exists_iso_fiberB (g := g) (M := M) (b := b)
    (fun i => coordSpec (Fin.castAdd n i)) (fun i => coordSpec (Fin.natAdd n i)) j hj
    (fun i => c (Fin.castAdd n i)) (fun i => c (Fin.natAdd n i)) hjf hjg _ e he
  exact φ.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.symm

/-- The pullback of the pulled back closed subschemes `I|_Y`, `J|_Y` along a closed immersion
`ι : Y ⟶ X` has the dimension of the set `ι(Y) ∩ |I| ∩ |J|`. -/
theorem topologicalKrullDim_pullback_comap {Y X : Scheme.{u}} (ι : Y ⟶ X) [IsClosedImmersion ι]
    (I J : X.IdealSheafData) :
    topologicalKrullDim (pullback (I.comap ι).subschemeι (J.comap ι).subschemeι : Scheme.{u}) =
      topologicalKrullDim ↥(Set.range ι ∩ (I.support : Set X) ∩ (J.support : Set X)) := by
  set hB : (pullback (I.comap ι).subschemeι (J.comap ι).subschemeι : Scheme.{u}) ⟶ X :=
    pullback.fst _ _ ≫ (I.comap ι).subschemeι ≫ ι with hBdef
  haveI : IsClosedImmersion hB := inferInstance
  have hemb : Topology.IsClosedEmbedding hB := hB.isClosedEmbedding
  have hrange : Set.range hB = Set.range ι ∩ (I.support : Set X) ∩ (J.support : Set X) := by
    have h1 : Set.range hB = ι '' (Set.range (I.comap ι).subschemeι ∩
        Set.range (J.comap ι).subschemeι) := by
      have e1 : Set.range hB = ι '' ((I.comap ι).subschemeι ''
          Set.range (pullback.fst (I.comap ι).subschemeι (J.comap ι).subschemeι)) := by
        rw [← Set.range_comp, ← Set.range_comp]; rfl
      rw [e1, Scheme.Pullback.range_fst, Set.image_preimage_eq_inter_range, Set.inter_comm]
    rw [h1, Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.range_subschemeι,
      Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap]
    ext x; constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩; exact ⟨⟨⟨y, rfl⟩, hy1⟩, hy2⟩
    · rintro ⟨⟨⟨y, rfl⟩, hx1⟩, hx2⟩; exact ⟨y, ⟨hx1, hx2⟩, rfl⟩
  rw [← hrange]
  exact hemb.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq

/-- The family over a closed subscheme `ι : Z ⟶ X`: the fibre dimension at `c` is that of
`ι(Z) ∩ Z(s_f) ∩ Z(s_g)` inside `X`. -/
theorem fiberDimension_piB_closedImmersion {Z : Scheme.{u}} (ι : Z ⟶ Y) [IsClosedImmersion ι]
    {n : ℕ} (b : Fin n → Γ(M, ⊤)) (c : Fin (n + n) → κ) :
    (piB (ι ≫ g) ((Scheme.Modules.pullback ι).obj M)
        (fun i => pullbackGlobalSections ι M (b i))).fiberDimension (pointOfCoords c) =
      topologicalKrullDim ↥(Set.range ι ∩
        ((zeroScheme Y M (∑ i, algOf g (c (Fin.castAdd n i)) • b i)).support : Set Y) ∩
        ((zeroScheme Y M (∑ i, algOf g (c (Fin.natAdd n i)) • b i)).support : Set Y)) := by
  have hz : ∀ c' : Fin n → κ,
      zeroScheme Z ((Scheme.Modules.pullback ι).obj M)
        (∑ i, algOf (ι ≫ g) (c' i) • pullbackGlobalSections ι M (b i)) =
      (zeroScheme Y M (∑ i, algOf g (c' i) • b i)).comap ι := by
    intro c'
    rw [← zeroScheme_pullback' ι M]
    congr 1
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [SectionsEqualizer.pullbackGlobalSections_smul, algOf_comp]
  rw [fiberDimension_piB, hz, hz]
  exact topologicalKrullDim_pullback_comap ι _ _

section Open

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [Algebra κ X.functionField]
  {S : KStr X κ} {E : Div X}

/-- **Openness**: for a closed subset `A ⊆ X` and a sheaf model `Mo` of `𝒪(E)`, the pairs `(f,g)`
with `dim (A ∩ Z(f) ∩ Z(g)) + 2 ≤ d` form a Zariski open subset of `L κ E × L κ E`. -/
theorem isZariskiOpen_dim_add_two_le (Mo : SheafModel S E) (A : TopologicalSpace.Closeds X)
    (d : WithBot ℕ∞) :
    IsZariskiOpen (k := κ) {p : L κ E × L κ E | topologicalKrullDim ↥((A : Set X) ∩
        ((zeroScheme X Mo.M (Mo.e p.1)).support : Set X) ∩
        ((zeroScheme X Mo.M (Mo.e p.2)).support : Set X)) + 2 ≤ d} := by
  haveI := Mo.finiteDimensional
  haveI : IsProper S.g := isProper_of_isProjectiveHom S.isProjective
  haveI : LocallyOfFiniteType S.g := locallyOfFiniteType_of_isProjectiveHom S.isProjective
  let b := Module.finBasis κ (L κ E)
  let I := Scheme.IdealSheafData.vanishingIdeal A
  have hrange : Set.range I.subschemeι = (A : Set X) := by
    rw [Scheme.IdealSheafData.range_subschemeι, Stacks.AffineClosedUnion.support_vanishingIdeal]
  have hcomb : ∀ c : Fin (Module.finrank κ (L κ E)) → κ, Mo.e (sectionOfCoords b c) =
      ∑ i, Family.algOf S.g (c i) • Mo.e (b i) := fun c => by
    unfold sectionOfCoords
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => Mo.e_smul (c i) (b i)
  have hW := isOpen_fiberDimension_add_two_le
    (piB (I.subschemeι ≫ S.g) ((Scheme.Modules.pullback I.subschemeι).obj Mo.M)
      (fun i => pullbackGlobalSections I.subschemeι Mo.M (Mo.e (b i)))) d
  obtain ⟨B, hB⟩ := exists_pairBasis b
  convert isZariskiOpen_preimage_pointOfVec B hW using 1
  ext ⟨f, g⟩
  set c : Fin (Module.finrank κ (L κ E) + Module.finrank κ (L κ E)) → κ := fun i => B.repr (f, g) i
    with hcdef
  have hc : pairOfCoords b c = (f, g) := hB (f, g)
  have hpt : pointOfVec B (f, g) = pointOfCoords c := rfl
  change _ ↔ Scheme.Hom.fiberDimension (piB (I.subschemeι ≫ S.g)
    ((Scheme.Modules.pullback I.subschemeι).obj Mo.M)
    (fun i => pullbackGlobalSections I.subschemeι Mo.M (Mo.e (b i)))) (pointOfCoords c) + 2 ≤ d
  rw [fiberDimension_piB_closedImmersion, hrange, ← hcomb, ← hcomb]
  have h1 : sectionOfCoords b (fun i => c (Fin.castAdd _ i)) = f := by
    have := congrArg Prod.fst hc; exact this
  have h2 : sectionOfCoords b (fun i => c (Fin.natAdd _ i)) = g := by
    have := congrArg Prod.snd hc; exact this
  rw [h1, h2]
  exact Iff.rfl

end Open

end KLOS.HP647.Leaf

end
