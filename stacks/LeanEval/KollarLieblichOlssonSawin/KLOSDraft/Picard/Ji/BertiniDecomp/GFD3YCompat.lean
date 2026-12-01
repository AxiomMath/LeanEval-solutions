module

public import StacksFrontier.AlgebraicGeometry.AmpleFibreNeighbourhood.FibreImmersion
public import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer.GlobalSections
public import StacksFrontier.AlgebraicGeometry.VanishingSystemImmersion.Basic
public import StacksFrontier.AlgebraicGeometry.StalkwiseGeneration.PullbackUniverse

set_option maxSynthPendingDepth 3

/-!
# Naturality of the morphism to projective space along a restriction of sections

Helpers for `KLOS.Ji.GFD3.wGraphMap_compat`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Ample Stacks.ProjectiveFromSections

universe u

namespace KLOS.Ji.GFD3

/-- The comparison of `p^*q^*M` with `v^*M` for `v = p ≫ q`. -/
def pullbackCompIsoOfEq {A B C : Scheme.{u}} (p : A ⟶ B) (q : B ⟶ C) {v : A ⟶ C}
    (hv : p ≫ q = v) (M : C.Modules) :
    (Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback q).obj M) ≅
      (Scheme.Modules.pullback v).obj M :=
  (Scheme.Modules.pullbackComp p q).app M ≪≫ (Scheme.Modules.pullbackCongr hv).app M

theorem app_pullbackCompIsoOfEq {A B C : Scheme.{u}} (p : A ⟶ B) (q : B ⟶ C) {v : A ⟶ C}
    (hv : p ≫ q = v) (M : C.Modules) (s : Γ(M, ⊤)) :
    (pullbackCompIsoOfEq p q hv M).hom.app ⊤
        (pullbackGlobalSections p ((Scheme.Modules.pullback q).obj M)
          (pullbackGlobalSections q M s)) =
      pullbackGlobalSections v M s :=
  (congrArg (fun z => ((Scheme.Modules.pullbackCongr hv).app M).hom.app ⊤ z)
      (SectionsEqualizer.pullbackGlobalSections_comp p q M s)).trans
    (SectionsEqualizer.pullbackGlobalSections_congr hv M s)

/-- Transport of a generating family along an isomorphism of invertible modules. -/
theorem generatesStalks_comp_iso {Z : Scheme.{u}} {M N : Z.Modules} [IsInvertibleModule Z M]
    [IsInvertibleModule Z N] (e : M ≅ N) {n : ℕ} (t : Fin (n + 1) → Γ(M, ⊤))
    (ht : GeneratesStalks t) : GeneratesStalks fun j => e.hom.app ⊤ (t j) := by
  refine Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem _ fun x => ?_
  obtain ⟨i, hi⟩ := exists_mem_nvCover_of_generatesStalks t ht x
  refine ⟨i, ?_⟩
  show x ∈ nonvanishingLocus N (e.hom.app ⊤ (t i))
  rw [nonvanishingLocus_congr]
  exact hi

/-- If `ι^* sᵢ` generate on `Y` and `g ≫ ι = a`, then `a^* sᵢ` generate. -/
theorem generatesStalks_pullbackGlobalSections_of_comp {X Y T : Scheme.{u}} (ι : Y ⟶ X)
    (g : T ⟶ Y) {a : T ⟶ X} (ha : g ≫ ι = a) (M : X.Modules) [IsInvertibleModule X M] {n : ℕ}
    (s : Fin (n + 1) → Γ(M, ⊤))
    (hι : GeneratesStalks fun i => pullbackGlobalSections ι M (s i)) :
    GeneratesStalks fun i => pullbackGlobalSections a M (s i) := by
  subst ha
  haveI : IsInvertibleModule Y ((Scheme.Modules.pullback ι).obj M) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback ι M
  haveI : IsInvertibleModule T ((Scheme.Modules.pullback (g ≫ ι)).obj M) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback (g ≫ ι) M
  have hnest := generatesStalks_pullbackGlobalSections' g
    ((Scheme.Modules.pullback ι).obj M) _ hι
  have := generatesStalks_comp_iso (pullbackCompIsoOfEq g ι rfl M) _ hnest
  simpa only [app_pullbackCompIsoOfEq] using this

/-- Naturality of the morphism to projective space when the sections of `P^*L` pull back to the
pulled back sections of `L`. -/
theorem toProjectiveSpaceOver_pullback_congr {W X S T : Scheme.{u}} (P : W ⟶ X) (g' : T ⟶ W)
    (L : X.Modules) [IsInvertibleModule X L] {n : ℕ}
    (w : Fin (n + 1) → Γ((Scheme.Modules.pullback P).obj L, ⊤)) (σ : Fin (n + 1) → Γ(L, ⊤))
    (hw : ∀ i, (pullbackCompIsoOfEq g' P rfl L).hom.app ⊤
      (pullbackGlobalSections g' ((Scheme.Modules.pullback P).obj L) (w i)) =
        pullbackGlobalSections (g' ≫ P) L (σ i))
    (hgen : GeneratesStalks fun i =>
      pullbackGlobalSections g' ((Scheme.Modules.pullback P).obj L) (w i))
    (hgen' : GeneratesStalks fun i => pullbackGlobalSections (g' ≫ P) L (σ i)) (f' : T ⟶ S) :
    toProjectiveSpaceOver (fun i =>
      pullbackGlobalSections g' ((Scheme.Modules.pullback P).obj L) (w i)) hgen f' =
    toProjectiveSpaceOver (fun i => pullbackGlobalSections (g' ≫ P) L (σ i)) hgen' f' := by
  haveI : IsInvertibleModule W ((Scheme.Modules.pullback P).obj L) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback P L
  haveI : IsInvertibleModule T ((Scheme.Modules.pullback g').obj ((Scheme.Modules.pullback P).obj L)) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback g' _
  haveI : IsInvertibleModule T ((Scheme.Modules.pullback (g' ≫ P)).obj L) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback (g' ≫ P) L
  have h1 := Stacks.AmpleFibreNeighbourhood.toProjectiveSpaceOver_congr f' (pullbackCompIsoOfEq g' P rfl L)
    (fun i => pullbackGlobalSections g' ((Scheme.Modules.pullback P).obj L) (w i)) hgen
    (by simpa only [hw] using hgen')
  rw [← h1]
  simp only [hw]

/-- Precomposing the morphism attached to the sections `ι^* sᵢ` (on `Y`) with `g : T ⟶ Y` gives
the morphism attached to the sections `a^* sᵢ`, where `a = g ≫ ι`. -/
theorem comp_toProjectiveSpaceOver_pgs {X S Y T : Scheme.{u}} (ι : Y ⟶ X) (g : T ⟶ Y)
    {a : T ⟶ X} (ha : g ≫ ι = a) (M : X.Modules) [IsInvertibleModule X M] {n : ℕ}
    (s : Fin (n + 1) → Γ(M, ⊤))
    (hι : GeneratesStalks fun i => pullbackGlobalSections ι M (s i))
    (hga : GeneratesStalks fun i => pullbackGlobalSections a M (s i)) (f : X ⟶ S) :
    g ≫ toProjectiveSpaceOver (fun i => pullbackGlobalSections ι M (s i)) hι (ι ≫ f) =
      toProjectiveSpaceOver (fun i => pullbackGlobalSections a M (s i)) hga (a ≫ f) := by
  subst ha
  haveI : IsInvertibleModule Y ((Scheme.Modules.pullback ι).obj M) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback ι M
  have hnest := generatesStalks_pullbackGlobalSections' g
    ((Scheme.Modules.pullback ι).obj M) _ hι
  rw [Stacks.SectionsVanishingOnSubscheme.comp_toProjectiveSpaceOver_self g _ hι (ι ≫ f) hnest,
    Category.assoc]
  haveI : IsInvertibleModule T ((Scheme.Modules.pullback (g ≫ ι)).obj M) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback (g ≫ ι) M
  let e := pullbackCompIsoOfEq g ι rfl M
  have h1 := Stacks.AmpleFibreNeighbourhood.toProjectiveSpaceOver_congr (g ≫ ι ≫ f) e
    (fun i => pullbackGlobalSections g ((Scheme.Modules.pullback ι).obj M)
      (pullbackGlobalSections ι M (s i))) hnest (by
        simpa [e, app_pullbackCompIsoOfEq] using hga)
  rw [← h1]
  simp only [e, app_pullbackCompIsoOfEq]

end KLOS.Ji.GFD3
