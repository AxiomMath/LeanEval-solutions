module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeBasics.Pullback
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeBasics.Lift
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Intersect2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Assembly
public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.Basic

set_option maxSynthPendingDepth 3

/-!
# Hodge index theorem on a normal projective surface (book 6.4.3.2)

Statement (`hodge_index_surface`): `X` a normal projective geometrically integral surface in
characteristic `0`, `H` ample, `L` invertible with `(H·L) = 0` and `L` not numerically trivial;
then `(L·L) < 0`. Intersection numbers are Snapper's `intersectionNumber` (Stacks 0BEP).

Proof plan (proved nodes below; see `blueprint/B-picard.md`):
1. `exists_surfaceResolutionData` (now in `Picard/HodgeSurface.lean`): Lipman's resolution `π : X̃ → X` by normalized blow-ups, with a
   `π`-ample twist `H' = π^*H^m ⊗ 𝒪(-E)` of the pull-back of `H` which is *ample* on `X̃` and
   satisfies `(π^*L · H') = m (L · H)` for all `L` (`E` is `π`-exceptional, so `π^*L · E = 0`).
2. `intersect2_pullback`: `(π^*L · π^*M) = (L · M)` (projection formula, `π` birational).
3. `isNumTrivial_of_pullback`: `π^*L` numerically trivial ⇒ `L` numerically trivial.
4. `hodge_index_regular_surface`: classical Hodge index on a regular (= smooth, char 0) proper
   surface (Hartshorne V.1.9), including the equality case for ample `A`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
  KLOS.LeanEvalDefs

universe u

namespace KLOS

section Nodes

variable {k : Type u} [Field k]

/-- **Node H4 (classical Hodge index on a regular proper surface**, Hartshorne V.1.9 and its
equality case, char 0). `A` ample, `D` invertible, `(A·D) = 0` ⇒ `(D·D) ≤ 0`, and `(D·D) = 0`
forces `D` numerically trivial. -/
theorem hodge_index_regular_surface [CharZero k] {Y : Scheme.{u}} {g : Y ⟶ Spec (.of k)}
    [IsProper g] [IsIntegral Y] [IsNoetherian Y] (hreg : IsRegular Y)
    (hdim : topologicalKrullDim Y = 2) (A D : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 D] (hA : Scheme.Modules.IsAmple Y A)
    (hAD : intersect2 g hdim.le A D = 0) :
    intersect2 g hdim.le D D ≤ 0 ∧ (intersect2 g hdim.le D D = 0 → IsNumTrivial g D) :=
  HI.hodge_index_regular_surface_aux hreg hdim A D hA hAD

/-- **Node H3 (curves lift).** If `π : X̃ → X` is a proper birational morphism of integral proper
`k`-surfaces and `π^*L` is numerically trivial then so is `L`: every integral curve `C ⊆ X` is
dominated by an integral curve `C̃ ⊆ π⁻¹ C`, and `(π^*L · C̃) = deg(C̃/C) (L · C)`. -/
theorem isNumTrivial_of_pullback {X Xt : Scheme.{u}} {f : X ⟶ Spec (.of k)}
    {ft : Xt ⟶ Spec (.of k)} [IsProper f] [IsProper ft] [IsIntegral X] [IsIntegral Xt]
    (π : Xt ⟶ X) (hπ : π ≫ f = ft) [IsProper π] (hbir : IsBirational π)
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (h : IsNumTrivial ft ((Scheme.Modules.pullback π).obj L)) : IsNumTrivial f L := by
  intro z hz
  obtain ⟨w, hwz, hw⟩ := exists_lift_height π hπ hbir.surjective' z hz
  exact cycleDegree_eq_zero_of_lift π hπ L z hz w hwz hw (h w hw)

/-- **Node H2 (projection formula).** For a proper birational `π : X̃ → X` of integral proper
`k`-surfaces and invertible `L, M`: `(π^*L · π^*M) = (L · M)`. -/
theorem intersect2_pullback {X Xt : Scheme.{u}} {f : X ⟶ Spec (.of k)}
    {ft : Xt ⟶ Spec (.of k)} [IsProper f] [IsProper ft] [IsIntegral X] [IsIntegral Xt]
    (hd : topologicalKrullDim X ≤ 2) (hdt : topologicalKrullDim Xt ≤ 2)
    (π : Xt ⟶ X) (hπ : π ≫ f = ft) [IsProper π] (hbir : IsBirational π)
    (L M : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] :
    intersect2 ft hdt ((Scheme.Modules.pullback π).obj L) ((Scheme.Modules.pullback π).obj M) =
      intersect2 f hd L M := by
  letI : ∀ j : Fin 2, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (![L, M] j) :=
    fun j => by fin_cases j <;> assumption
  have hfam : (![(Scheme.Modules.pullback π).obj L, (Scheme.Modules.pullback π).obj M] :
      Fin 2 → Xt.Modules) = fun j => (Scheme.Modules.pullback π).obj (![L, M] j) := by
    funext j; fin_cases j <;> rfl
  unfold intersect2
  rw [intersectionNumber_congr_family k ft (𝟙 Xt) 2 hdt hfam]
  exact intersectionNumber_pullback_birational hd hdt π hπ hbir ![L, M]

end Nodes

end KLOS

end
