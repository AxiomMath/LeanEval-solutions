module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicClass
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.OpenRestriction

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false


/-!
# `PicV`: `Cl(V)`, the class `divClassV`, and `Pic V = Cl V`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

attribute [local instance] schemePicardGroupAddCommGroup GraphModel.instField GraphModel.instAlg

section

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} {s₀ s₁ : Γ(L, ⊤)} {r : ℕ} {p : Fin r → S} {V : S.Opens} {G : Set K}
  {J : Type} [Fintype J] {B : J → CodimOne S}
  {hG : ∀ u ∈ G, IsIntegral (pencilMember L s₀ s₁ u gS) ∧
      IsLocallyNoetherian (pencilMember L s₀ s₁ u gS) ∧
      SmoothOfRelativeDimension 1 ((pencilZ L s₀ s₁ u gS).subschemeι ≫ gS) ∧
      Set.range (pencilZ L s₀ s₁ u gS).subschemeι ⊆ V}


/-- The class in `Cl(V)` of the prime divisor `B ∩ V` (the image of `[B] ∈ Cl(S)`). -/
def divClassV [IsNoetherian S] (V : S.Opens) [IsIntegral V.toScheme]
    [IsLocallyNoetherian V.toScheme] (B : CodimOne S) :
    weilDivisorClassGroup V.toScheme :=
  (OpenWeilRestriction.restrictWeil V.ι
    (OpenWeilRestriction.primeWeil (codimOneEquivPrimeDivisor S B)) :
      weilDivisorClassGroup V.toScheme)



variable {hS : NPVar S K gS} [IsIntegral S] [IsLocallyNoetherian S]
  (hdim : topologicalKrullDim S = 2)
  [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  (hp : Function.Injective p) (hpc : ∀ i, IsClosed ({p i} : Set S))
  (hbase : zeroSetOf L s₀ ∩ zeroSetOf L s₁ = Set.range p)
  (hV : (V : Set S) = {x | IsRegularLocalRing (S.presheaf.stalk x)})
  (hGcof : Gᶜ.Finite)
  (hBsub : ∀ j, ∃ g : MvPolynomial (Fin 2) K, g.IsHomogeneous g.totalDegree ∧ Irreducible g ∧
      closure {(B j).1} ⊆ pencilFormZero L s₀ s₁ gS g)
  (hBcomp : ∀ g : MvPolynomial (Fin 2) K, g.IsHomogeneous g.totalDegree → Irreducible g →
      ¬ IsIrreducible (pencilFormZero L s₀ s₁ gS g) →
      ∀ y : CodimOne S, IsMinPt (pencilFormZero L s₀ s₁ gS g) y.1 → ∃ j, B j = y)
  (hBirr : ∃ (j : J) (u : K), closure {(B j).1} = zeroSetOf L (pencilSec L s₀ s₁ u gS))


theorem isNoetherian_opens {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNoetherian X] (U : X.Opens) :
    IsNoetherian U.toScheme := by
  haveI : IsLocallyNoetherian U.toScheme := isLocallyNoetherian_of_isOpenImmersion U.ι
  haveI : CompactSpace U.toScheme := by
    haveI : TopologicalSpace.NoetherianSpace X := inferInstance
    exact isCompact_iff_compactSpace.1 (TopologicalSpace.NoetherianSpace.isCompact (U : Set X))
  exact {}

include hV in
/-- The local rings of `V` are factorial (regular local rings). -/
theorem stalk_ufd_V [IsIntegral V.toScheme] [IsLocallyNoetherian V.toScheme] :
    ∀ x : V.toScheme, UniqueFactorizationMonoid (V.toScheme.presheaf.stalk x) := by
  intro x
  have hx : IsRegularLocalRing (S.presheaf.stalk (V.ι x)) := by
    have : V.ι x ∈ (V : Set S) := x.2
    rw [hV] at this
    exact this
  haveI : IsRegularLocalRing (V.toScheme.presheaf.stalk x) :=
    IsRegularLocalRing.of_ringEquiv (R := S.presheaf.stalk (V.ι x))
      (asIso (V.ι.stalkMap x)).commRingCatIsoToRingEquiv
  haveI : IsDomain (V.toScheme.presheaf.stalk x) :=
    isDomain_of_isRegularLocalRing_aux _ _ (IsRegularLocalRing.spanFinrank_maximalIdeal).symm
  exact KLOS.Abh.PL.uniqueFactorizationMonoid_of_isRegularLocalRing _

include hV in
/-- `c₁ : Pic V ≃ Cl V` (`V` is the regular locus of the normal surface `S`, so its local rings are
factorial, Stacks 0BE9). -/
theorem picV_bijective [IsIntegral V.toScheme] [IsLocallyNoetherian V.toScheme] :
    Function.Bijective (picardToWeilDivisorClassGroup V.toScheme) :=
  picardToWeilDivisorClassGroup_bijective_of_forall_uniqueFactorizationMonoid _ (stalk_ufd_V hV)

end

end KLOS.Lsim

end
