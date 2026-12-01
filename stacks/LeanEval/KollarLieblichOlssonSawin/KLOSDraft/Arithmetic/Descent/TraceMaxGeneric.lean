module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Trace

set_option maxSynthPendingDepth 3

/-!
# D5b: maximality of the Chow trace against pairs over dense opens

`IsMaxConstantPair'`: the pair `(B, τ)` over `U = Spec A` dominates, up to isogeny, every constant pair
`(B', τ')` defined only over a basic dense open `U_f = Spec A_f` (`f ≠ 0`), the comparison equation
being required over `U_f`.  This is the form needed by the curve route (`λ : Jac(C̃) × U_f → 𝒥`), and
avoids the extension of homomorphisms of abelian schemes over a normal base.

The equation `τ'^n = (h × U_f) ≫ τ|_{U_f}` is stated without pullback-composition isomorphisms: both
sides are morphisms into `𝒥_f = 𝒥 ×_U U_f`, and are compared after the projection `𝒥_f ⟶ 𝒥`
(`pullback.fst`), which determines a morphism into the pullback since both are over `U_f`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]

/-- `Spec A_f ⟶ Spec A`. -/
def locMap (f : A) : Spec (CommRingCat.of (Localization.Away f)) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f)))

/-- the restriction `𝒥|_{U_f}` of an `A`-scheme to the basic open `U_f`. -/
def Jloc (f : A) (J : Over (Spec (CommRingCat.of A))) : Over (Spec (CommRingCat.of (Localization.Away f))) :=
  (Over.pullback (locMap f)).obj J

instance Jloc.grp (f : A) (J : Over (Spec (CommRingCat.of A))) [GrpObj J] : GrpObj (Jloc f J) :=
  ((Over.pullback (locMap f)).mapGrp.obj (.mk J)).grp

theorem locMap_comp_specStruct (f : A) :
    locMap f ≫ specStruct k A = specStruct k (Localization.Away f) := by
  unfold locMap specStruct
  rw [← Spec.map_comp]
  congr 1

/-- the canonical map `(X × U_f) ⟶ (X × U)`. -/
def qMap (f : A) (X : Over (Spec (CommRingCat.of k))) :
    ((baseChangeFun k (Localization.Away f)).obj X).left ⟶ ((baseChangeFun k A).obj X).left :=
  pullback.map X.hom (specStruct k (Localization.Away f)) X.hom (specStruct k A) (𝟙 _) (locMap f)
    (𝟙 _) (by simp) (by simp [locMap_comp_specStruct])

/-- **Maximality against pairs over dense (basic) opens.** `(B, τ)` is a constant pair over `U = Spec A`
such that every constant pair `(B', τ')` over a basic open `U_f` factors through it up to isogeny over
`U_f`: `τ'^n = (h × U_f) ≫ τ|_{U_f}`. -/
structure IsMaxConstantPair' (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
    (B : Over (Spec (CommRingCat.of k))) [GrpObj B]
    (τ : (baseChangeFun k A).obj B ⟶ J) : Prop where
  isConstantPair : IsConstantPair (Over.mk (specStruct k A)) J B τ
  factors : ∀ (f : A), f ≠ 0 → letI := Jloc.grp f J; ∀ (B' : Over (Spec (CommRingCat.of k))) [GrpObj B']
    (τ' : (baseChangeFun k (Localization.Away f)).obj B' ⟶ Jloc f J),
    IsConstantPair (Over.mk (specStruct k (Localization.Away f))) (Jloc f J) B' τ' →
      ∃ (n : ℕ) (h : B' ⟶ B), 0 < n ∧ IsMonHom h ∧
        (τ' ^ n).left ≫ pullback.fst J.hom (locMap f) =
          ((baseChangeFun k (Localization.Away f)).map h).left ≫ qMap f B ≫ τ.left

-- `exists_chow_trace'` is proved in `TraceMaxMain.lean` (it needs `TraceRestrict`).

end KLOS.Descent

end
