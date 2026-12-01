module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NeronPnExtLineKBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NeronPnExtFrac

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The comparison map `γ : (T₀,K)_{gen} ⟶ T₁ ⊗ K₁` with `γ ≫ μ = ρ'`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron Stacks.SheafOfModules KLOS.Ji
  KLOS.Descent Polynomial

universe u

namespace KLOS.Descent.PnExt

section Gamma

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K] (n : ℕ) {U T : Scheme.{u}}
  (j : U ⟶ Pn k (n + 1)) (π : T ⟶ U) (hj : IsOpenImmersion j)

/-- `U_K`. -/
abbrev UK : Scheme.{u} := bcK K (j ≫ Pn.toSpec k (n + 1))

/-- `T_K`. -/
abbrev TK : Scheme.{u} := bcK K (π ≫ j ≫ Pn.toSpec k (n + 1))

/-- `π_K : T_K ⟶ U_K`. -/
abbrev πK : TK K n j π ⟶ UK K n j := bcMap K π rfl

/-- The scheme `M = T₀,K ×_{Spec K[x]} Spec K(x)`. -/
abbrev MK : Scheme.{u} :=
  pullback (pullback.snd (πK K n j π) (U0K K n j).ι ≫ gK K n j hj)
    (specGen (MvPolynomial (Fin n) K))

/-- The map `ρ' : M ⟶ T_K`. -/
def rhoK : MK K n j π hj ⟶ TK K n j π :=
  pullback.fst _ _ ≫ pullback.fst (πK K n j π) (U0K K n j).ι

/-- `M ⟶ Spec K(x)`. -/
def gam2 : MK K n j π hj ⟶ Spec (CommRingCat.of (FractionRing (MvPolynomial (Fin n) K))) :=
  pullback.snd _ _

/-- `M ⟶ U₀`. -/
def gamU0 : MK K n j π hj ⟶ (gU0 k n j : Scheme.{u}) :=
  pullback.fst _ _ ≫ pullback.snd (πK K n j π) (U0K K n j).ι ≫ resU0K K n j

/-- `M ⟶ T`. -/
def gamT : MK K n j π hj ⟶ T := rhoK K n j π hj ≫ pullback.fst _ _

theorem specGen_comp_specRR :
    KLOS.Ji.specGen (MvPolynomial (Fin n) K) ≫ specRR K n =
      Spec.map (CommRingCat.ofHom (fracMap k K n)) ≫ KLOS.Ji.specGen (MvPolynomial (Fin n) k) := by
  unfold KLOS.Ji.specGen specRR
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun x => (fracMap_algebraMap k K n x).symm)

theorem gamU0_gj0_comp : (gamU0 K n j π hj ≫ gj0 k n j) ≫ specPr (MvPolynomial (Fin n) k) =
    (gam2 K n j π hj ≫ Spec.map (CommRingCat.ofHom (fracMap k K n))) ≫
      specGen (MvPolynomial (Fin n) k) := by
  have h := pullback.condition (f := pullback.snd (πK K n j π) (U0K K n j).ι ≫ gK K n j hj)
    (g := KLOS.Ji.specGen (MvPolynomial (Fin n) K))
  have h2 := congrArg (· ≫ specRR (k := k) K n) h
  simp only [Category.assoc] at h2
  rw [gK_specRR K n j hj] at h2
  simp only [gamU0, gam2, Category.assoc]
  rw [h2, specGen_comp_specRR (k := k) K n]

/-- `M ⟶ 𝔸¹_{k(x)}`. -/
def gamB2 : MK K n j π hj ⟶ Spec (CommRingCat.of (FractionRing (MvPolynomial (Fin n) k))[X]) :=
  (isPullback_specFK (MvPolynomial (Fin n) k)).lift (gamU0 K n j π hj ≫ gj0 k n j)
    (gam2 K n j π hj ≫ Spec.map (CommRingCat.ofHom (fracMap k K n))) (gamU0_gj0_comp K n j π hj)

/-- `M ⟶ U₁`. -/
def gamU1 : MK K n j π hj ⟶ gU1 k n j :=
  pullback.lift (gamU0 K n j π hj) (gamB2 K n j π hj)
    ((isPullback_specFK (MvPolynomial (Fin n) k)).lift_fst _ _ _).symm

theorem gamT_gamU1_comp : gamT K n j π hj ≫ π = gamU1 K n j π hj ≫ gι0 k n j := by
  have h1 : gamU1 K n j π hj ≫ gι0 k n j = gamU0 K n j π hj ≫ (gU0 k n j).ι := by
    rw [gamU1]
    show _ ≫ pullback.fst _ _ ≫ _ = _
    exact congrArg (· ≫ (gU0 k n j).ι) (pullback.lift_fst _ _ _)
  rw [h1]
  have h3 : resU0K K n j ≫ (gU0 k n j).ι =
      (U0K K n j).ι ≫ pullback.fst (j ≫ Pn.toSpec k (n + 1)) (specExt k K) := by
    exact morphismRestrict_ι _ _
  have h4 := pullback.condition (f := πK K n j π) (g := (U0K K n j).ι)
  have h5 := bcMap_fst K π (rfl : π ≫ j ≫ Pn.toSpec k (n + 1) = _)
  have key : pullback.fst (πK K n j π) (U0K K n j).ι ≫
      pullback.fst (π ≫ j ≫ Pn.toSpec k (n + 1)) (specExt k K) ≫ π =
      pullback.snd (πK K n j π) (U0K K n j).ι ≫ resU0K K n j ≫ (gU0 k n j).ι := by
    rw [← h5, ← Category.assoc, h4, Category.assoc, h3]
  simp only [gamT, rhoK, gamU0, Category.assoc]
  rw [key]

/-- `M ⟶ T₁`. -/
def gamT1 : MK K n j π hj ⟶ gT1 k n j π :=
  pullback.lift (gamT K n j π hj) (gamU1 K n j π hj) (gamT_gamU1_comp K n j π hj)

theorem specGen_comp_specKR :
    Ji.specGen (MvPolynomial (Fin n) K) ≫ specKR K n = specExt K (FractionRing (MvPolynomial (Fin n) K)) := by
  unfold Ji.specGen specKR specExt
  rw [← Spec.map_comp]
  rfl

theorem gamT1_struct :
    (gamT1 K n j π hj ≫ pullback.snd π (gι0 k n j) ≫ gj1 k n j ≫
      P1.toSpec (FractionRing (MvPolynomial (Fin n) k))) =
    gam2 K n j π hj ≫ specExt (FractionRing (MvPolynomial (Fin n) k))
      (FractionRing (MvPolynomial (Fin n) K)) := by
  have h1 : gamT1 K n j π hj ≫ pullback.snd π (gι0 k n j) = gamU1 K n j π hj :=
    pullback.lift_snd _ _ _
  have h2 : gamU1 K n j π hj ≫ pullback.snd (gj0 k n j) (specFK (MvPolynomial (Fin n) k)) =
      gamB2 K n j π hj := pullback.lift_snd _ _ _
  rw [reassoc_of% h1]
  unfold gj1
  have hc : chartOf (MvPolynomial.uniqueAlgEquiv (FractionRing (MvPolynomial (Fin n) k)) (Fin 1)) ≫
      P1.toSpec (FractionRing (MvPolynomial (Fin n) k)) =
      specPrK (MvPolynomial (Fin n) k) := chartOf_comp _
  rw [Category.assoc, reassoc_of% h2, hc]
  have h := (isPullback_specFK (MvPolynomial (Fin n) k)).lift_snd (gamU0 K n j π hj ≫ gj0 k n j)
    (gam2 K n j π hj ≫ Spec.map (CommRingCat.ofHom (fracMap k K n))) (gamU0_gj0_comp K n j π hj)
  exact h

/-- The map `γ : M ⟶ T₁ ⊗_{k(x)} K(x)`. -/
def gam : MK K n j π hj ⟶ bcK (k := FractionRing (MvPolynomial (Fin n) k))
    (FractionRing (MvPolynomial (Fin n) K))
    (pullback.snd π (gι0 k n j) ≫ gj1 k n j ≫ P1.toSpec (FractionRing (MvPolynomial (Fin n) k))) :=
  pullback.lift (gamT1 K n j π hj) (gam2 K n j π hj) (gamT1_struct K n j π hj)

theorem gam_comp
    (hρ : pullback.fst π (gι0 k n j) ≫ π ≫ j ≫ Pn.toSpec k (n + 1) =
      (pullback.snd π (gι0 k n j) ≫ gj1 k n j ≫ P1.toSpec (FractionRing (MvPolynomial (Fin n) k))) ≫
        specExt k (FractionRing (MvPolynomial (Fin n) k))) :
    gam K n j π hj ≫ bcGen (k := k) (k₁ := FractionRing (MvPolynomial (Fin n) k)) (K := K)
      (K₁ := FractionRing (MvPolynomial (Fin n) K)) (pullback.fst π (gι0 k n j)) hρ =
    rhoK K n j π hj := by
  have e1 : gam K n j π hj ≫ pullback.fst _ _ = gamT1 K n j π hj := pullback.lift_fst _ _ _
  have e2 : gam K n j π hj ≫ pullback.snd _ _ = gam2 K n j π hj := pullback.lift_snd _ _ _
  have e3 : gamT1 K n j π hj ≫ pullback.fst π (gι0 k n j) = gamT K n j π hj :=
    pullback.lift_fst _ _ _
  apply pullback.hom_ext
  · rw [Category.assoc, bcGen_fst, reassoc_of% e1, e3]
    rfl
  · rw [Category.assoc, bcGen_snd, reassoc_of% e2]
    have c1 : πK K n j π ≫ pullback.snd (j ≫ Pn.toSpec k (n + 1)) (specExt k K) =
        pullback.snd (π ≫ j ≫ Pn.toSpec k (n + 1)) (specExt k K) := bcMap_snd K π rfl
    unfold rhoK
    rw [← c1, Category.assoc, pullback.condition_assoc (f := πK K n j π)
      (g := (U0K K n j).ι), ← gK_specKR K n j hj,
      ← Category.assoc (pullback.snd (πK K n j π) (U0K K n j).ι),
      ← Category.assoc (pullback.fst _ _), pullback.condition, Category.assoc, specGen_comp_specKR]
    rfl

end Gamma

end KLOS.Descent.PnExt

end
