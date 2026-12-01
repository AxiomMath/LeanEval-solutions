module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NeronPnExtBC

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The base change of the chart map `q₀ : U₀ ⟶ Spec k[x₁,…,xₙ]` to `K`

`Spec K[x₁,…,xₙ] = Spec k[x₁,…,xₙ] ×_k Spec K`, and the map `g : U₀,K ⟶ Spec K[x₁,…,xₙ]`
induced by `q₀`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron Stacks.SheafOfModules KLOS.Ji
  KLOS.Descent

universe u

namespace KLOS.Descent.PnExt

section Gen

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K] (n : ℕ)

/-- `Spec K[x₁,…,xₙ] ⟶ Spec k[x₁,…,xₙ]`. -/
def specRR : Spec (CommRingCat.of (MvPolynomial (Fin n) K)) ⟶
    Spec (CommRingCat.of (MvPolynomial (Fin n) k)) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap k K)))

/-- `Spec K[x₁,…,xₙ] ⟶ Spec K`. -/
def specKR : Spec (CommRingCat.of (MvPolynomial (Fin n) K)) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K)))

/-- `Spec k[x₁,…,xₙ] ⟶ Spec k`. -/
def specRk : Spec (CommRingCat.of (MvPolynomial (Fin n) k)) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k)))

theorem isPullback_specRR :
    IsPullback (specRR K n) (specKR K n) (specRk (k := k) n) (specExt k K) := by
  letI : Algebra (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) K) :=
    MvPolynomial.algebraMvPolynomial
  have : IsScalarTower k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) K) := inferInstance
  have : IsScalarTower k K (MvPolynomial (Fin n) K) := inferInstance
  have hP : Algebra.IsPushout k K (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) K) :=
    inferInstance
  have h := CommRingCat.isPushout_of_isPushout k K (MvPolynomial (Fin n) k)
    (MvPolynomial (Fin n) K)
  exact (isPullback_SpecMap_of_isPushout _ _ _ _ h).flip

variable {Y X : Scheme.{u}} (res : Y ⟶ X) (sY : Y ⟶ Spec (CommRingCat.of K))
  (sX : X ⟶ Spec (CommRingCat.of k))
  (q : X ⟶ Spec (CommRingCat.of (MvPolynomial (Fin n) k))) (hq : q ≫ specRk n = sX)
  (hpb : IsPullback res sY sX (specExt k K))

/-- The base change `g : Y ⟶ Spec K[x₁,…,xₙ]` of `q`. -/
def baseG : Y ⟶ Spec (CommRingCat.of (MvPolynomial (Fin n) K)) :=
  (isPullback_specRR K n).lift (res ≫ q) sY (by rw [Category.assoc, hq]; exact hpb.w)

include hpb in
theorem baseG_specRR : baseG K n res sY sX q hq hpb ≫ specRR K n = res ≫ q :=
  (isPullback_specRR K n).lift_fst _ _ _

include hpb in
theorem baseG_specKR : baseG K n res sY sX q hq hpb ≫ specKR K n = sY :=
  (isPullback_specRR K n).lift_snd _ _ _

theorem isPullback_baseG : IsPullback res (baseG K n res sY sX q hq hpb) q (specRR K n) := by
  have h1 := isPullback_specRR (k := k) K n
  refine IsPullback.of_bot ?_ ?_ h1
  · rw [baseG_specKR K n res sY sX q hq hpb, hq]; exact hpb
  · rw [baseG_specRR K n res sY sX q hq hpb]

end Gen

section Open

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K] (n : ℕ) {U : Scheme.{u}}
  (j : U ⟶ Pn k (n + 1))

/-- `U₀,K = (U₀ ×_k Spec K) ⊆ U_K`. -/
def U0K : (bcK K (j ≫ Pn.toSpec k (n + 1))).Opens :=
  pullback.fst (j ≫ Pn.toSpec k (n + 1)) (specExt k K) ⁻¹ᵁ (gU0 k n j)

/-- `U₀,K ⟶ U₀`. -/
def resU0K : (U0K K n j : Scheme.{u}) ⟶ (gU0 k n j : Scheme.{u}) :=
  pullback.fst (j ≫ Pn.toSpec k (n + 1)) (specExt k K) ∣_ gU0 k n j

theorem isPullback_resU0K :
    IsPullback (resU0K K n j) ((U0K K n j).ι ≫ pullback.snd (j ≫ Pn.toSpec k (n + 1)) (specExt k K))
      ((gU0 k n j).ι ≫ j ≫ Pn.toSpec k (n + 1)) (specExt k K) := by
  have h1 := isPullback_morphismRestrict
    (pullback.fst (j ≫ Pn.toSpec k (n + 1)) (specExt k K)) (gU0 k n j)
  have h2 := IsPullback.of_hasPullback (j ≫ Pn.toSpec k (n + 1)) (specExt k K)
  have := h1.paste_vert h2
  simpa [resU0K, U0K, Category.assoc] using this

theorem gU0_struct (hj : IsOpenImmersion j) :
    (gj0 k n j ≫ specPr (MvPolynomial (Fin n) k)) ≫ specRk n =
      (gU0 k n j).ι ≫ j ≫ Pn.toSpec k (n + 1) := by
  haveI := hj
  change gj0 k n j ≫ specPr (MvPolynomial (Fin n) k) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k))) = _
  rw [← spec_algebraMap_poly, ← chartR_comp, ← Category.assoc, gj0_comp, Category.assoc]

/-- The map `g : U₀,K ⟶ Spec K[x₁,…,xₙ]`. -/
def gK (hj : IsOpenImmersion j) : (U0K K n j : Scheme.{u}) ⟶
    Spec (CommRingCat.of (MvPolynomial (Fin n) K)) :=
  baseG K n (resU0K K n j) ((U0K K n j).ι ≫ pullback.snd _ _) _
    (gj0 k n j ≫ specPr (MvPolynomial (Fin n) k)) (gU0_struct n j hj) (isPullback_resU0K K n j)

theorem gK_specRR (hj : IsOpenImmersion j) :
    gK K n j hj ≫ specRR K n = resU0K K n j ≫ gj0 k n j ≫ specPr (MvPolynomial (Fin n) k) :=
  baseG_specRR _ _ _ _ _ _ _ _

theorem gK_specKR (hj : IsOpenImmersion j) :
    gK K n j hj ≫ specKR K n =
      (U0K K n j).ι ≫ pullback.snd (j ≫ Pn.toSpec k (n + 1)) (specExt k K) :=
  baseG_specKR _ _ _ _ _ _ _ _

theorem isPullback_gK (hj : IsOpenImmersion j) :
    IsPullback (resU0K K n j) (gK K n j hj) (gj0 k n j ≫ specPr (MvPolynomial (Fin n) k))
      (specRR K n) :=
  isPullback_baseG _ _ _ _ _ _ _ _

theorem quasiCompact_gK (hj : IsOpenImmersion j) : QuasiCompact (gK K n j hj) := by
  haveI : IsOpenImmersion j := hj
  haveI : IsNoetherianRing (CommRingCat.of (Polynomial (MvPolynomial (Fin n) k))) :=
    inferInstanceAs (IsNoetherianRing (Polynomial (MvPolynomial (Fin n) k)))
  have h2 : QuasiCompact (gj0 k n j) := inferInstance
  have h3 : QuasiCompact (specPr (MvPolynomial (Fin n) k)) := by unfold specPr; infer_instance
  have : QuasiCompact (gj0 k n j ≫ specPr (MvPolynomial (Fin n) k)) := inferInstance
  exact MorphismProperty.of_isPullback (P := @QuasiCompact) (isPullback_gK K n j hj) this

theorem quasiSeparated_gK (hj : IsOpenImmersion j) : QuasiSeparated (gK K n j hj) := by
  haveI : IsOpenImmersion j := hj
  haveI : IsNoetherianRing (CommRingCat.of (Polynomial (MvPolynomial (Fin n) k))) :=
    inferInstanceAs (IsNoetherianRing (Polynomial (MvPolynomial (Fin n) k)))
  have h2 : QuasiSeparated (gj0 k n j) := inferInstance
  have h3 : QuasiSeparated (specPr (MvPolynomial (Fin n) k)) := by unfold specPr; infer_instance
  have : QuasiSeparated (gj0 k n j ≫ specPr (MvPolynomial (Fin n) k)) := inferInstance
  exact MorphismProperty.of_isPullback (P := @QuasiSeparated) (isPullback_gK K n j hj) this

end Open

end KLOS.Descent.PnExt

end
