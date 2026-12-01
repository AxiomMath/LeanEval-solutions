module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.BaseChangeMain
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.BaseChangeRing
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.BaseChangeSections

set_option maxSynthPendingDepth 3

/-!
# Restriction of sections `J(L ⊗ k[X]_f) → J'(L ⊗ k[X]_{fg})`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial TensorProduct KLOS.Neron.Spec

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {f : k[X]} (g : k[X])
  (J : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj J]
  (L : Type u) [Field L] [Algebra k L]

theorem resMap_algebraMap (x : k[X]) :
    resMap (f := f) g (algebraMap k[X] (Localization.Away f) x) =
      algebraMap k[X] (Localization.Away (f * g)) x := by
  simp [resMap, IsLocalization.Away.lift]

/-- `resMap` as a `k`-algebra map. -/
def resAlg : Localization.Away f →ₐ[k] Localization.Away (f * g) :=
  { resMap (f := f) g with
    commutes' := fun c => by
      have := resMap_algebraMap (f := f) g (Polynomial.C c)
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply] at this
      simpa [IsScalarTower.algebraMap_apply k k[X] (Localization.Away (f * g))] using this }

/-- `L ⊗ k[X]_f → L ⊗ k[X]_{fg}`. -/
def resT : L ⊗[k] Localization.Away f →+* L ⊗[k] Localization.Away (f * g) :=
  (Algebra.TensorProduct.map (AlgHom.id k L) (resAlg (f := f) g)).toRingHom

theorem resT_comp_inclA : (resT (f := f) g L).comp (inclA f L) = (inclA (f * g) L).comp (resMap (f := f) g) := by
  ext x
  simp [resT, inclA, resAlg]

theorem resMap_injective (hf : f ≠ 0) (hg : g ≠ 0) : Function.Injective (resMap (f := f) g) := by
  unfold resMap
  have h0 : (0 : k[X]) ∉ Submonoid.powers (f * g) := by
    rintro ⟨n, hn⟩
    exact pow_ne_zero n (mul_ne_zero hf hg) hn
  have hinj : Function.Injective (algebraMap k[X] (Localization.Away (f * g))) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors (mul_ne_zero hf hg))
  refine (IsLocalization.lift_injective_iff (M := Submonoid.powers f) _).2 ?_
  intro x y
  have hinjf : Function.Injective (algebraMap k[X] (Localization.Away f)) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  exact ⟨fun h => by rw [hinjf h], fun h => by rw [hinj h]⟩

theorem isDomain_tensor (hf : f ≠ 0) : IsDomain (L ⊗[k] Localization.Away f) := by
  have hf' : f.map (algebraMap k L) ≠ 0 := fun h =>
    hf ((Polynomial.map_eq_zero_iff (algebraMap k L).injective).mp h)
  haveI : IsDomain (A1 f L) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hf')
  exact MulEquiv.isDomain (A1 f L)
    (RingEquiv.ofRingHom (σ1 f L) (ρ1 f L) (σ1_ρ1 f L) (ρ1_σ1 f L)).toMulEquiv

theorem resT_injective (hf : f ≠ 0) (hg : g ≠ 0) : Function.Injective (resT (f := f) g L) := by
  have h1 : Function.Injective (resAlg (f := f) g).toLinearMap := resMap_injective g hf hg
  have := Module.Flat.lTensor_preserves_injective_linearMap (M := L) _ h1
  have key : ∀ x, LinearMap.lTensor L (resAlg (f := f) g).toLinearMap x = resT (f := f) g L x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [resT]
    | add x y hx hy => rw [map_add, hx, hy, map_add]
  intro x y hxy
  apply this
  rw [key, key]; exact hxy

theorem resT_dominant (hf : f ≠ 0) (hg : g ≠ 0) :
    IsDominant (Spec.map (CommRingCat.ofHom (resT (f := f) g L))) := by
  constructor
  change DenseRange (PrimeSpectrum.comap (resT (f := f) g L))
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
  exact ((RingHom.injective_iff_ker_eq_bot _).mp (resT_injective (f := f) g L hf hg)).trans_le bot_le

theorem ptsMap_resT_injective [IsSeparated J.hom] (hf : f ≠ 0) (hg : g ≠ 0) :
    Function.Injective (PtsAt.map J (resT (f := f) g L) (resT_comp_inclA (f := f) g L)) := by
  haveI := isDomain_tensor (f := f) L hf
  haveI := resT_dominant (f := f) g L hf hg
  haveI : IsReduced (Over.mk (Spec.map (CommRingCat.ofHom (inclA f L)))).left := by
    show IsReduced (Spec (CommRingCat.of (L ⊗[k] Localization.Away f)))
    infer_instance
  intro s t hst
  apply Over.OverMorphism.ext
  have h1 := congrArg Over.Hom.left hst
  simp only [PtsAt.map, MonoidHom.coe_mk, OneHom.coe_mk, Over.comp_left, ptsHom,
    Over.homMk_left] at h1
  refine ext_of_isDominant_of_isSeparated J.hom ?_ (Spec.map (CommRingCat.ofHom (resT (f := f) g L))) h1
  rw [Over.w s, Over.w t]

/-- restriction of sections. -/
def resPts : Sec f J L →* Sec (f * g) (baseChangeOver (resMap (f := f) g) J) L :=
  (ptsPullback (resMap (f := f) g) J (inclA (f * g) L)).symm.toMonoidHom.comp
    (PtsAt.map J (resT (f := f) g L) (resT_comp_inclA (f := f) g L))

theorem resPts_injective [IsSeparated J.hom] (hf : f ≠ 0) (hg : g ≠ 0) :
    Function.Injective (resPts g J L) := by
  intro s t h
  have := congrArg (ptsPullback (resMap (f := f) g) J (inclA (f * g) L)) h
  simp only [resPts, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
    MulEquiv.apply_symm_apply] at this
  exact ptsMap_resT_injective g J L hf hg this

theorem Sp_resPts (a : L) (hu : IsUnit (Polynomial.aeval a (f * g))) (hu' : IsUnit (Polynomial.aeval a f))
    (s : Sec f J L) (hs : Sp f J L a hu' s = 1) : Sp (f * g) _ L a hu (resPts g J L s) = 1 := by
  apply (ptsPullback (resMap (f := f) g) J (evalAwayR (f * g) a hu).toRingHom).injective
  rw [map_one]
  unfold Sp
  have := ptsPullback_map (resMap (f := f) g) J (inclA (f * g) L) (evalAwayR (f * g) a hu).toRingHom
    (evT (f * g) L a hu).toRingHom (evT_comp_inclA (f * g) L a hu) (resPts g J L s)
  show ptsPullback _ J _ (PtsAt.map _ _ _ (resPts g J L s)) = 1
  rw [this]
  have h2 : ptsPullback (resMap (f := f) g) J (inclA (f * g) L) (resPts g J L s) =
      PtsAt.map J (resT (f := f) g L) (resT_comp_inclA (f := f) g L) s := by
    simp [resPts]
  rw [h2, PtsAt.map_map]
  have e1 : (evalAwayR (f * g) a hu).toRingHom.comp (resMap (f := f) g) =
      (evalAwayR f a hu').toRingHom := by
    refine IsLocalization.ringHom_ext (Submonoid.powers f) (Polynomial.ringHom_ext (fun c => ?_) ?_)
    · simp [resMap_algebraMap, evalAwayR_algebraMap]
    · simp [resMap_algebraMap, evalAwayR_algebraMap]
  have e2 : (evT (f * g) L a hu).toRingHom.comp (resT (f := f) g L) =
      (evT f L a hu').toRingHom := by
    have : ((evT (f * g) L a hu).restrictScalars k).comp (Algebra.TensorProduct.map (AlgHom.id k L)
        (resAlg (f := f) g)) = (evT f L a hu').restrictScalars k := by
      apply Algebra.TensorProduct.ext
      · ext x; simp [evT]
      · apply AlgHom.ext
        intro x
        have h1 := congrArg (fun φ => φ x) e1
        simpa [evT, resAlg] using h1
    exact congrArg AlgHom.toRingHom this
  have key : ptsCongr J e1.symm (Sp f J L a hu' s) =
      PtsAt.map J ((evT (f * g) L a hu).toRingHom.comp (resT (f := f) g L)) (by
        rw [RingHom.comp_assoc, resT_comp_inclA, ← RingHom.comp_assoc, evT_comp_inclA]) s := by
    rw [ptsCongr_apply]
    unfold Sp
    rw [PtsAt.map_map]
    exact PtsAt.map_congr J (by rw [RingHom.id_comp]; exact e2.symm) _ _ s
  rw [← key, hs, map_one]


end KLOS.Descent
end
