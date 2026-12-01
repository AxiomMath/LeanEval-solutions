module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceBridgeTransport
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceBridgeAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceEval
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadHomMul
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NTDTrace

set_option maxSynthPendingDepth 3

/-!
# Transport of points along `(k̄ ⊗_k A) ⊗_{k̄} Ω ≃ Ω ⊗_k A`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial TensorProduct KLOS.Neron.Spec

universe u

namespace KLOS.Descent

section

variable {k : Type u} [Field k] (f : k[X]) (kbar Ω : Type u) [Field kbar] [Field Ω]
  [Algebra k kbar] [Algebra k Ω] [Algebra kbar Ω] [IsScalarTower k kbar Ω]

/-- The ring map `Ā → Ω ⊗_k A`, `κ ⊗ a ↦ κ ⊗ a`, through `Ā → Ā ⊗_{k̄} Ω ≃ Ω ⊗_k A`. -/
def omegaDelta : kbar ⊗[k] Localization.Away f →+* Ω ⊗[k] Localization.Away f :=
  (deltaEquiv (k := k) kbar Ω (Localization.Away f)).toRingEquiv.toRingHom.comp
    (Algebra.TensorProduct.includeLeftRingHom (R := kbar) (A := kbar ⊗[k] Localization.Away f)
      (B := Ω))

theorem omegaDelta_eq_mapT :
    omegaDelta f kbar Ω = (mapT f (IsScalarTower.toAlgHom k kbar Ω)).toRingHom := by
  refine RingHom.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul κ a =>
    simp [omegaDelta, mapT, deltaEquiv_tmul, Algebra.smul_def]
  | add x y hx hy => simp_all

theorem omegaDelta_comp_incl :
    (omegaDelta f kbar Ω).comp (Algebra.TensorProduct.includeRight (R := k) (A := kbar)
      (B := Localization.Away f)).toRingHom = inclA f Ω := by
  rw [omegaDelta_eq_mapT]
  exact mapT_comp_inclA f _

theorem omegaDelta_comp_includeLeft :
    (omegaDelta f kbar Ω).comp (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := kbar)
      (B := Localization.Away f)) =
      (algebraMap Ω (Ω ⊗[k] Localization.Away f)).comp (algebraMap kbar Ω) := by
  refine RingHom.ext fun r => ?_
  rw [omegaDelta_eq_mapT]
  simp [mapT, Algebra.TensorProduct.algebraMap_apply]

theorem omegaDelta_comp_algebraMap :
    (omegaDelta f kbar Ω).comp (algebraMap kbar (kbar ⊗[k] Localization.Away f)) =
      (algebraMap Ω (Ω ⊗[k] Localization.Away f)).comp (algebraMap kbar Ω) := by
  refine RingHom.ext fun r => ?_
  rw [omegaDelta_eq_mapT]
  simp [mapT, Algebra.TensorProduct.algebraMap_apply]

section Gen

variable {k : Type u} [Field k] (f : k[X]) (kbar Ω : Type u) [Field kbar] [Field Ω]
  [Algebra k kbar] [Algebra k Ω] [Algebra kbar Ω]

/-- Transport of `traceAt` along an arbitrary ring map `ρ : Ā ⊗_{k̄} Ω → R`. -/
theorem map_traceAt_eq_pullLift (J : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj J]
    (B : Over (Spec (CommRingCat.of kbar))) [GrpObj B]
    (τ : Bbc k kbar (Localization.Away f) B ⟶ Jbc k kbar (Localization.Away f) J)
    {R : Type u} [CommRing R] {θ : kbar →+* R} (χ : kbar ⊗[k] Localization.Away f →+* R)
    (hθ : χ.comp (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := kbar)
        (B := Localization.Away f)) = θ)
    (ρ : (kbar ⊗[k] Localization.Away f) ⊗[kbar] Ω →+* R)
    (hρ : ρ.comp (Algebra.TensorProduct.includeLeftRingHom (R := kbar)
      (A := kbar ⊗[k] Localization.Away f) (B := Ω)) = χ)
    (hh : (ρ.comp (Algebra.TensorProduct.includeRight (R := kbar)
      (A := kbar ⊗[k] Localization.Away f) (B := Ω)).toRingHom).comp (algebraMap kbar Ω) = θ)
    (a : PtsAt B (algebraMap kbar Ω)) :
    PtsAt.map (Jbar kbar J) ρ hρ
        (traceAt (k := kbar) (A := kbar ⊗[k] Localization.Away f) B (Jbar kbar J) τ
          (a : constPts B Ω)) =
      pullLift (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := kbar)
        (B := Localization.Away f)) B χ hθ
        (PtsAt.map B (ρ.comp (Algebra.TensorProduct.includeRight (R := kbar)
      (A := kbar ⊗[k] Localization.Away f) (B := Ω)).toRingHom) hh a) ≫ τ := by
  subst hθ
  letI : Algebra kbar R := (χ.comp (algebraMap kbar (kbar ⊗[k] Localization.Away f))).toAlgebra
  letI : Algebra (kbar ⊗[k] Localization.Away f) R := χ.toAlgebra
  haveI : @IsScalarTower kbar (kbar ⊗[k] Localization.Away f) R
      Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq (fun r => rfl)
  let ρ' : ((kbar ⊗[k] Localization.Away f) ⊗[kbar] Ω) →ₐ[kbar] R :=
    { toRingHom := ρ
      commutes' := fun r => by
        show ρ (algebraMap kbar _ r) = χ (algebraMap kbar _ r)
        rw [← hρ]; rfl }
  have h1 := evalAt_natural (k := kbar) (A := kbar ⊗[k] Localization.Away f)
    (A' := (kbar ⊗[k] Localization.Away f) ⊗[kbar] Ω) (A'' := R)
    ρ' hρ τ
    (constPtsMap (Algebra.TensorProduct.includeRight (R := kbar) (A := kbar ⊗[k] Localization.Away f)
      (B := Ω)) a)
  have h2 := evalAt_eq_pullLift (k := k) (kbar := kbar) (Localization.Away f) J B τ χ
    (PtsAt.map B (ρ.comp (Algebra.TensorProduct.includeRight (R := kbar)
      (A := kbar ⊗[k] Localization.Away f) (B := Ω)).toRingHom) hh a)
  have hc : constPtsMap ρ' (constPtsMap (Algebra.TensorProduct.includeRight (R := kbar)
        (A := kbar ⊗[k] Localization.Away f) (B := Ω)) a) =
      PtsAt.map B (ρ.comp (Algebra.TensorProduct.includeRight (R := kbar)
      (A := kbar ⊗[k] Localization.Away f) (B := Ω)).toRingHom) hh a := by
    simp only [constPtsMap, PtsAt.map, MonoidHom.coe_mk, OneHom.coe_mk]
    refine (Category.assoc _ _ a).symm.trans (congrArg (· ≫ a) ?_)
    ext
    exact (Spec.map_comp _ _).symm
  unfold traceAt
  refine h1.trans ?_
  refine (congrArg (evalAt τ) hc).trans ?_
  exact h2

end Gen

section Main

variable {k : Type u} [Field k] (f : k[X]) (kbar Ω : Type u) [Field kbar] [Field Ω]
  [Algebra k kbar] [Algebra k Ω] [Algebra kbar Ω] [IsScalarTower k kbar Ω]

theorem delta_comp_includeRight :
    ((deltaEquiv (k := k) kbar Ω (Localization.Away f)).toRingEquiv.toRingHom).comp
      (Algebra.TensorProduct.includeRight (R := kbar) (A := kbar ⊗[k] Localization.Away f)
        (B := Ω)).toRingHom = algebraMap Ω (Ω ⊗[k] Localization.Away f) := by
  refine RingHom.ext fun w => ?_
  have := deltaEquiv_tmul (k := k) kbar Ω (Localization.Away f) 1 1 w
  rw [← Algebra.TensorProduct.one_def] at this
  simpa [Algebra.TensorProduct.algebraMap_apply] using this

theorem evalSch_eq_omegaDelta (J : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj J]
    (B : Over (Spec (CommRingCat.of kbar))) [GrpObj B]
    (τ : Bbc k kbar (Localization.Away f) B ⟶ Jbc k kbar (Localization.Away f) J)
    (y : PtsAt B ((algebraMap Ω (Ω ⊗[k] Localization.Away f)).comp (algebraMap kbar Ω))) :
    evalSch k kbar (Localization.Away f) J B τ
        ((algebraMap Ω (Ω ⊗[k] Localization.Away f)).comp (algebraMap kbar Ω)) (inclA f Ω)
        (by ext; simp [inclA, Algebra.TensorProduct.algebraMap_apply,
          ← IsScalarTower.algebraMap_apply k kbar Ω]) y =
      evalOmega (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := kbar)
        (B := Localization.Away f))
        (Algebra.TensorProduct.includeRight (R := k) (A := kbar) (B := Localization.Away f)).toRingHom
        B J τ (omegaDelta f kbar Ω) (omegaDelta_comp_includeLeft f kbar Ω)
        (omegaDelta_comp_incl f kbar Ω) y := by
  have e := tensLift_unique k kbar (Localization.Away f)
    ((algebraMap Ω (Ω ⊗[k] Localization.Away f)).comp (algebraMap kbar Ω)) (inclA f Ω)
    (by ext; simp [inclA, Algebra.TensorProduct.algebraMap_apply,
          ← IsScalarTower.algebraMap_apply k kbar Ω]) (omegaDelta f kbar Ω)
    (omegaDelta_comp_includeLeft f kbar Ω) (omegaDelta_comp_incl f kbar Ω)
  unfold evalSch
  exact (evalOmega_congr_omega (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := kbar)
      (B := Localization.Away f))
    (Algebra.TensorProduct.includeRight (R := k) (A := kbar) (B := Localization.Away f)).toRingHom
    B J τ (omegaDelta f kbar Ω) (tensLift k kbar (Localization.Away f) _ (inclA f Ω) _) e
    (omegaDelta_comp_includeLeft f kbar Ω)
    (tensLift_left k kbar (Localization.Away f) _ _ _) (omegaDelta_comp_incl f kbar Ω)
    (tensLift_right k kbar (Localization.Away f) _ _ _)
    y).symm

/-- Transport of the trace along `Ā ⊗_{k̄} Ω ≃ Ω ⊗_k A`. -/
theorem pullProj_map_traceAt (J : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj J]
    (B : Over (Spec (CommRingCat.of kbar))) [GrpObj B]
    (τ : Bbc k kbar (Localization.Away f) B ⟶ Jbc k kbar (Localization.Away f) J)
    (a : PtsAt B (algebraMap kbar Ω)) :
    pullProj (Algebra.TensorProduct.includeRight (R := k) (A := kbar)
      (B := Localization.Away f)).toRingHom J (omegaDelta f kbar Ω) (omegaDelta_comp_incl f kbar Ω)
      (PtsAt.map (Jbar kbar J) (deltaEquiv (k := k) kbar Ω (Localization.Away f)).toRingEquiv.toRingHom
        rfl (traceAt (k := kbar) (A := kbar ⊗[k] Localization.Away f) B (Jbar kbar J) τ
          (a : constPts B Ω))) =
      evalSch k kbar (Localization.Away f) J B τ
        ((algebraMap Ω (Ω ⊗[k] Localization.Away f)).comp (algebraMap kbar Ω)) (inclA f Ω)
        (by ext; simp [inclA, Algebra.TensorProduct.algebraMap_apply,
          ← IsScalarTower.algebraMap_apply k kbar Ω])
        (PtsAt.map B (algebraMap Ω (Ω ⊗[k] Localization.Away f)) rfl a) := by
  have hh : (((deltaEquiv (k := k) kbar Ω (Localization.Away f)).toRingEquiv.toRingHom).comp
      (Algebra.TensorProduct.includeRight (R := kbar) (A := kbar ⊗[k] Localization.Away f)
        (B := Ω)).toRingHom).comp (algebraMap kbar Ω) =
      (algebraMap Ω (Ω ⊗[k] Localization.Away f)).comp (algebraMap kbar Ω) := by
    rw [delta_comp_includeRight]
  have key := map_traceAt_eq_pullLift f kbar Ω J B τ (omegaDelta f kbar Ω)
    (omegaDelta_comp_includeLeft f kbar Ω)
    (deltaEquiv (k := k) kbar Ω (Localization.Away f)).toRingEquiv.toRingHom rfl hh a
  refine (congrArg (pullProj _ J _ _) key).trans ?_
  have hmap : PtsAt.map B (((deltaEquiv (k := k) kbar Ω (Localization.Away f)).toRingEquiv.toRingHom).comp
      (Algebra.TensorProduct.includeRight (R := kbar) (A := kbar ⊗[k] Localization.Away f)
        (B := Ω)).toRingHom) hh a =
      PtsAt.map B (algebraMap Ω (Ω ⊗[k] Localization.Away f)) rfl a :=
    PtsAt.map_congr B (delta_comp_includeRight f kbar Ω) _ _ a
  rw [hmap]
  exact (evalSch_eq_omegaDelta f kbar Ω J B τ _).symm

end Main

end

end KLOS.Descent

end
