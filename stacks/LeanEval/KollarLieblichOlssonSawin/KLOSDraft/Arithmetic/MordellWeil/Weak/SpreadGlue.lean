module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spread

set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

/-!
# Glue for `division_points_unramified`: transport of points along equalities of structure maps
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open KLOS.Neron.Spec (PtsAt)

universe u

namespace KLOS.MordellWeil.Weak.Glue

variable {A₀ B B' : Type u} [CommRing A₀] [CommRing B] [CommRing B']
  (J : Over (Spec (CommRingCat.of A₀))) [GrpObj J]

theorem map_id {ψ : A₀ →+* B} (w : PtsAt J ψ) :
    KLOS.Neron.Spec.PtsAt.map J (RingHom.id B) (RingHom.id_comp ψ) w = w := by
  have : KLOS.Neron.Spec.ptsHom (A := A₀) (ψ := ψ) (ψ' := ψ) (RingHom.id B) (RingHom.id_comp ψ)
      = 𝟙 _ := by
    apply Over.OverMorphism.ext
    simp [KLOS.Neron.Spec.ptsHom]
  simp only [KLOS.Neron.Spec.PtsAt.map, MonoidHom.coe_mk, OneHom.coe_mk, this,
    Category.id_comp]

theorem map_congr {ψ : A₀ →+* B} {ψ' : A₀ →+* B'} {ρ ρ' : B →+* B'} (hρ : ρ = ρ')
    (h : ρ.comp ψ = ψ') (h' : ρ'.comp ψ = ψ') (w : PtsAt J ψ) :
    KLOS.Neron.Spec.PtsAt.map J ρ h w = KLOS.Neron.Spec.PtsAt.map J ρ' h' w := by
  subst hρ; rfl

/-- Transport of points along an equality of structure maps. -/
def cast {ψ ψ' : A₀ →+* B} (h : ψ = ψ') : PtsAt J ψ ≃* PtsAt J ψ' where
  toFun := KLOS.Neron.Spec.PtsAt.map J (RingHom.id B) (by rw [RingHom.id_comp, h])
  invFun := KLOS.Neron.Spec.PtsAt.map J (RingHom.id B) (by rw [RingHom.id_comp, h])
  left_inv w := by subst h; simp only [map_id]
  right_inv w := by subst h; simp only [map_id]
  map_mul' := map_mul _

theorem cast_map_comm {ψ₁ ψ₁' : A₀ →+* B} {ψ₂ ψ₂' : A₀ →+* B'} (h₁ : ψ₁ = ψ₁') (h₂ : ψ₂ = ψ₂')
    (ρ : B →+* B') (hρ : ρ.comp ψ₁ = ψ₂) (hρ' : ρ.comp ψ₁' = ψ₂') (w : PtsAt J ψ₁) :
    cast J h₂ (KLOS.Neron.Spec.PtsAt.map J ρ hρ w) =
      KLOS.Neron.Spec.PtsAt.map J ρ hρ' (cast J h₁ w) := by
  subst h₁ h₂
  change KLOS.Neron.Spec.PtsAt.map J (RingHom.id B') _ _ = KLOS.Neron.Spec.PtsAt.map J ρ _
    (KLOS.Neron.Spec.PtsAt.map J (RingHom.id B) _ _)
  rw [KLOS.Neron.Spec.PtsAt.map_map, KLOS.Neron.Spec.PtsAt.map_map]
  exact map_congr J (by ext; rfl) _ _ _

section Points

variable {K : Type u} [Field K] {A : Over (Spec (.of K))} [GrpObj A]
  {K' : Type u} [Field K'] [Algebra K K']

/-- `A(T)` (as `Pts`) to the generic-fibre form `PtsAt A (genBaseHom K K' T)`. -/
def ptsToGen (T : Type u) [Field T] [Algebra K T] [Algebra K' T] [IsScalarTower K K' T]
    (x : Pts A T) : PtsAt A (genBaseHom K K' T) :=
  cast A (by
    ext a
    simp only [genBaseHom, RingHom.comp_apply]
    exact IsScalarTower.algebraMap_apply K K' T a) (Additive.toMul x)

theorem ptsToGen_injective (T : Type u) [Field T] [Algebra K T] [Algebra K' T]
    [IsScalarTower K K' T] : Function.Injective (ptsToGen (A := A) (K' := K') T) := by
  intro x y h
  exact Additive.toMul.injective ((cast A _).injective h)

theorem ptsToGen_nsmul (T : Type u) [Field T] [Algebra K T] [Algebra K' T]
    [IsScalarTower K K' T] (n : ℕ) (x : Pts A T) :
    ptsToGen (K' := K') T (n • x) = ptsToGen (K' := K') T x ^ n := by
  unfold ptsToGen
  rw [toMul_nsmul, map_pow]

theorem ptsToGen_map (T T' : Type u) [Field T] [Algebra K T] [Algebra K' T] [IsScalarTower K K' T]
    [Field T'] [Algebra K T'] [Algebra K' T'] [IsScalarTower K K' T'] (ρ : T →ₐ[K'] T')
    (x : Pts A T) :
    ptsToGen (K' := K') T' (Pts.map (ρ.restrictScalars K) x) =
      PtsAt.map A ρ.toRingHom (by
        unfold genBaseHom; rw [← RingHom.comp_assoc]; congr 1; exact ρ.comp_algebraMap)
        (ptsToGen (K' := K') T x) := by
  unfold ptsToGen
  exact cast_map_comm A _ _ _ (ρ.restrictScalars K).comp_algebraMap _ (Additive.toMul x)

end Points

section Core

variable {K : Type u} [Field K] {Kb : Type u} [Field Kb] [Algebra K Kb]

/-- Key computation: the `Kb`-point `vQ` of `𝒜` lifting `Q` squares to the image of `w₀`. -/
theorem core_sq (A : Over (Spec (.of K))) [GrpObj A] (K' : IntermediateField K Kb)
    (R : Subalgebra ℤ K') (𝒜 : Over (Spec (.of R))) [GrpObj 𝒜]
    (gf : GenericFibre R 𝒜 A) (Q : Pts A Kb) (P : Pts A K')
    (hP : Pts.map K'.val P = 2 • Q) :
    (gf.e Kb).symm (ptsToGen (K' := K') Kb Q) ^ 2 =
      PtsAt.map 𝒜 (Algebra.ofId K' Kb).toRingHom
        (by ext r; rfl)
        ((gf.e K').symm (ptsToGen (K' := K') K' P)) := by
  apply (gf.e Kb).injective
  rw [map_pow, MulEquiv.apply_symm_apply, gf.natural K' Kb (Algebra.ofId K' Kb),
    MulEquiv.apply_symm_apply, ← ptsToGen_nsmul, ← hP]
  rw [show K'.val = (Algebra.ofId K' Kb).restrictScalars K from AlgHom.ext fun _ => rfl]
  exact ptsToGen_map (A := A) (K' := K') K' Kb (Algebra.ofId K' Kb) P

theorem core_fix (A : Over (Spec (.of K))) [GrpObj A] (K' : IntermediateField K Kb)
    (R : Subalgebra ℤ K') (𝒜 : Over (Spec (.of R))) [GrpObj 𝒜]
    (gf : GenericFibre R 𝒜 A) (Q : Pts A Kb) (g : Kb ≃ₐ[K'] Kb) :
    PtsAt.map 𝒜 g.toAlgHom.toRingHom (by unfold modelHom; rw [← RingHom.comp_assoc]; congr 1; exact g.toAlgHom.comp_algebraMap)
        ((gf.e Kb).symm (ptsToGen (K' := K') Kb Q)) =
      (gf.e Kb).symm (ptsToGen (K' := K') Kb Q) ↔
    (AlgEquiv.restrictScalarsHom K g) • Q = Q := by
  refine Iff.trans (gf.e Kb).injective.eq_iff.symm ?_
  rw [gf.natural Kb Kb g.toAlgHom, MulEquiv.apply_symm_apply]
  refine Iff.trans ?_ (ptsToGen_injective (A := A) (K' := K') Kb).eq_iff
  rw [galoisAction_smul_def]
  exact Eq.congr_left (ptsToGen_map (A := A) (K' := K') Kb Kb g.toAlgHom Q).symm

/-- Shortcut instances (typeclass search for these through `localRing` is slow). -/
instance localRing_algebra_base {K' : Type u} [Field K'] (R : Subalgebra ℤ K') [IsFractionRing R K']
    (p : Ideal R) [p.IsPrime] : Algebra R (localRing R p) := inferInstance

instance localRing_algebra_fixedField {K' : Type u} [Field K'] {Kb : Type u} [Field Kb]
    [Algebra K' Kb] (R : Subalgebra ℤ K') [IsFractionRing R K'] (p : Ideal R) [p.IsPrime]
    (F : IntermediateField K' Kb) : Algebra (localRing R p) F := inferInstance

instance localRing_algebra_integralClosure {K' : Type u} [Field K'] {Kb : Type u} [Field Kb]
    [Algebra K' Kb] (R : Subalgebra ℤ K') [IsFractionRing R K'] (p : Ideal R) [p.IsPrime]
    (F : IntermediateField K' Kb) : Algebra (localRing R p) (integralClosure (localRing R p) F) :=
  (integralClosure (localRing R p) F).algebra

/-- If the stabiliser of `Q` is exactly the group of automorphisms fixing `φ : C → Kb`, then the
fixed field of the stabiliser is generated over `K'` by the image of `φ`. -/
theorem fixedField_stabSub_eq_adjoin_range (A : Over (Spec (.of K))) [GrpObj A]
    {K' : IntermediateField K Kb} [IsGalois K' Kb] (R : Subalgebra ℤ K') [IsModel R]
    (p : Ideal R) [p.IsPrime] {Q : Pts A Kb} {C : Type u} [CommRing C]
    [Algebra (localRing R p) C] (φ : C →ₐ[localRing R p] Kb)
    (hmem : ∀ g : Kb ≃ₐ[K'] Kb, g ∈ stabSub (A := A) Kb K' Q ↔
      (g.toAlgHom.restrictScalars (localRing R p)).comp φ = φ) :
    IntermediateField.fixedField (stabSub (A := A) Kb K' Q) =
      IntermediateField.adjoin K' (Set.range φ) := by
  apply le_antisymm
  · intro x hx
    rw [← InfiniteGalois.fixedField_fixingSubgroup (IntermediateField.adjoin K' (Set.range φ))]
    rw [IntermediateField.mem_fixedField_iff] at hx ⊢
    intro g hg
    apply hx
    rw [hmem]
    ext c
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg (φ c)
      (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩)
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨c, rfl⟩
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro g hg
    exact congrArg (fun f => f c) ((hmem g).1 hg)

/-- The `Kb`-point `vQ'` of `𝒜` (viewed over `R_p`) squares to the image of the `R_p`-point `w'`. -/
theorem core_hsq (A : Over (Spec (.of K))) [GrpObj A] (K' : IntermediateField K Kb)
    (R : Subalgebra ℤ K') [IsModel R] (𝒜 : Over (Spec (.of R))) [GrpObj 𝒜]
    (gf : GenericFibre R 𝒜 A) (Q : Pts A Kb) (P : Pts A K') (hP : Pts.map K'.val P = 2 • Q)
    (p : Ideal R) [p.IsPrime] (w' : PtsAt 𝒜 (algebraMap R (localRing R p)))
    (hw' : PtsAt.map 𝒜 (localRing R p).val.toRingHom (localRing_val_comp R p) w' =
      (gf.e K').symm (ptsToGen (K' := K') K' P))
    (hcomp : modelHom R Kb = (algebraMap (localRing R p) Kb).comp (algebraMap R (localRing R p))) :
    cast 𝒜 hcomp ((gf.e Kb).symm (ptsToGen (K' := K') Kb Q)) ^ 2 =
      PtsAt.map 𝒜 (algebraMap (localRing R p) Kb) rfl w' := by
  refine (map_pow (cast 𝒜 hcomp) ((gf.e Kb).symm (ptsToGen (K' := K') Kb Q)) 2).symm.trans
    ((congrArg (cast 𝒜 hcomp) (core_sq A K' R 𝒜 gf Q P hP)).trans ?_)
  change PtsAt.map 𝒜 (RingHom.id Kb) _ (PtsAt.map 𝒜 _ _ ((gf.e K').symm (ptsToGen (K' := K') K' P))) = _
  rw [← hw', KLOS.Neron.Spec.PtsAt.map_map, KLOS.Neron.Spec.PtsAt.map_map]
  exact map_congr 𝒜 (by ext; rfl) _ _ _

/-- Galois-equivariance of the classifying map `φ : D.C → Kb` of the half `Q`. -/
theorem core_fix_iff (A : Over (Spec (.of K))) [GrpObj A] (K' : IntermediateField K Kb)
    (R : Subalgebra ℤ K') [IsModel R] (𝒜 : Over (Spec (.of R))) [GrpObj 𝒜]
    (gf : GenericFibre R 𝒜 A) (Q : Pts A Kb)
    (p : Ideal R) [p.IsPrime] (w' : PtsAt 𝒜 (algebraMap R (localRing R p)))
    (hcomp : modelHom R Kb = (algebraMap (localRing R p) Kb).comp (algebraMap R (localRing R p)))
    (D : DivisionModel (algebraMap R (localRing R p)) 𝒜 2 w')
    (φ : D.C →ₐ[localRing R p] Kb)
    (hφ : (D.pts Kb φ).1 = cast 𝒜 hcomp ((gf.e Kb).symm (ptsToGen (K' := K') Kb Q))) :
    ∀ g : Kb ≃ₐ[K'] Kb,
      (g.toAlgHom.restrictScalars (localRing R p)).comp φ = φ ↔
        (AlgEquiv.restrictScalarsHom K g) • Q = Q := by
  intro g
  rw [← core_fix A K' R 𝒜 gf Q g]
  refine Iff.trans (D.pts Kb).injective.eq_iff.symm ?_
  rw [Subtype.ext_iff, D.natural Kb Kb _ φ, hφ]
  have hc := cast_map_comm 𝒜 (ψ₁ := modelHom R Kb) (ψ₁' := (algebraMap (localRing R p) Kb).comp
    (algebraMap R (localRing R p))) (ψ₂ := modelHom R Kb) (ψ₂' := (algebraMap (localRing R p) Kb).comp
    (algebraMap R (localRing R p))) hcomp hcomp g.toAlgHom.toRingHom
    (by unfold modelHom; rw [← RingHom.comp_assoc]; congr 1; exact g.toAlgHom.comp_algebraMap)
    (by rw [← RingHom.comp_assoc]; congr 1
        exact (g.toAlgHom.restrictScalars (localRing R p)).comp_algebraMap)
      ((gf.e Kb).symm (ptsToGen (K' := K') Kb Q))
  refine Iff.trans ?_ (cast 𝒜 hcomp).injective.eq_iff
  exact Eq.congr_left hc.symm

/-- The `Rp`-algebra map `D.C → Kb` attached to a half `Q` (with `2Q = P` rational over `K'`) and its
Galois behaviour. -/
theorem core_unram (A : Over (Spec (.of K))) [GrpObj A] (K' : IntermediateField K Kb)
    [IsGalois K' Kb] (R : Subalgebra ℤ K') [IsModel R] (𝒜 : Over (Spec (.of R))) [GrpObj 𝒜]
    [IsCommMonObj 𝒜] [IsAbelianScheme 𝒜]
    (gf : GenericFibre R 𝒜 A) (Q : Pts A Kb) (P : Pts A K') (hP : Pts.map K'.val P = 2 • Q)
    (p : Ideal R) [p.IsPrime] (hp : p.height = 1) :
    Algebra.Etale (localRing R p) (integralClosure (localRing R p)
      (IntermediateField.fixedField (stabSub (A := A) Kb K' Q))) := by
  classical
  let w₀ := (gf.e K').symm (ptsToGen (K' := K') K' P)
  obtain ⟨w', hw'⟩ := extend_point R 𝒜 p hp w₀
  have hunit : IsUnit ((2 : ℕ) : R) := by
    simpa using IsModel.two (R := R)
  haveI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  obtain ⟨D⟩ := exists_divisionModel (algebraMap R (localRing R p)) 𝒜 2 hunit w'
  let vQ := (gf.e Kb).symm (ptsToGen (K' := K') Kb Q)
  have hcomp : modelHom R Kb = (algebraMap (localRing R p) Kb).comp (algebraMap R (localRing R p)) := by ext r; rfl
  let vQ' := cast 𝒜 hcomp vQ
  have hsq : vQ' ^ 2 = PtsAt.map 𝒜 (algebraMap (localRing R p) Kb) rfl w' :=
    core_hsq A K' R 𝒜 gf Q P hP p w' hw' hcomp
  let φ : D.C →ₐ[(localRing R p)] Kb := (D.pts Kb).symm ⟨vQ', hsq⟩
  have hφ : (D.pts Kb φ).1 = vQ' :=
    congrArg Subtype.val ((D.pts Kb).apply_symm_apply ⟨vQ', hsq⟩)
  have fix_iff : ∀ g : Kb ≃ₐ[K'] Kb,
      (g.toAlgHom.restrictScalars (localRing R p)).comp φ = φ ↔ (AlgEquiv.restrictScalarsHom K g) • Q = Q :=
    core_fix_iff A K' R 𝒜 gf Q p w' hcomp D φ hφ
  have key := etale_integralClosure_of_hom R p hp D.C φ
  have hmem : ∀ g : Kb ≃ₐ[K'] Kb, g ∈ stabSub (A := A) Kb K' Q ↔
      (g.toAlgHom.restrictScalars (localRing R p)).comp φ = φ := by
    intro g
    rw [fix_iff]
    simp [stabSub, MulAction.mem_stabilizer_iff, Subgroup.mem_comap]
  rw [fixedField_stabSub_eq_adjoin_range A R p φ hmem]
  exact key

end Core

end KLOS.MordellWeil.Weak.Glue

end
