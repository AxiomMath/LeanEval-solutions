module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlueRealizes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GRelJacobianK2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlueWEDim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.GGeomIntegral
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlueFinal

set_option maxSynthPendingDepth 3

/-!
# `D.Realizes` at `K = k`

For `k` algebraically closed, the `D` of `relJacobianK_of_relJacobian` satisfies `Realizes`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial TensorProduct Stacks.SheafOfModules KLOS.Neron
open KLOS.Neron.Spec (PtsAt VanishesAt Sections picDegZero EssFT essFT_algebraMap_fractionRing)

open KLOS.Descent.Lnt (GSetting)
open KLOS.Neron.Spec.G
open KLOS.Descent.Glue

universe u

namespace KLOS.Descent.G.Glue

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}}
  {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}
  (h : GSetting k Cb U T cb j π) {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
  (c : Chart (j ≫ cb) Ab) (R : KLOS.Neron.Spec.G.RelJacobian h c)

instance isDomain_tensor_self (Ab : Type u) [CommRing Ab] [Algebra k Ab] [IsDomain Ab] :
    IsDomain (k ⊗[k] Ab) :=
  (Algebra.TensorProduct.lid k Ab).toRingEquiv.toMulEquiv.isDomain Ab

include h in
theorem generic_core [Nonempty (Ab →ₐ[k] k)] (M : ModelAJ c π R.J) (hlink : PhiLink h c R M)
    (x : P0K c (π := π))
    (hx : pullbackPicardHom (toBaseChange (π := π) c k (incA (k := k) (Ab := Ab) k)
      (algebraMap k _) (incA_compat (k := k) (Ab := Ab) k)) (x : (baseChangeK (j ≫ cb) π k).picardGroup) ∈
        famDegZero c π (incA (k := k) (Ab := Ab) k))
    (hess : EssFT ((algebraMap (k ⊗[k] Ab) (FractionRing (k ⊗[k] Ab))).comp
      (incA (k := k) (Ab := Ab) k))) :
    PtsAt.map R.J (algebraMap (k ⊗[k] Ab) (FractionRing (k ⊗[k] Ab))) rfl
        (ΦK h c R (Multiplicative.ofAdd x)) =
      M.aj _ hess (Multiplicative.ofAdd
        ⟨pullbackPicardHom (fibreMap c π (incA (k := k) (Ab := Ab) k) (algebraMap _
          (FractionRing (k ⊗[k] Ab))))
          (pullbackPicardHom (toBaseChange (π := π) c k (incA (k := k) (Ab := Ab) k)
            (algebraMap k _) (incA_compat (k := k) (Ab := Ab) k))
            (x : (baseChangeK (j ≫ cb) π k).picardGroup)),
          mem_picDegZero_of_famDegZero' c π _ hx _⟩) := by
  let x0 := (P0eqK c (π := π)).symm x
  have hx0def : x0 = (P0eqK c (π := π)).symm x := rfl
  have hxeq : (x : (baseChangeK (j ≫ cb) π k).picardGroup) =
      picEquivK (j ≫ cb) π (x0 : T.picardGroup) := by
    rw [hx0def, coe_P0eqK_symm, AddEquiv.apply_symm_apply]
  have hclass : pullbackPicardHom (fibreMap c π (incA (k := k) (Ab := Ab) k)
      (algebraMap _ (FractionRing (k ⊗[k] Ab))))
      (pullbackPicardHom (toBaseChange (π := π) c k (incA (k := k) (Ab := Ab) k)
        (algebraMap k _) (incA_compat (k := k) (Ab := Ab) k))
        (x : (baseChangeK (j ≫ cb) π k).picardGroup)) =
      pullbackPicardHom (baseFibreι c π ((algebraMap (k ⊗[k] Ab) (FractionRing (k ⊗[k] Ab))).comp
        (incA (k := k) (Ab := Ab) k))) (x0 : T.picardGroup) := by
    refine (congrArg (fun y => pullbackPicardHom (fibreMap c π (incA (k := k) (Ab := Ab) k)
      (algebraMap _ (FractionRing (k ⊗[k] Ab))))
      (pullbackPicardHom (toBaseChange (π := π) c k (incA (k := k) (Ab := Ab) k)
        (algebraMap k _) (incA_compat (k := k) (Ab := Ab) k)) y)) hxeq).trans ?_
    refine (congrArg (pullbackPicardHom _) (toBaseChange_picEquivK (π := π) c _)).trans ?_
    exact (pullbackPicardHom_comp_apply _ _ _).symm.trans
      (congrArg (fun f => pullbackPicardHom f _) (fibreMap_fst' c _ _))
  have hxx := mem_picDegZero_of_famDegZero' c π _ hx (algebraMap _ (FractionRing (k ⊗[k] Ab)))
  have hxx0 : pullbackPicardHom (baseFibreι c π ((algebraMap (k ⊗[k] Ab)
      (FractionRing (k ⊗[k] Ab))).comp (incA (k := k) (Ab := Ab) k))) (x0 : T.picardGroup) ∈
      picDegZero (baseFibreπ c π ((algebraMap (k ⊗[k] Ab)
      (FractionRing (k ⊗[k] Ab))).comp (incA (k := k) (Ab := Ab) k))) :=
    (congrArg (· ∈ picDegZero (baseFibreπ c π ((algebraMap (k ⊗[k] Ab)
      (FractionRing (k ⊗[k] Ab))).comp (incA (k := k) (Ab := Ab) k)))) hclass).mp hxx
  have e1 := ΦK_apply h c R x
  refine (congrArg (PtsAt.map R.J (algebraMap (k ⊗[k] Ab) (FractionRing (k ⊗[k] Ab))) rfl)
    e1).trans ?_
  refine (PtsAt.map_ofSection (J := R.J) _ rfl _).trans ?_
  refine (hlink _ hess x0 hxx0).trans ?_
  exact congrArg (M.aj _ hess) (congrArg Multiplicative.ofAdd (Subtype.ext hclass.symm))

include h in
/-- The `D` of `relJacobianK_of_relJacobian` is the canonical one for the model `M`. -/
theorem canonFor_of_relJacobian [Nonempty (Ab →ₐ[k] k)] (M : ModelAJ c π R.J)
    (hlink : PhiLink h c R M) :
    CanonFor M k (relJacobianK_of_relJacobian h c R M hlink) :=
  ⟨degZero_mem_K h c, mem_degZero_K h c, fun x hx hess => generic_core h c R M hlink x hx hess⟩

include h in
/-- **`Realizes` at `K = k`** (`k` algebraically closed of characteristic `0`) for the `D` built
from the relative Jacobian `R` and a model `M` with `Φ`–`aj` link. -/
theorem realizes_k [CharZero k] [IsAlgClosed k] [Nonempty (Ab →ₐ[k] k)] (M : ModelAJ c π R.J)
    (hlink : PhiLink h c R M) :
    (relJacobianK_of_relJacobian h c R M hlink).Realizes := by
  intro Rr _ _ _ _ _ 𝓛 hdeg P
  haveI : Algebra.Smooth k (k ⊗[k] Ab) := WE2.smooth_baseChange_chart h c k
  haveI : WE2.DimLE1 k Ab := WE2.dimLE1_chart h c
  haveI : Algebra.IsGeometricallyIntegral k Rr :=
    KLOS.Descent.Lnt.isGeometricallyIntegral_of_isAlgClosed k Rr
  obtain ⟨s, hs⟩ := exists_picMorphism_fg c M k Rr 𝓛 hdeg
  have key : ∀ ρ : Rr →ₐ[k] k, ∃ hx : pullbackPicardHom (sliceAt k Rr π ρ) 𝓛 ∈
      (relJacobianK_of_relJacobian h c R M hlink).P0,
      PtsAt.map R.J (rhoS (k := k) (Ab := Ab) k Rr ρ).toRingHom (rhoS_comp_psiS k Rr ρ) s =
        (relJacobianK_of_relJacobian h c R M hlink).Φ (Multiplicative.ofAdd ⟨_, hx⟩) :=
    fun ρ => core_k1 M k Rr _ (canonFor_of_relJacobian h c R M hlink) 𝓛 hdeg s hs ρ
  choose hx hΦ using key
  obtain ⟨ψ, hψ⟩ := exists_picMorphism_of_pts (k := k) (Ab := Ab) (J := R.J) k Rr s
    (fun ρ => (relJacobianK_of_relJacobian h c R M hlink).Φ (Multiplicative.ofAdd ⟨_, hx ρ⟩)) hΦ
  refine ⟨ψ, fun ρ _ => ⟨hx ρ, ?_⟩⟩
  exact ptsToSections_eq_of_ptsBar _ _ (hψ ρ)

include h in
/-- **`glue_hfg` over an algebraically closed base field `k = K`**, for the relative Jacobian `R` of a
`GSetting` with a model `M` of Abel–Jacobi maps (`Φ` compatible with `M.aj`).  Only the Poincaré
compatibility `hP` and the section `σ` remain hypotheses. -/
theorem glue_hfg_algClosed [CharZero k] [IsAlgClosed k] [Nonempty (Ab →ₐ[k] k)]
    (M : ModelAJ c π R.J) (hlink : PhiLink h c R M)
    (B : Over (Spec (CommRingCat.of k))) [GrpObj B] [IsCommMonObj B]
    (τ : (baseChangeFun k (k ⊗[k] Ab)).obj B ⟶ Jbar (k := k) k R.J)
    (hτ : @IsMaxConstantPair' _ _ _ _ _ (Jbar (k := k) k R.J) (Jbar.grp (k := k) k R.J) B _ τ)
    (σ : U ⟶ T) (hσ : σ ≫ π = 𝟙 U)
    (hP : (relJacobianK_of_relJacobian h c R M hlink).PoincareCompat σ hσ) :
    ∃ G : Finset (Sections (Jbar (k := k) k R.J)), ∀ s : Sections (Jbar (k := k) k R.J),
      ∃ a : constPts B k, ∃ g ∈ Subgroup.closure (G : Set _),
        PtsAt.ofSection _ (baseChangeHom (k := k) (A := k ⊗[k] Ab) k) s =
          traceAt B _ τ a *
            PtsAt.ofSection _ (baseChangeHom (k := k) (A := k ⊗[k] Ab) k) g := by
  haveI : Algebra.Smooth k (k ⊗[k] Ab) := WE2.smooth_baseChange_chart h c k
  exact glue_hfg_of_isAlgClosed (J := R.J) B τ hτ σ hσ _ (realizes_k h c R M hlink) hP

end KLOS.Descent.G.Glue

end
