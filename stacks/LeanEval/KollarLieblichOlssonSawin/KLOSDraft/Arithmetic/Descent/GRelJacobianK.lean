module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GNodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlueC
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GConstancy
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GNodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GPiecesDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.GSettingAPI
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.GNodes

set_option maxSynthPendingDepth 3

/-!
# `RelJacobianK` over `K = k`, built from the relative Jacobian

For the base field `K = k` itself (so `T_k ≅ T`, `U_k ≅ U`, `k ⊗_k Ab ≅ Ab`), the data
`D : RelJacobianK h c J k` is obtained from a `RelJacobian h c` whose `Φ` is compatible with a
model `M : ModelAJ c π J` of Abel–Jacobi maps (`PhiLink`):

* `P0` is `degZero c π` transported along `T_k ≅ T`; `Φ` is `R.Φ` followed by `J(Ab) → J(k ⊗ Ab)`;
* `mem_of_trivial` is `mem_degZero_of_trivial_aux`, `vanishes` is `R.vanishes`;
* `ker_pullback` is `R.ker_generic` plus `GSetting.exists_pullback_of_ker`;
* `pullback_mem`: `π^*y` is trivial on every fibre, and `Φ(π^*y)` is trivial at the generic point
  (`PhiLink`), hence trivial.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial TensorProduct Stacks.SheafOfModules KLOS.Neron
open KLOS.Neron.Spec (PtsAt VanishesAt Sections picDegZero EssFT essFT_algebraMap_fractionRing)

open KLOS.Descent.Lnt (GSetting)
open KLOS.Neron.Spec.G

universe u

namespace KLOS.Descent.G

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}}
  {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}

theorem specExt_self : specExt k k = 𝟙 (Spec (CommRingCat.of k)) := by
  simp [specExt]

instance : IsIso (specExt k k) := by rw [specExt_self]; infer_instance

/-- `T_k ⟶ T`. -/
abbrev eT0 (p : U ⟶ Spec (CommRingCat.of k)) (π : T ⟶ U) : baseChangeK p π k ⟶ T :=
  pullback.fst (π ≫ p) (specExt k k)

/-- `U_k ⟶ U`. -/
abbrev eU0 (p : U ⟶ Spec (CommRingCat.of k)) : baseChangeU p k ⟶ U :=
  pullback.fst p (specExt k k)

theorem pullbackPicardHom_eq_zero_of_isIso {X Y : Scheme.{u}} (g : X ⟶ Y) [IsIso g]
    (y : Y.picardGroup) (h : pullbackPicardHom g y = 0) : y = 0 := by
  have : pullbackPicardHom (inv g) (pullbackPicardHom g y) = y := by
    rw [← pullbackPicardHom_comp_apply, IsIso.inv_hom_id, pullbackPicardHom_id]; rfl
  rw [← this, h, map_zero]

/-- `Pic(T) ≃ Pic(T_k)`. -/
def picEquivK (p : U ⟶ Spec (CommRingCat.of k)) (π : T ⟶ U) :
    T.picardGroup ≃+ (baseChangeK p π k).picardGroup where
  toFun := pullbackPicardHom (eT0 p π)
  invFun := pullbackPicardHom (inv (eT0 p π))
  left_inv x := by
    show pullbackPicardHom (inv (eT0 p π)) (pullbackPicardHom (eT0 p π) x) = x
    rw [← pullbackPicardHom_comp_apply, IsIso.inv_hom_id, pullbackPicardHom_id]; rfl
  right_inv y := by
    show pullbackPicardHom (eT0 p π) (pullbackPicardHom (inv (eT0 p π)) y) = y
    rw [← pullbackPicardHom_comp_apply, IsIso.hom_inv_id, pullbackPicardHom_id]; rfl
  map_add' := map_add _


section Sections

variable {Ab : Type u} [CommRing Ab] [Algebra k Ab]

theorem ofSection_id_injective (J : Over (Spec (CommRingCat.of Ab))) [GrpObj J] :
    Function.Injective (PtsAt.ofSection J (RingHom.id Ab)) := by
  intro s t hst
  have h1 := Over.w (CartesianMonoidalCategory.toUnit
    (Over.mk (Spec.map (CommRingCat.ofHom (RingHom.id Ab))) : Over (Spec (CommRingCat.of Ab))))
  have h2 : (CartesianMonoidalCategory.toUnit
    (Over.mk (Spec.map (CommRingCat.ofHom (RingHom.id Ab))) : Over (Spec (CommRingCat.of Ab)))).left
      = 𝟙 _ := by simpa using h1
  have := congrArg CategoryTheory.Over.Hom.left hst
  simp only [PtsAt.ofSection, MonoidHom.coe_mk, OneHom.coe_mk, Over.comp_left] at this
  rw [h2] at this
  exact Over.OverMorphism.ext (by simpa using this)

theorem ofSection_inclA_injective (J : Over (Spec (CommRingCat.of Ab))) [GrpObj J] :
    Function.Injective (PtsAt.ofSection J (inclA (k := k) Ab k)) := by
  intro s t hst
  let ρ : k ⊗[k] Ab →+* Ab := (Algebra.TensorProduct.lid k Ab).toRingEquiv.toRingHom
  have hρ : ρ.comp (inclA (k := k) Ab k) = RingHom.id Ab := by
    ext x; simp [ρ, inclA]
  have := congrArg (PtsAt.map J ρ hρ) hst
  rw [PtsAt.map_ofSection, PtsAt.map_ofSection] at this
  exact ofSection_id_injective J this

end Sections


theorem pullback_pic_spec_zero {X V : Scheme.{u}} {L : Type u} [Field L]
    (g : X ⟶ Spec (CommRingCat.of L)) (a : Spec (CommRingCat.of L) ⟶ V) (y0 : V.picardGroup) :
    pullbackPicardHom (g ≫ a) y0 = 0 := by
  haveI := subsingleton_picardGroup_spec_field L
  rw [pullbackPicardHom_comp_apply, Subsingleton.elim (pullbackPicardHom a y0) 0, map_zero]

section Main

variable (h : GSetting k Cb U T cb j π) {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
  (c : Chart (j ≫ cb) Ab) (R : KLOS.Neron.Spec.G.RelJacobian h c)

/-- `R.Φ` is compatible with the Abel–Jacobi maps of the model `M`. -/
def PhiLink (M : ModelAJ c π R.J) : Prop :=
  ∀ {L : Type u} [Field L] (ψ : Ab →+* L) (hψ : EssFT ψ) (x : degZero c π)
    (hx : pullbackPicardHom (baseFibreι c π ψ) (x : T.picardGroup) ∈
      picDegZero (baseFibreπ c π ψ)),
    PtsAt.ofSection R.J ψ (R.Φ (Multiplicative.ofAdd x)) =
      M.aj ψ hψ (Multiplicative.ofAdd ⟨_, hx⟩)

/-- Pullbacks from `Pic U` have degree `0` on every rational fibre. -/
theorem pullback_mem_degZero (y0 : U.picardGroup) :
    pullbackPicardHom π y0 ∈ degZero c π := by
  simp only [degZero, AddSubgroup.mem_iInf]
  intro φ
  have : pullbackPicardHom (fibreι π (c.pt φ).1) (pullbackPicardHom π y0) = 0 := by
    rw [← pullbackPicardHom_comp_apply]
    have e : fibreι π (c.pt φ).1 ≫ π = pullback.snd π (c.pt φ).1 ≫ (c.pt φ).1 :=
      pullback.condition
    rw [e]
    exact pullback_pic_spec_zero _ _ _
  exact AddSubgroup.mem_comap.2 (this ▸ AddSubgroup.zero_mem _)

theorem Φ_pullback_eq_one (M : ModelAJ c π R.J) (hlink : PhiLink h c R M) (y0 : U.picardGroup) :
    R.Φ (Multiplicative.ofAdd ⟨pullbackPicardHom π y0, pullback_mem_degZero c y0⟩) = 1 := by
  apply ofSection_injective_fractionRing R.J
  rw [map_one]
  set ψK := algebraMap Ab (FractionRing Ab)
  have hz : pullbackPicardHom (baseFibreι c π ψK) (pullbackPicardHom π y0) = 0 := by
    rw [← pullbackPicardHom_comp_apply]
    have e : baseFibreι c π ψK ≫ π = baseFibreπ c π ψK ≫
        (Spec.map (CommRingCat.ofHom ψK) ≫ c.ι) := pullback.condition
    rw [e]
    exact pullback_pic_spec_zero _ _ _
  have hx : pullbackPicardHom (baseFibreι c π ψK) (pullbackPicardHom π y0) ∈
      picDegZero (baseFibreπ c π ψK) := hz ▸ AddSubgroup.zero_mem _
  rw [hlink ψK (essFT_algebraMap_fractionRing _) ⟨_, pullback_mem_degZero c y0⟩ hx]
  have : (⟨_, hx⟩ : picDegZero (baseFibreπ c π ψK)) = 0 := Subtype.ext hz
  rw [this]
  exact map_one _

end Main

section Build

variable (h : GSetting k Cb U T cb j π) {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
  (c : Chart (j ≫ cb) Ab) (R : KLOS.Neron.Spec.G.RelJacobian h c)

/-- `degZero` transported to `Pic(T_k)`. -/
def P0K : AddSubgroup (baseChangeK (j ≫ cb) π k).picardGroup :=
  (degZero c π).map (picEquivK (j ≫ cb) π).toAddMonoidHom

/-- `degZero ≃ P0K`. -/
def P0eqK : degZero c π ≃+ P0K c (π := π) :=
  AddEquiv.addSubgroupMap (picEquivK (j ≫ cb) π) (degZero c π)

theorem mem_P0K_iff (x : (baseChangeK (j ≫ cb) π k).picardGroup) :
    x ∈ P0K c (π := π) ↔ (picEquivK (j ≫ cb) π).symm x ∈ degZero c π :=
  AddSubgroup.mem_map_equiv

theorem fibreK_triv (u : RatPt (j ≫ cb)) (x0 : T.picardGroup) :
    pullbackPicardHom (fibreKι (j ≫ cb) π u.1 u.2 k) (picEquivK (j ≫ cb) π x0) = 0 ↔
      pullbackPicardHom (fibreι π u.1) x0 = 0 := by
  have e : fibreKι (j ≫ cb) π u.1 u.2 k ≫ eT0 (j ≫ cb) π =
      pullback.fst _ _ ≫ fibreι π u.1 := pullback.lift_fst _ _ _
  have : pullbackPicardHom (fibreKι (j ≫ cb) π u.1 u.2 k) (picEquivK (j ≫ cb) π x0) =
      pullbackPicardHom ((pullback.fst _ _ : fibreK π u.1 k ⟶ fibre π u.1))
        (pullbackPicardHom (fibreι π u.1) x0) := by
    show pullbackPicardHom _ (pullbackPicardHom (eT0 (j ≫ cb) π) x0) = _
    rw [← pullbackPicardHom_comp_apply, e, pullbackPicardHom_comp_apply]
  rw [this]
  exact ⟨pullbackPicardHom_eq_zero_of_isIso _ _, fun h0 => by rw [h0, map_zero]⟩

theorem baseChangeπ_eU0 : baseChangeπ (j ≫ cb) π k ≫ eU0 (j ≫ cb) = eT0 (j ≫ cb) π ≫ π :=
  by simp [baseChangeπ]

/-- The map `Φ` of `D`: `R.Φ` transported to `Pic(T_k)` and followed by `J(Ab) → J(k ⊗ Ab)`. -/
def ΦK : Multiplicative (P0K c (π := π)) →* Sec (k := k) Ab R.J k :=
  (PtsAt.ofSection R.J (inclA (k := k) Ab k)).comp
    (R.Φ.comp (AddEquiv.toMultiplicative (P0eqK c (π := π)).symm).toMonoidHom)

theorem ΦK_apply (x : P0K c (π := π)) :
    ΦK h c R (Multiplicative.ofAdd x) =
      PtsAt.ofSection R.J (inclA (k := k) Ab k)
        (R.Φ (Multiplicative.ofAdd ((P0eqK c (π := π)).symm x))) := rfl

theorem coe_P0eqK_symm (x : P0K c (π := π)) :
    (((P0eqK c (π := π)).symm x : degZero c π) : T.picardGroup) =
      (picEquivK (j ≫ cb) π).symm (x : (baseChangeK (j ≫ cb) π k).picardGroup) := by
  apply (picEquivK (j ≫ cb) π).injective
  rw [AddEquiv.apply_symm_apply]
  exact congrArg Subtype.val ((P0eqK c (π := π)).apply_symm_apply x)

include h in
/-- `mem_of_trivial` for `relJacobianK_of_relJacobian`. -/
theorem relJacobianK_mem_of_trivial (φ : Ab →ₐ[k] k)
    (x : (baseChangeK (j ≫ cb) π k).picardGroup)
    (hx : pullbackPicardHom (fibreKι (j ≫ cb) π (c.pt φ).1 (c.pt φ).2 k) x = 0) :
    x ∈ P0K c (π := π) := by
  rw [mem_P0K_iff]
  apply mem_degZero_of_trivial_aux h c φ
  have hx' : pullbackPicardHom (fibreKι (j ≫ cb) π (c.pt φ).1 (c.pt φ).2 k)
      (picEquivK (j ≫ cb) π ((picEquivK (j ≫ cb) π).symm x)) = 0 := by
    rw [AddEquiv.apply_symm_apply]; exact hx
  exact (fibreK_triv (c.pt φ) _).1 hx'

/-- `vanishes` for `relJacobianK_of_relJacobian`. -/
theorem relJacobianK_vanishes (φ : Ab →ₐ[k] k) (x : P0K c (π := π))
    (hx : pullbackPicardHom (fibreKι (j ≫ cb) π (c.pt φ).1 (c.pt φ).2 k) (x : _) = 0) :
    Sp Ab R.J k ((Algebra.ofId k k).comp φ) (ΦK h c R (Multiplicative.ofAdd x)) = 1 := by
  have hx0 : pullbackPicardHom (fibreι π (c.pt φ).1)
      (((P0eqK c (π := π)).symm x : degZero c π) : T.picardGroup) = 0 := by
    rw [coe_P0eqK_symm]
    apply (fibreK_triv (c.pt φ) _).1
    rw [AddEquiv.apply_symm_apply]; exact hx
  have key := R.vanishes φ _ hx0
  unfold VanishesAt at key
  rw [ΦK_apply]
  show PtsAt.map R.J _ _ (PtsAt.ofSection R.J _ _) = 1
  rw [PtsAt.map_ofSection]
  have e : ((Algebra.ofId k k).comp φ).toRingHom = φ.toRingHom := by ext; rfl
  rw [e]; exact key

/-- `ker_pullback` for `relJacobianK_of_relJacobian`. -/
theorem relJacobianK_ker_pullback (x : P0K c (π := π))
    (hx : ΦK h c R (Multiplicative.ofAdd x) = 1) :
    ∃ (M : ℕ) (_ : 0 < M) (y : (baseChangeU (j ≫ cb) k).picardGroup),
      pullbackPicardHom (baseChangeπ (j ≫ cb) π k) y = M • (x : _) := by
  have h1 : R.Φ (Multiplicative.ofAdd ((P0eqK c (π := π)).symm x)) = 1 := by
    apply ofSection_inclA_injective (k := k) R.J
    rw [map_one]
    exact (ΦK_apply h c R x).symm.trans hx
  have hgen := R.ker_generic _ h1
  haveI := h.isIntegral_T
  haveI := h.isIntegral_U
  haveI := h.isLocallyNoetherian_U
  haveI := h.isLocallyNoetherian_T
  haveI := h.compactSpace_T
  haveI : IsNoetherian T := {}
  obtain ⟨M0, hM0, y, hy⟩ := h.exists_pullback_of_ker _ hgen
  refine ⟨M0, hM0, pullbackPicardHom (eU0 (j ≫ cb)) y, ?_⟩
  rw [← pullbackPicardHom_comp_apply, baseChangeπ_eU0, pullbackPicardHom_comp_apply, hy,
    map_nsmul]
  congr 1
  show picEquivK (j ≫ cb) π _ = _
  rw [coe_P0eqK_symm, AddEquiv.apply_symm_apply]

theorem pullbackPicardHom_of_comp_iso {X Y Z W : Scheme.{u}} (a : X ⟶ Y) (e : X ⟶ Z) (p : Z ⟶ W)
    (u : Y ⟶ W) [IsIso u] (hcomm : a ≫ u = e ≫ p) (y : Y.picardGroup) :
    pullbackPicardHom a y = pullbackPicardHom e (pullbackPicardHom p (pullbackPicardHom (inv u) y)) := by
  have ha : a = e ≫ p ≫ inv u := by
    rw [← Category.assoc, ← hcomm, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [ha, pullbackPicardHom_comp_apply, pullbackPicardHom_comp_apply]

/-- Pullback to `T_k` of a class from `U_k` is the transport of a pullback from `U`. -/
theorem baseChangeπ_pullback_eq (y' : (baseChangeU (j ≫ cb) k).picardGroup) :
    pullbackPicardHom (baseChangeπ (j ≫ cb) π k) y' =
      picEquivK (j ≫ cb) π (pullbackPicardHom π (pullbackPicardHom (inv (eU0 (j ≫ cb))) y')) :=
  pullbackPicardHom_of_comp_iso _ _ _ _ (baseChangeπ_eU0 (cb := cb) (j := j) (π := π)) y'

theorem baseChangeπ_pullback_mem (y' : (baseChangeU (j ≫ cb) k).picardGroup) :
    pullbackPicardHom (baseChangeπ (j ≫ cb) π k) y' ∈ P0K c (π := π) := by
  rw [baseChangeπ_pullback_eq]
  exact AddSubgroup.mem_map_of_mem _
    (pullback_mem_degZero c (pullbackPicardHom (inv (eU0 (j ≫ cb))) y'))

theorem P0eqK_symm_pullback (y' : (baseChangeU (j ≫ cb) k).picardGroup) :
    (P0eqK c (π := π)).symm ⟨_, baseChangeπ_pullback_mem c y'⟩ =
      ⟨pullbackPicardHom π (pullbackPicardHom (inv (eU0 (j ≫ cb))) y'),
        pullback_mem_degZero c _⟩ := by
  apply (P0eqK c (π := π)).injective
  apply Subtype.ext
  rw [AddEquiv.apply_symm_apply]
  exact baseChangeπ_pullback_eq y'

/-- `pullback_mem` for `relJacobianK_of_relJacobian`. -/
theorem relJacobianK_pullback_mem (M : ModelAJ c π R.J) (hlink : PhiLink h c R M)
    (y' : (baseChangeU (j ≫ cb) k).picardGroup) :
    ∃ hx : pullbackPicardHom (baseChangeπ (j ≫ cb) π k) y' ∈ P0K c (π := π),
      ΦK h c R (Multiplicative.ofAdd ⟨_, hx⟩) = 1 := by
  refine ⟨baseChangeπ_pullback_mem c y', ?_⟩
  rw [ΦK_apply, P0eqK_symm_pullback, Φ_pullback_eq_one h c R M hlink, map_one]

/-- **`RelJacobianK` at `K = k`** from the relative Jacobian `R` with `Φ` compatible with the model
`M` of Abel–Jacobi maps.  Needs `Ab` to carry the base-change instances
(`IsIntegral T`, … from `h`). -/
def relJacobianK_of_relJacobian (M : ModelAJ c π R.J) (hlink : PhiLink h c R M) :
    RelJacobianK h c R.J k where
  P0 := P0K c
  mem_of_trivial := relJacobianK_mem_of_trivial h c
  Φ := ΦK h c R
  vanishes := relJacobianK_vanishes h c R
  ker_pullback := relJacobianK_ker_pullback h c R
  pullback_mem := relJacobianK_pullback_mem h c R M hlink

end Build

end KLOS.Descent.G

end
