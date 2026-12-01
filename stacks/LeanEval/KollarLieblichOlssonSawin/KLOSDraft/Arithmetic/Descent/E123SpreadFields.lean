module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123Tower

set_option maxSynthPendingDepth 3

/-!
# Field theory for `spread_trace_pair`: `K' = K ⊗_F F̄` and the stages `Fb ⊗_F R₀[1/g]`

(see `blueprint/B-descent-E123glue.md`)  For `R₀` a domain with fraction field `K`, the ring
`Fb ⊗_F R₀` embeds in `K' = Frac(K ⊗_F Fb)` (which equals `K ⊗_F Fb`, a field integral over `K`), and
every finitely generated `(Fb ⊗_F R₀)`-subalgebra of `K'` lies in the image of `Fb ⊗_F R₀[1/g]`
for some `g ≠ 0`.
-/

@[expose] public noncomputable section

open TensorProduct

universe u

namespace KLOS.Descent.E123

variable {F K Fb K' : Type u} [Field F] [Field K] [Field Fb] [Field K'] [Algebra F K]
  [Algebra F Fb] [Algebra K K'] [Algebra F K'] [Algebra Fb K'] [IsScalarTower F K K']
  [IsScalarTower F Fb K']

/-- the ring map `Fb ⊗_F S → K'` for an `F`-algebra `S` with an `S`-algebra structure on `K'`. -/
def tensToK' (F Fb K' : Type u) [Field F] [Field Fb] [Field K'] [Algebra F Fb] [Algebra F K']
    [Algebra Fb K'] [IsScalarTower F Fb K'] (S : Type u) [CommRing S] [Algebra F S]
    [Algebra S K'] [IsScalarTower F S K'] : Fb ⊗[F] S →+* K' :=
  (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom F Fb K') (IsScalarTower.toAlgHom F S K')
    fun _ _ => Commute.all _ _).toRingHom

theorem tensorAlg_tmul (a : K) (b : Fb) :
    @algebraMap (K ⊗[F] Fb) K' _ _ (tensorAlg F K Fb K') (a ⊗ₜ[F] b) =
      algebraMap K K' a * algebraMap Fb K' b := by
  exact Algebra.TensorProduct.productMap_apply_tmul (IsScalarTower.toAlgHom F K K')
    (IsScalarTower.toAlgHom F Fb K') a b

section A

variable [Algebra.IsAlgebraic F Fb]

/-- `K ⊗_F Fb → K'` is injective. -/
theorem tensorAlg_injective (hK' : IsKbar F K Fb K') :
    Function.Injective (@algebraMap (K ⊗[F] Fb) K' _ _ (tensorAlg F K Fb K')) := by
  letI := tensorAlg F K Fb K'
  haveI : IsFractionRing (K ⊗[F] Fb) K' := hK'
  exact IsFractionRing.injective (K ⊗[F] Fb) K'

/-- `K ⊗_F Fb → K'` is surjective: `K ⊗_F Fb` is a domain integral over the field `K`. -/
theorem tensorAlg_surjective (hK' : IsKbar F K Fb K') :
    Function.Surjective (@algebraMap (K ⊗[F] Fb) K' _ _ (tensorAlg F K Fb K')) := by
  letI := tensorAlg F K Fb K'
  haveI : IsFractionRing (K ⊗[F] Fb) K' := hK'
  haveI : IsDomain (K ⊗[F] Fb) := (tensorAlg_injective hK').isDomain (algebraMap (K ⊗[F] Fb) K')
  haveI : Algebra.IsIntegral K (K ⊗[F] Fb) := Algebra.IsIntegral.tensorProduct F K Fb
  have hf : IsField (K ⊗[F] Fb) :=
    isField_of_isIntegral_of_isField' (R := K) (S := K ⊗[F] Fb) (Field.toIsField K)
  letI : Field (K ⊗[F] Fb) := hf.toField
  intro y
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := K ⊗[F] Fb) y
  refine ⟨a * b⁻¹, ?_⟩
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  rw [map_mul, map_inv₀, div_eq_mul_inv]

end A

section B

variable (R₀ : Type u) [CommRing R₀] [IsDomain R₀] [Algebra R₀ K] [IsFractionRing R₀ K]
  [Algebra R₀ K'] [IsScalarTower R₀ K K']

include K in
theorem algebraMap_R₀_K'_ne_zero {g : R₀} (hg : g ≠ 0) : algebraMap R₀ K' g ≠ 0 := by
  rw [IsScalarTower.algebraMap_apply R₀ K K']
  exact (map_ne_zero_iff _ (algebraMap K K').injective).2
    ((map_ne_zero_iff _ (IsFractionRing.injective R₀ K)).2 hg)

theorem exists_loc_elt (a : K) :
    ∃ g : R₀, g ≠ 0 ∧ ∀ g' : R₀, g' ≠ 0 → g ∣ g' →
      ∀ (S : Type u) [CommRing S] [Algebra R₀ S] [IsLocalization.Away g' S] [Algebra S K']
        [IsScalarTower R₀ S K'], ∃ u : S, algebraMap S K' u = algebraMap K K' a := by
  obtain ⟨r, s, hs, hrs⟩ := IsFractionRing.div_surjective (A := R₀) a
  refine ⟨s, nonZeroDivisors.ne_zero hs, ?_⟩
  intro g' hg' ⟨c, hc⟩ S _ _ _ _ _
  refine ⟨algebraMap R₀ S (r * c) * IsLocalization.Away.invSelf (S := S) g', ?_⟩
  have h1 : algebraMap R₀ K' g' * algebraMap S K' (IsLocalization.Away.invSelf (S := S) g') = 1 := by
    rw [IsScalarTower.algebraMap_apply R₀ S K' g', ← map_mul, IsLocalization.Away.mul_invSelf,
      map_one]
  have hw := eq_inv_of_mul_eq_one_right h1
  have hs0 : algebraMap R₀ K' s ≠ 0 := algebraMap_R₀_K'_ne_zero (K := K) R₀ (nonZeroDivisors.ne_zero hs)
  have hc0 : algebraMap R₀ K' c ≠ 0 :=
    algebraMap_R₀_K'_ne_zero (K := K) R₀ (fun h => hg' (by rw [hc, h, mul_zero]))
  rw [map_mul, ← IsScalarTower.algebraMap_apply R₀ S K', hw, ← hrs, map_div₀,
    ← IsScalarTower.algebraMap_apply R₀ K K', ← IsScalarTower.algebraMap_apply R₀ K K', hc,
    map_mul, map_mul]
  field_simp

end B

section C

variable (R₀ : Type u) [CommRing R₀] [IsDomain R₀] [Algebra R₀ K] [IsFractionRing R₀ K]
  [Algebra R₀ K'] [IsScalarTower R₀ K K'] [Algebra F R₀]

theorem exists_loc_tens (t : K ⊗[F] Fb) :
    ∃ g : R₀, g ≠ 0 ∧ ∀ g' : R₀, g' ≠ 0 → g ∣ g' →
      ∀ (S : Type u) [CommRing S] [Algebra R₀ S] [IsLocalization.Away g' S] [Algebra F S]
        [IsScalarTower F R₀ S] [Algebra S K'] [IsScalarTower R₀ S K'] [IsScalarTower F S K'],
        ∃ z : Fb ⊗[F] S, tensToK' F Fb K' S z =
          @algebraMap (K ⊗[F] Fb) K' _ _ (tensorAlg F K Fb K') t := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨1, one_ne_zero, fun g' _ _ S _ _ _ _ _ _ _ _ => ⟨0, by simp⟩⟩
  | tmul a b =>
    obtain ⟨g, hg, H⟩ := exists_loc_elt (K := K) (K' := K') R₀ a
    refine ⟨g, hg, fun g' hg' hd S _ _ _ _ _ _ _ _ => ?_⟩
    obtain ⟨u, hu⟩ := H g' hg' hd S
    refine ⟨b ⊗ₜ[F] u, ?_⟩
    rw [tensorAlg_tmul]; simp [tensToK', hu, mul_comm]
  | add x y hx hy =>
    obtain ⟨g₁, hg₁, H₁⟩ := hx
    obtain ⟨g₂, hg₂, H₂⟩ := hy
    refine ⟨g₁ * g₂, mul_ne_zero hg₁ hg₂, fun g' hg' hd S _ _ _ _ _ _ _ _ => ?_⟩
    obtain ⟨z₁, h₁⟩ := H₁ g' hg' (dvd_trans (dvd_mul_right _ _) hd) S
    obtain ⟨z₂, h₂⟩ := H₂ g' hg' (dvd_trans (dvd_mul_left _ _) hd) S
    exact ⟨z₁ + z₂, by rw [map_add, map_add, h₁, h₂]⟩

end C

section D

variable (R₀ : Type u) [CommRing R₀] [IsDomain R₀] [Algebra R₀ K] [IsFractionRing R₀ K]
  [Algebra R₀ K'] [IsScalarTower R₀ K K'] [Algebra F R₀]

theorem exists_loc_finset [Algebra.IsAlgebraic F Fb] (hK' : IsKbar F K Fb K') (i : Finset K') :
    ∃ g : R₀, g ≠ 0 ∧ ∀ g' : R₀, g' ≠ 0 → g ∣ g' →
      ∀ (S : Type u) [CommRing S] [Algebra R₀ S] [IsLocalization.Away g' S] [Algebra F S]
        [IsScalarTower F R₀ S] [Algebra S K'] [IsScalarTower R₀ S K'] [IsScalarTower F S K'],
        ∀ y ∈ i, ∃ z : Fb ⊗[F] S, tensToK' F Fb K' S z = y := by
  classical
  induction i using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun g' _ _ S _ _ _ _ _ _ _ _ y hy => absurd hy (by simp)⟩
  | insert y i hy ih =>
    obtain ⟨g₁, hg₁, H₁⟩ := ih
    obtain ⟨t, ht⟩ := tensorAlg_surjective hK' y
    obtain ⟨g₂, hg₂, H₂⟩ := exists_loc_tens (K := K) (K' := K') (Fb := Fb) R₀ t
    refine ⟨g₁ * g₂, mul_ne_zero hg₁ hg₂, fun g' hg' hd S _ _ _ _ _ _ _ _ w hw => ?_⟩
    rcases Finset.mem_insert.1 hw with rfl | hw
    · obtain ⟨z, hz⟩ := H₂ g' hg' (dvd_trans (dvd_mul_left _ _) hd) S
      exact ⟨z, hz.trans ht⟩
    · exact H₁ g' hg' (dvd_trans (dvd_mul_right _ _) hd) S w hw

end D

section E

variable [Algebra.IsAlgebraic F Fb]
  (R₀ : Type u) [CommRing R₀] [IsDomain R₀] [Algebra R₀ K] [IsFractionRing R₀ K]
  [Algebra R₀ K'] [IsScalarTower R₀ K K'] [Algebra F R₀] [IsScalarTower F R₀ K]

theorem tensToK'_injective (hK' : IsKbar F K Fb K') (g : R₀) (hg : g ≠ 0)
    (S : Type u) [CommRing S] [Algebra R₀ S] [IsLocalization.Away g S] [Algebra F S]
    [IsScalarTower F R₀ S] [Algebra S K'] [IsScalarTower R₀ S K'] [IsScalarTower F S K'] :
    Function.Injective (tensToK' F Fb K' S) := by
  have hgK : IsUnit (algebraMap R₀ K g) :=
    isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective R₀ K)).2 hg)
  let ψ0 : S →+* K := IsLocalization.Away.lift g hgK
  have hψ0 : ψ0.comp (algebraMap R₀ S) = algebraMap R₀ K := IsLocalization.Away.lift_comp g hgK
  let ψ : S →ₐ[F] K :=
    { ψ0 with
      commutes' := fun c => by
        change ψ0 (algebraMap F S c) = algebraMap F K c
        rw [IsScalarTower.algebraMap_apply F R₀ S, ← RingHom.comp_apply, hψ0,
          ← IsScalarTower.algebraMap_apply F R₀ K] }
  have hψinj : Function.Injective ψ := by
    refine (injective_iff_map_eq_zero ψ).2 fun u hu => ?_
    obtain ⟨⟨r, m⟩, hr⟩ := IsLocalization.surj (Submonoid.powers g) u
    have h1 : ψ0 u * ψ0 (algebraMap R₀ S m) = ψ0 (algebraMap R₀ S r) := by rw [← map_mul, hr]
    have hu' : ψ0 u = 0 := hu
    rw [hu', zero_mul, ← RingHom.comp_apply ψ0, hψ0] at h1
    have : r = 0 := (IsFractionRing.injective R₀ K) (by rw [map_zero]; exact h1.symm)
    rw [this, map_zero] at hr
    exact (IsUnit.mul_left_eq_zero (IsLocalization.map_units S m)).1 hr
  have hcomp : ∀ u : S, algebraMap K K' (ψ u) = algebraMap S K' u := by
    have : (algebraMap K K').comp ψ0 = algebraMap S K' :=
      IsLocalization.ringHom_ext (Submonoid.powers g) (by
        ext r
        change algebraMap K K' (ψ0 (algebraMap R₀ S r)) = algebraMap S K' (algebraMap R₀ S r)
        rw [← RingHom.comp_apply ψ0, hψ0, ← IsScalarTower.algebraMap_apply R₀ K K',
          ← IsScalarTower.algebraMap_apply R₀ S K'])
    intro u
    exact RingHom.congr_fun this u
  let Φ : Fb ⊗[F] S →ₐ[F] Fb ⊗[F] K := Algebra.TensorProduct.map (AlgHom.id F Fb) ψ
  have hΦ : Function.Injective Φ := by
    have key : Φ.toLinearMap = LinearMap.lTensor Fb ψ.toLinearMap := by
      apply TensorProduct.ext'
      intro x y
      simp [Φ]
    have : Function.Injective (LinearMap.lTensor Fb ψ.toLinearMap) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ hψinj
    rw [← key] at this
    exact this
  have key : ∀ z, tensToK' F Fb K' S z =
      @algebraMap (K ⊗[F] Fb) K' _ _ (tensorAlg F K Fb K')
        (Algebra.TensorProduct.comm F Fb K (Φ z)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b u =>
      simp only [Φ, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.comm_tmul,
        AlgHom.id_apply, tensorAlg_tmul, hcomp, tensToK', AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, Algebra.TensorProduct.lift_tmul, IsScalarTower.coe_toAlgHom']
      rw [mul_comm]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  intro a b hab
  rw [key, key] at hab
  exact hΦ ((Algebra.TensorProduct.comm F Fb K).injective (tensorAlg_injective hK' hab))

end E

/-- **Field theory.**  Let `K' = Frac(K ⊗_F Fb)`, `R₀` a domain with `Frac R₀ = K`, and give `K'` the
`Fb ⊗_F R₀`-algebra structure with `b ⊗ r ↦ b · r`.  For every finite `i ⊆ K'` there is `g ≠ 0` in
`R₀` such that for every localization `S = R₀[1/g]` the subalgebra `(Fb ⊗_F R₀)[i] ⊆ K'` maps into
`Fb ⊗_F S` (compatibly with the maps from `Fb ⊗_F R₀` and with the maps to `K'`). -/
theorem exists_stage_localization [Algebra.IsAlgebraic F Fb] (hK' : IsKbar F K Fb K') (R₀ : Type u) [CommRing R₀] [IsDomain R₀]
    [Algebra F R₀] [Algebra R₀ K] [IsScalarTower F R₀ K] [IsFractionRing R₀ K]
    [Algebra R₀ K'] [IsScalarTower R₀ K K'] [IsScalarTower F R₀ K']
    [Algebra (Fb ⊗[F] R₀) K'] (hΛ : algebraMap (Fb ⊗[F] R₀) K' = tensToK' F Fb K' R₀)
    (i : Finset K') :
    ∃ g : R₀, g ≠ 0 ∧ ∀ (S : Type u) [CommRing S] [Algebra R₀ S] [IsLocalization.Away g S]
      [Algebra F S] [IsScalarTower F R₀ S] [Algebra S K'] [IsScalarTower R₀ S K']
      [IsScalarTower F S K'],
      ∃ κ : Algebra.adjoin (Fb ⊗[F] R₀) (i : Set K') →+* Fb ⊗[F] S,
        κ.comp (algebraMap (Fb ⊗[F] R₀) (Algebra.adjoin (Fb ⊗[F] R₀) (i : Set K'))) =
          (Algebra.TensorProduct.map (AlgHom.id F Fb) (IsScalarTower.toAlgHom F R₀ S)).toRingHom ∧
        (tensToK' F Fb K' S).comp κ = (Algebra.adjoin (Fb ⊗[F] R₀) (i : Set K')).val.toRingHom := by
  obtain ⟨g, hg, H⟩ := exists_loc_finset (K := K) (K' := K') (Fb := Fb) R₀ hK' i
  refine ⟨g, hg, fun S _ _ _ _ _ _ _ _ => ?_⟩
  have hz := H g hg dvd_rfl S
  have hinj := tensToK'_injective R₀ hK' g hg S
  set ϖ := tensToK' F Fb K' S with hϖ
  have hmap : ∀ r : Fb ⊗[F] R₀, ϖ (Algebra.TensorProduct.map (AlgHom.id F Fb)
      (IsScalarTower.toAlgHom F R₀ S) r) = algebraMap (Fb ⊗[F] R₀) K' r := by
    intro r
    rw [hΛ]
    induction r using TensorProduct.induction_on with
    | zero => simp
    | tmul b r0 =>
      simp [hϖ, tensToK', ← IsScalarTower.algebraMap_apply R₀ S K']
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  let T : Subalgebra (Fb ⊗[F] R₀) K' :=
    { ϖ.range.toSubsemiring with algebraMap_mem' := fun r => ⟨_, hmap r⟩ }
  have hle : Algebra.adjoin (Fb ⊗[F] R₀) (i : Set K') ≤ T :=
    Algebra.adjoin_le fun y hy => hz y hy
  have hmem : ∀ x : Algebra.adjoin (Fb ⊗[F] R₀) (i : Set K'), (x : K') ∈ ϖ.range :=
    fun x => hle x.2
  let e := RingEquiv.ofBijective ϖ.rangeRestrict
    ⟨fun a b h => hinj (congrArg Subtype.val h), ϖ.rangeRestrict_surjective⟩
  let incl : Algebra.adjoin (Fb ⊗[F] R₀) (i : Set K') →+* ϖ.range :=
    RingHom.codRestrict (Algebra.adjoin (Fb ⊗[F] R₀) (i : Set K')).val.toRingHom ϖ.range hmem
  have hκ : ∀ x, ϖ (e.symm.toRingHom (incl x)) = (x : K') := by
    intro x
    have := e.apply_symm_apply (incl x)
    have h2 : ϖ (e.symm (incl x)) = ((incl x : ϖ.range) : K') := by
      exact congrArg Subtype.val this
    exact h2
  refine ⟨e.symm.toRingHom.comp incl, ?_, ?_⟩
  · apply RingHom.ext; intro r
    apply hinj
    exact (hκ _).trans (hmap r).symm
  · apply RingHom.ext; intro x
    exact hκ x

end KLOS.Descent.E123

end
