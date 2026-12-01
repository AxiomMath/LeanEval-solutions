module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB2

set_option maxSynthPendingDepth 3

/-!
# Dimension of `L ⊗_k k[X]_f`
-/

@[expose] public noncomputable section

open CategoryTheory Polynomial TensorProduct AlgebraicGeometry

universe u

namespace KLOS.Descent.WE2

variable {k : Type u} [Field k] {f : k[X]}

theorem ringKrullDim_tensor_away_le (hf : f ≠ 0) (L : Type u) [Field L] [Algebra k L] :
    ringKrullDim (L ⊗[k] Localization.Away f) ≤ 1 := by
  letI : Algebra (L ⊗[k] k[X]) (L ⊗[k] Localization.Away f) :=
    (Algebra.TensorProduct.map (AlgHom.id k L)
      (IsScalarTower.toAlgHom k k[X] (Localization.Away f))).toAlgebra
  haveI : IsScalarTower L (L ⊗[k] k[X]) (L ⊗[k] Localization.Away f) :=
    .of_algebraMap_eq <| by intro; simp [RingHom.algebraMap_toAlgebra]
  haveI : IsLocalization (Submonoid.map Algebra.TensorProduct.includeRight
      (Submonoid.powers f) : Submonoid (L ⊗[k] k[X])) (L ⊗[k] Localization.Away f) :=
    IsLocalization.tensorProduct_tensorProduct_right k L (Submonoid.powers f)
      (Localization.Away f) (by ext x; simp [RingHom.algebraMap_toAlgebra]; rfl)
  let e : L[X] ≃+* L ⊗[k] k[X] := (polyEquivTensor k L).toRingEquiv
  haveI : IsDomain (L ⊗[k] k[X]) := e.symm.toMulEquiv.isDomain
  haveI : IsPrincipalIdealRing (L ⊗[k] k[X]) :=
    IsPrincipalIdealRing.of_surjective e.toRingHom e.surjective
  haveI : Ring.DimensionLEOne (L ⊗[k] k[X]) := inferInstance
  haveI : Ring.DimensionLEOne (L ⊗[k] Localization.Away f) := by
    refine Ring.DimensionLEOne.localization _ (M := Submonoid.map
      (Algebra.TensorProduct.includeRight : k[X] →ₐ[k] L ⊗[k] k[X]) (Submonoid.powers f)) ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    refine mem_nonZeroDivisors_of_ne_zero fun h => ?_
    have hinj := Algebra.TensorProduct.includeRight_injective (R := k) (A := L) (B := k[X])
      (algebraMap k L).injective
    simp only [map_pow] at h
    exact (pow_ne_zero n (fun h' => hf (hinj (h'.trans (map_zero _).symm)))) h
  exact (Ring.krullDimLE_iff (R := L ⊗[k] Localization.Away f) (n := 1)).mp Ring.DimensionLEOne.instKrullDimLEOfNatNat


theorem ringKrullDim_testRing_frac_le (hf : f ≠ 0) (K : Type u) [Field K] [Algebra k K]
    (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] :
    ringKrullDim ((K ⊗[k] Localization.Away f) ⊗[K] L) ≤ 1 := by
  let e : (K ⊗[k] Localization.Away f) ⊗[K] L ≃ₐ[K] L ⊗[k] Localization.Away f :=
    (Algebra.TensorProduct.comm K (K ⊗[k] Localization.Away f) L).trans
      (Algebra.TensorProduct.cancelBaseChange k K K L (Localization.Away f))
  rw [ringKrullDim_eq_of_ringEquiv e.toRingEquiv]
  exact ringKrullDim_tensor_away_le hf L


theorem exists_mem_of_height (hf : f ≠ 0) (K : Type u) [Field K] [Algebra k K]
    (Rr : Type u) [CommRing Rr] [IsDomain Rr] [Algebra K Rr]
    (I : Ideal (testRing (f := f) K Rr))
    (hI : ∀ Q : Ideal (testRing (f := f) K Rr), Q.IsPrime → I ≤ Q → 2 ≤ Q.height) :
    ∃ r : Rr, r ≠ 0 ∧ (Algebra.TensorProduct.includeRight r : testRing (f := f) K Rr) ∈ I := by
  classical
  by_contra hcon
  push Not at hcon
  let L := FractionRing Rr
  letI : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
  haveI : IsScalarTower k K L := .of_algebraMap_eq fun _ => rfl
  let M : Submonoid (testRing (f := f) K Rr) := Submonoid.map
    (Algebra.TensorProduct.includeRight : Rr →ₐ[K] testRing (f := f) K Rr) (nonZeroDivisors Rr)
  letI : Algebra (testRing (f := f) K Rr) ((K ⊗[k] Localization.Away f) ⊗[K] L) :=
    (Algebra.TensorProduct.map (AlgHom.id K _) (IsScalarTower.toAlgHom K Rr L)).toAlgebra
  haveI : IsScalarTower (K ⊗[k] Localization.Away f) (testRing (f := f) K Rr)
      ((K ⊗[k] Localization.Away f) ⊗[K] L) :=
    .of_algebraMap_eq <| by intro; simp [RingHom.algebraMap_toAlgebra]
  haveI : IsLocalization M ((K ⊗[k] Localization.Away f) ⊗[K] L) :=
    IsLocalization.tensorProduct_tensorProduct_right K (K ⊗[k] Localization.Away f)
      (nonZeroDivisors Rr) L (by ext; simp [RingHom.algebraMap_toAlgebra])
  set D := (K ⊗[k] Localization.Away f) ⊗[K] L
  have hJ : I.map (algebraMap (testRing (f := f) K Rr) D) ≠ ⊤ := by
    intro htop
    have h1 : (1 : D) ∈ I.map (algebraMap (testRing (f := f) K Rr) D) := by rw [htop]; trivial
    obtain ⟨⟨x, m⟩, hxm⟩ := (IsLocalization.mem_map_algebraMap_iff M D).mp h1
    rw [one_mul] at hxm
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M D).mp hxm
    have hcm : (c : testRing (f := f) K Rr) * m ∈ I := by
      rw [hc]; exact I.mul_mem_left _ x.2
    obtain ⟨r, hr, hrr⟩ := Submonoid.mem_map.mp (c * m).2
    refine hcon r (nonZeroDivisors.ne_zero hr) ?_
    rw [hrr]; exact hcm
  obtain ⟨Q', hQ'max, hQ'⟩ := Ideal.exists_le_maximal _ hJ
  have hle : I ≤ Q'.comap (algebraMap (testRing (f := f) K Rr) D) :=
    Ideal.map_le_iff_le_comap.mp hQ'
  have h2 := hI _ inferInstance hle
  have h3 : (Q'.comap (algebraMap (testRing (f := f) K Rr) D)).height = Q'.height :=
    IsLocalization.height_comap M (J := Q')
  rw [h3] at h2
  have h4 := (Ideal.height_le_ringKrullDim_of_ne_top hQ'max.ne_top).trans
    (ringKrullDim_testRing_frac_le hf K L)
  have h5 : ((2 : ℕ∞) : WithBot ℕ∞) ≤ 1 := (WithBot.coe_le_coe.mpr h2).trans h4
  exact absurd h5 (by decide)


theorem stalk_dim_eq_height (R : CommRingCat.{u}) (x : PrimeSpectrum R) :
    ringKrullDim ((Spec R).presheaf.stalk x) = (x.asIdeal.height : WithBot ℕ∞) := by
  rw [ringKrullDim_eq_of_ringEquiv (Spec.stalkIso R x).commRingCatIsoToRingEquiv]
  exact IsLocalization.AtPrime.ringKrullDim_eq_height x.asIdeal (Localization.AtPrime x.asIdeal)

theorem exists_point_ne (K : Type u) [Field K] [IsAlgClosed K] (Rr : Type u) [CommRing Rr]
    [IsDomain Rr] [Algebra K Rr] [Algebra.FiniteType K Rr] (a : Rr) (ha : a ≠ 0) :
    ∃ ρ : Rr →ₐ[K] K, ρ a ≠ 0 := by
  haveI : IsDomain (Localization.Away a) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ha)
  haveI : Algebra.FiniteType K (Localization.Away a) := inferInstance
  obtain ⟨φ⟩ := exists_algHom_of_finiteType K (Localization.Away a)
  refine ⟨φ.comp (IsScalarTower.toAlgHom K Rr (Localization.Away a)), ?_⟩
  have : IsUnit (algebraMap Rr (Localization.Away a) a) := IsLocalization.Away.algebraMap_isUnit a
  simpa using (this.map φ).ne_zero


theorem finiteType_tensor (K B R : Type u) [Field K] [CommRing B] [CommRing R] [Algebra K B]
    [Algebra K R] [Algebra.FiniteType K B] [Algebra.FiniteType K R] :
    Algebra.FiniteType K (B ⊗[K] R) :=
  Algebra.FiniteType.trans (S := B) inferInstance (Algebra.FiniteType.baseChange B)

end KLOS.Descent.WE2
end
