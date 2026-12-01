module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceEval
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlueB2

set_option maxSynthPendingDepth 3

/-!
# Dimension of `L ⊗_k k[X]_f`
-/

@[expose] public noncomputable section

open KLOS.Neron.Spec.G KLOS.Descent.G
open CategoryTheory Polynomial TensorProduct AlgebraicGeometry

universe u

namespace KLOS.Descent.G.WE2

variable {k : Type u} [Field k] {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]

/-- The base ring `Ab` stays of dimension `≤ 1` after any field extension (true for a chart of a
curve; for `k[X]_f` it is a PID computation).  Kept as a class so that downstream statements take
only instance arguments; the instance for charts of `U ⊂ Cb` is proved elsewhere. -/
class DimLE1 (k : Type u) [Field k] (Ab : Type u) [CommRing Ab] [Algebra k Ab] : Prop where
  le_one : ∀ (L : Type u) [Field L] [Algebra k L], ringKrullDim (L ⊗[k] Ab) ≤ 1

theorem ringKrullDim_tensor_away_le [DimLE1 k Ab] (L : Type u) [Field L] [Algebra k L] :
    ringKrullDim (L ⊗[k] Ab) ≤ 1 := DimLE1.le_one L

theorem ringKrullDim_testRing_frac_le [DimLE1 k Ab] (K : Type u) [Field K] [Algebra k K]
    (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] :
    ringKrullDim ((K ⊗[k] Ab) ⊗[K] L) ≤ 1 := by
  let e : (K ⊗[k] Ab) ⊗[K] L ≃ₐ[K] L ⊗[k] Ab :=
    (Algebra.TensorProduct.comm K (K ⊗[k] Ab) L).trans
      (Algebra.TensorProduct.cancelBaseChange k K K L (Ab))
  rw [ringKrullDim_eq_of_ringEquiv e.toRingEquiv]
  exact ringKrullDim_tensor_away_le L


theorem exists_mem_of_height [DimLE1 k Ab] (K : Type u) [Field K] [Algebra k K]
    (Rr : Type u) [CommRing Rr] [IsDomain Rr] [Algebra K Rr]
    (I : Ideal (testRing (k := k) (Ab := Ab) K Rr))
    (hI : ∀ Q : Ideal (testRing (k := k) (Ab := Ab) K Rr), Q.IsPrime → I ≤ Q → 2 ≤ Q.height) :
    ∃ r : Rr, r ≠ 0 ∧ (Algebra.TensorProduct.includeRight r : testRing (k := k) (Ab := Ab) K Rr) ∈ I := by
  classical
  by_contra hcon
  push Not at hcon
  let L := FractionRing Rr
  letI : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
  haveI : IsScalarTower k K L := .of_algebraMap_eq fun _ => rfl
  let M : Submonoid (testRing (k := k) (Ab := Ab) K Rr) := Submonoid.map
    (Algebra.TensorProduct.includeRight : Rr →ₐ[K] testRing (k := k) (Ab := Ab) K Rr) (nonZeroDivisors Rr)
  letI : Algebra (testRing (k := k) (Ab := Ab) K Rr) ((K ⊗[k] Ab) ⊗[K] L) :=
    (Algebra.TensorProduct.map (AlgHom.id K _) (IsScalarTower.toAlgHom K Rr L)).toAlgebra
  haveI : IsScalarTower (K ⊗[k] Ab) (testRing (k := k) (Ab := Ab) K Rr)
      ((K ⊗[k] Ab) ⊗[K] L) :=
    .of_algebraMap_eq <| by intro; simp [RingHom.algebraMap_toAlgebra]
  haveI : IsLocalization M ((K ⊗[k] Ab) ⊗[K] L) :=
    IsLocalization.tensorProduct_tensorProduct_right K (K ⊗[k] Ab)
      (nonZeroDivisors Rr) L (by ext; simp [RingHom.algebraMap_toAlgebra])
  set D := (K ⊗[k] Ab) ⊗[K] L
  have hJ : I.map (algebraMap (testRing (k := k) (Ab := Ab) K Rr) D) ≠ ⊤ := by
    intro htop
    have h1 : (1 : D) ∈ I.map (algebraMap (testRing (k := k) (Ab := Ab) K Rr) D) := by rw [htop]; trivial
    obtain ⟨⟨x, m⟩, hxm⟩ := (IsLocalization.mem_map_algebraMap_iff M D).mp h1
    rw [one_mul] at hxm
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M D).mp hxm
    have hcm : (c : testRing (k := k) (Ab := Ab) K Rr) * m ∈ I := by
      rw [hc]; exact I.mul_mem_left _ x.2
    obtain ⟨r, hr, hrr⟩ := Submonoid.mem_map.mp (c * m).2
    refine hcon r (nonZeroDivisors.ne_zero hr) ?_
    rw [hrr]; exact hcm
  obtain ⟨Q', hQ'max, hQ'⟩ := Ideal.exists_le_maximal _ hJ
  have hle : I ≤ Q'.comap (algebraMap (testRing (k := k) (Ab := Ab) K Rr) D) :=
    Ideal.map_le_iff_le_comap.mp hQ'
  have h2 := hI _ inferInstance hle
  have h3 : (Q'.comap (algebraMap (testRing (k := k) (Ab := Ab) K Rr) D)).height = Q'.height :=
    IsLocalization.height_comap M (J := Q')
  rw [h3] at h2
  have h4 := (Ideal.height_le_ringKrullDim_of_ne_top hQ'max.ne_top).trans
    (ringKrullDim_testRing_frac_le K L)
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

end KLOS.Descent.G.WE2
end
