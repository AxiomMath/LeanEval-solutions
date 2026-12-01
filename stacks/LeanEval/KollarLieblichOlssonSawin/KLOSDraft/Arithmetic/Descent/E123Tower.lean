module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.Defs

set_option maxSynthPendingDepth 3

/-!
# The tower `F ⊂ K`, `F̄`, `K' = Frac(K ⊗_F F̄)` (see `blueprint/B-LNT-E123.md`)
-/

@[expose] public noncomputable section

open TensorProduct

universe u

namespace KLOS.Descent.E123

section Tower

variable (F K Fb K' : Type u) [Field F] [Field K] [Field Fb] [Field K'] [Algebra F K] [Algebra F Fb]
  [Algebra K K'] [Algebra F K'] [Algebra Fb K'] [IsScalarTower F K K'] [IsScalarTower F Fb K']

/-- the `K ⊗_F F̄`-algebra structure on `K'`. -/
def tensorAlg : Algebra (K ⊗[F] Fb) K' :=
  (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom F K K')
    (IsScalarTower.toAlgHom F Fb K')).toRingHom.toAlgebra

/-- `K'` is the fraction field of `K ⊗_F F̄` (a domain when `K/F` is regular). -/
def IsKbar : Prop := @IsFractionRing (K ⊗[F] Fb) _ K' _ (tensorAlg F K Fb K')

end Tower

section Domain

open Polynomial

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

-- Adapted from StacksDraft/RingTheory/GeometricallyIrreducible/Tower.lean (AxiomMath/stacks-project)
theorem exists_monic_map_eq_of_monic_of_dvd_map (h : algebraicClosure k K = ⊥) {p : k[X]}
    (hp : p.Monic) {q : K[X]} (hq : q.Monic) (hdvd : q ∣ p.map (algebraMap k K)) :
    ∃ q₀ : k[X], q₀.Monic ∧ q₀.map (algebraMap k K) = q := by
  have hlifts : q ∈ lifts (algebraMap k K) := (lifts_iff_coeff_lifts q).mpr fun n =>
    IntermediateField.mem_bot.mp (h ▸ mem_algebraicClosure_iff.mpr
      (Polynomial.isIntegral_coeff_of_dvd p q hp hq hdvd n).isAlgebraic)
  obtain ⟨q₀, hmap, -, hmonic⟩ := lifts_and_degree_eq_and_monic hlifts hq
  exact ⟨q₀, hmonic, hmap⟩

theorem irreducible_map_of_algebraicClosure_eq_bot (h : algebraicClosure k K = ⊥)
    {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) :
    Irreducible (p.map (algebraMap k K)) := by
  have hinj := Polynomial.map_injective (algebraMap k K) (algebraMap k K).injective
  rw [Polynomial.irreducible_of_monic (hp.map _)
    fun h1 => hirr.ne_one (hinj (by rw [h1, Polynomial.map_one]))]
  intro a b ha hb hab
  obtain ⟨A, hA, hAa⟩ := exists_monic_map_eq_of_monic_of_dvd_map h hp ha (Dvd.intro _ hab)
  obtain ⟨B, hB, hBb⟩ := exists_monic_map_eq_of_monic_of_dvd_map h hp hb (Dvd.intro_left _ hab)
  have hABp : A * B = p := hinj (by rw [Polynomial.map_mul, hAa, hBb, hab])
  exact ((Polynomial.irreducible_of_monic hp hirr.ne_one).mp hirr A B hA hB hABp).imp
    (fun h1 => by rw [← hAa, h1, Polynomial.map_one])
    (fun h1 => by rw [← hBb, h1, Polynomial.map_one])

theorem isDomain_tensorProduct_of_irreducible_map {k' : Type u} [Field k'] [Algebra k k']
    {α : k'} (hα : Algebra.adjoin k {α} = ⊤)
    (hirr : Irreducible ((minpoly k α).map (algebraMap k K))) : IsDomain (K ⊗[k] k') := by
  have : Fact (Irreducible ((minpoly k α).map (algebraMap k K))) := ⟨hirr⟩
  have haeval : aeval ((1 : K) ⊗ₜ[k] α) ((minpoly k α).map (algebraMap k K)) = 0 := by
    rw [aeval_map_algebraMap K, ← Algebra.TensorProduct.includeRight_apply, aeval_algHom_apply,
      minpoly.aeval, map_zero]
  set ψ := AdjoinRoot.liftAlgHom ((minpoly k α).map (algebraMap k K))
    (Algebra.ofId K (K ⊗[k] k')) (1 ⊗ₜ[k] α) (by simpa [aeval_def] using haeval) with hψ
  have hgen : Algebra.adjoin K {(1 : K) ⊗ₜ[k] α} = ⊤ := by
    simpa using Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := K) {α} hα
  have hsurj : Function.Surjective ψ := (AlgHom.range_eq_top ψ).mp <| top_le_iff.mp <| hgen ▸
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr ⟨AdjoinRoot.root _, by simp [hψ]⟩)
  have e : AdjoinRoot ((minpoly k α).map (algebraMap k K)) ≃ₐ[K] K ⊗[k] k' :=
    AlgEquiv.ofBijective ψ ⟨ψ.toRingHom.injective, hsurj⟩
  exact e.symm.toRingEquiv.injective.isDomain

theorem isDomain_tensor_finite [CharZero k] (h : algebraicClosure k K = ⊥) (L : Type u) [Field L]
    [Algebra k L] [FiniteDimensional k L] : IsDomain (K ⊗[k] L) := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element k L
  have hint : IsIntegral k α := IsIntegral.of_finite k α
  exact isDomain_tensorProduct_of_irreducible_map
    (by rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hα,
      IntermediateField.top_toSubalgebra])
    (irreducible_map_of_algebraicClosure_eq_bot h (minpoly.monic hint) (minpoly.irreducible hint))

theorem isDomain_tensor_alg [CharZero k] (h : algebraicClosure k K = ⊥) (Fb : Type u) [Field Fb]
    [Algebra k Fb] [Algebra.IsAlgebraic k Fb] : IsDomain (K ⊗[k] Fb) := by
  let φ : (L : IntermediateField k Fb) → (K ⊗[k] L →ₐ[K] K ⊗[k] Fb) :=
    fun L => Algebra.TensorProduct.map (AlgHom.id K K) L.val
  have hinj : ∀ L : IntermediateField k Fb, Function.Injective (φ L) := by
    intro L
    have key : (φ L).toLinearMap = LinearMap.lTensor K (L.val.toLinearMap) := by
      apply TensorProduct.ext'
      intro x y
      simp [φ]
    have : Function.Injective (LinearMap.lTensor K (L.val.toLinearMap)) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ L.val.injective
    rw [← key] at this
    exact this
  have hmono : ∀ L₁ L₂ : IntermediateField k Fb, L₁ ≤ L₂ → (φ L₁).range ≤ (φ L₂).range := by
    intro L₁ L₂ hL
    have hfac : φ L₁ = (φ L₂).comp
        (Algebra.TensorProduct.map (AlgHom.id K K) (IntermediateField.inclusion hL)) := by
      apply Algebra.TensorProduct.ext
      · ext
      · ext x; simp [φ]
    rw [hfac, AlgHom.range_comp]
    rintro x ⟨y, -, rfl⟩
    exact ⟨_, rfl⟩
  have hcov : ∀ x : K ⊗[k] Fb, ∃ L : IntermediateField k Fb,
      FiniteDimensional k L ∧ x ∈ (φ L).range := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨⊥, inferInstance, Subalgebra.zero_mem _⟩
    | tmul a s =>
      have hs : IsIntegral k s := Algebra.IsIntegral.isIntegral s
      refine ⟨IntermediateField.adjoin k {s}, IntermediateField.adjoin.finiteDimensional hs, ?_⟩
      exact ⟨a ⊗ₜ[k] ⟨s, IntermediateField.subset_adjoin k {s} (Set.mem_singleton s)⟩, by simp [φ]⟩
    | add a b ha hb =>
      obtain ⟨L₁, hL₁, haL₁⟩ := ha
      obtain ⟨L₂, hL₂, hbL₂⟩ := hb
      refine ⟨L₁ ⊔ L₂, IntermediateField.finiteDimensional_sup L₁ L₂, ?_⟩
      exact Subalgebra.add_mem _ (hmono L₁ (L₁ ⊔ L₂) le_sup_left haL₁)
        (hmono L₂ (L₁ ⊔ L₂) le_sup_right hbL₂)
  haveI : Nontrivial (K ⊗[k] Fb) := inferInstance
  haveI : NoZeroDivisors (K ⊗[k] Fb) := by
    refine ⟨fun {x y} hxy => ?_⟩
    obtain ⟨L₁, h₁, hx⟩ := hcov x
    obtain ⟨L₂, h₂, hy⟩ := hcov y
    have hx' := hmono L₁ (L₁ ⊔ L₂) le_sup_left hx
    have hy' := hmono L₂ (L₁ ⊔ L₂) le_sup_right hy
    haveI : FiniteDimensional k ↥(L₁ ⊔ L₂) := IntermediateField.finiteDimensional_sup L₁ L₂
    haveI : IsDomain (K ⊗[k] ↥(L₁ ⊔ L₂)) := isDomain_tensor_finite h _
    obtain ⟨a, rfl⟩ := hx'
    obtain ⟨b, rfl⟩ := hy'
    rw [← map_mul] at hxy
    have := (hinj _) (hxy.trans (map_zero _).symm)
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (by rw [h, map_zero])
    · exact Or.inr (by rw [h, map_zero])
  exact NoZeroDivisors.to_isDomain _

end Domain

section Construction

variable (F K Fb : Type u) [Field F] [Field K] [Field Fb] [Algebra F K] [Algebra F Fb]
  [IsDomain (K ⊗[F] Fb)]

/-- A type synonym for `Frac (K ⊗[F] Fb)`, to avoid instance diamonds. -/
def KB : Type u := FractionRing (K ⊗[F] Fb)

instance : Field (KB F K Fb) := inferInstanceAs (Field (FractionRing (K ⊗[F] Fb)))

instance : Algebra (K ⊗[F] Fb) (KB F K Fb) :=
  inferInstanceAs (Algebra (K ⊗[F] Fb) (FractionRing (K ⊗[F] Fb)))

instance : IsFractionRing (K ⊗[F] Fb) (KB F K Fb) :=
  inferInstanceAs (IsFractionRing (K ⊗[F] Fb) (FractionRing (K ⊗[F] Fb)))

instance KB.algK : Algebra K (KB F K Fb) := ((algebraMap (K ⊗[F] Fb) (KB F K Fb)).comp
    (Algebra.TensorProduct.includeLeft (R := F) (S := F) (A := K) (B := Fb)).toRingHom).toAlgebra

instance KB.algF : Algebra F (KB F K Fb) :=
  ((algebraMap (K ⊗[F] Fb) (KB F K Fb)).comp (algebraMap F (K ⊗[F] Fb))).toAlgebra

instance KB.algFb : Algebra Fb (KB F K Fb) := ((algebraMap (K ⊗[F] Fb) (KB F K Fb)).comp
    (Algebra.TensorProduct.includeRight (R := F) (A := K) (B := Fb)).toRingHom).toAlgebra

instance : IsScalarTower F K (KB F K Fb) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap (K ⊗[F] Fb) (KB F K Fb) (algebraMap F (K ⊗[F] Fb) x) =
      algebraMap (K ⊗[F] Fb) (KB F K Fb)
        (Algebra.TensorProduct.includeLeft (R := F) (S := F) (A := K) (B := Fb) (algebraMap F K x))
    rw [AlgHom.commutes]

instance : IsScalarTower F Fb (KB F K Fb) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap (K ⊗[F] Fb) (KB F K Fb) (algebraMap F (K ⊗[F] Fb) x) =
      algebraMap (K ⊗[F] Fb) (KB F K Fb)
        (Algebra.TensorProduct.includeRight (R := F) (A := K) (B := Fb) (algebraMap F Fb x))
    rw [AlgHom.commutes]

theorem KB.isKbar : IsKbar F K Fb (KB F K Fb) := by
  have : tensorAlg F K Fb (KB F K Fb) =
      (inferInstance : Algebra (K ⊗[F] Fb) (KB F K Fb)) := by
    refine Algebra.algebra_ext _ _ fun r => ?_
    change (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom F K (KB F K Fb))
        (IsScalarTower.toAlgHom F Fb (KB F K Fb))) r = algebraMap (K ⊗[F] Fb) (KB F K Fb) r
    induction r using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [Algebra.TensorProduct.productMap_apply_tmul]
      have : a ⊗ₜ[F] b = (a ⊗ₜ[F] (1 : Fb)) * ((1 : K) ⊗ₜ[F] b) := by simp
      rw [this, map_mul]
      rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  unfold IsKbar
  rw [this]
  exact inferInstance

instance : IsScalarTower K (K ⊗[F] Fb) (KB F K Fb) :=
  IsScalarTower.of_algebraMap_eq fun x => rfl

theorem KB.exists_algEquiv (σ : Fb ≃ₐ[F] Fb) :
    ∃ σ' : KB F K Fb ≃ₐ[K] KB F K Fb,
      ∀ x, σ' (algebraMap Fb (KB F K Fb) x) = algebraMap Fb (KB F K Fb) (σ x) := by
  let e : (K ⊗[F] Fb) ≃ₐ[K] (K ⊗[F] Fb) :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) σ
  refine ⟨IsFractionRing.algEquivOfAlgEquiv e, fun x => ?_⟩
  change IsFractionRing.algEquivOfAlgEquiv e
    (algebraMap (K ⊗[F] Fb) (KB F K Fb) ((1 : K) ⊗ₜ[F] x)) =
      algebraMap (K ⊗[F] Fb) (KB F K Fb) ((1 : K) ⊗ₜ[F] σ x)
  rw [IsFractionRing.algEquivOfAlgEquiv_algebraMap]
  simp [e]

instance KB.isAlgebraic_K [Algebra.IsAlgebraic F Fb] : Algebra.IsAlgebraic K (KB F K Fb) :=
  (IsFractionRing.isAlgebraic_iff' K (K ⊗[F] Fb) (KB F K Fb)).mp inferInstance

theorem KB.essFiniteType [Algebra.EssFiniteType F K] : Algebra.EssFiniteType Fb (KB F K Fb) := by
  classical
  obtain ⟨s, hs⟩ := (IntermediateField.fg_top_iff (F := F) (E := K)).mpr inferInstance
  rw [← IntermediateField.fg_top_iff]
  refine ⟨s.image (algebraMap K (KB F K Fb)), ?_⟩
  set S := IntermediateField.adjoin Fb (↑(s.image (algebraMap K (KB F K Fb))) : Set (KB F K Fb))
    with hS
  have hK : ∀ a : K, algebraMap K (KB F K Fb) a ∈ S := by
    let T : IntermediateField F K :=
      (S.restrictScalars F).comap (IsScalarTower.toAlgHom F K (KB F K Fb))
    have hsT : (↑s : Set K) ⊆ T := fun x hx =>
      IntermediateField.subset_adjoin Fb _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
    have : (⊤ : IntermediateField F K) ≤ T := by
      rw [← hs]; exact IntermediateField.adjoin_le_iff.mpr hsT
    intro a
    exact this (IntermediateField.mem_top (x := a))
  have hR : ∀ r : K ⊗[F] Fb, algebraMap (K ⊗[F] Fb) (KB F K Fb) r ∈ S := by
    intro r
    induction r using TensorProduct.induction_on with
    | zero => simpa using S.zero_mem
    | tmul a b =>
      have : a ⊗ₜ[F] b = (a ⊗ₜ[F] (1 : Fb)) * ((1 : K) ⊗ₜ[F] b) := by simp
      rw [this, map_mul]
      exact S.mul_mem (hK a) (S.algebraMap_mem b)
    | add x y hx hy => rw [map_add]; exact S.add_mem hx hy
  rw [eq_top_iff]
  intro z _
  obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (A := K ⊗[F] Fb) z
  exact S.div_mem (hR x) (hR y)

theorem KB.trdeg [Algebra.IsAlgebraic F Fb] (htr : Algebra.trdeg F K = 1) :
    Algebra.trdeg Fb (KB F K Fb) = 1 := by
  have h1 := trdeg_add_eq F K (A := KB F K Fb)
  have h2 := trdeg_add_eq F Fb (A := KB F K Fb)
  rw [htr, trdeg_eq_zero (R := K) (A := KB F K Fb), add_zero] at h1
  rw [trdeg_eq_zero (R := F) (A := Fb), zero_add] at h2
  rw [h2, h1]

end Construction

/-- **Field-theory plumbing (S–M).**  `K/F` regular of characteristic `0`, `F̄` an algebraic closure
of `F`: `K ⊗_F F̄` is a domain, and `K' = Frac(K ⊗_F F̄)` is a field with `K`, `F̄` embedded, every
automorphism of `F̄/F` extending to a `K`-automorphism of `K'`; `K'/F̄` is f.g. of trdeg one if `K/F`
is. -/
theorem exists_regular_tower (F K Fb : Type u) [Field F] [Field K] [CharZero K] [Algebra F K]
    [Algebra.EssFiniteType F K] (hF : algebraicClosure F K = ⊥) (htr : Algebra.trdeg F K = 1)
    [Field Fb] [Algebra F Fb] [IsAlgClosure F Fb] :
    ∃ (K' : Type u) (_ : Field K') (_ : Algebra K K') (_ : Algebra F K') (_ : Algebra Fb K')
      (_ : IsScalarTower F K K') (_ : IsScalarTower F Fb K'),
      IsKbar F K Fb K' ∧
      (∀ σ : Fb ≃ₐ[F] Fb, ∃ σ' : K' ≃ₐ[K] K',
        ∀ x, σ' (algebraMap Fb K' x) = algebraMap Fb K' (σ x)) ∧
      Algebra.EssFiniteType Fb K' ∧ Algebra.trdeg Fb K' = 1 := by
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap F K).injective).mpr inferInstance
  haveI : IsDomain (K ⊗[F] Fb) := isDomain_tensor_alg hF Fb
  exact ⟨KB F K Fb, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, KB.isKbar F K Fb, KB.exists_algEquiv F K Fb, KB.essFiniteType F K Fb,
    KB.trdeg F K Fb htr⟩


end KLOS.Descent.E123

end
