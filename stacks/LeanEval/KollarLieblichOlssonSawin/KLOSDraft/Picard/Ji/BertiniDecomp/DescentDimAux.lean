module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.KrullDimension.Basic
public import StacksFrontier.RingTheory.KrullDimension.GoingUpGoingDown

set_option maxSynthPendingDepth 3

/-!
# Auxiliary lemmas for the descent of Krull dimension along a field extension

* `KLOS.Ji.ringKrullDim_le_of_faithfullyFlat'`: `dim A ≤ dim B` for faithfully flat `A → B`
  (proof copied from `StacksDraft` `ringKrullDim_le_of_faithfullyFlat`, which lives in a much
  heavier file).
* `MvPolynomial.vanishingIdeal_map_algebraMap`: the vanishing ideal over `K` of the `k`-rational
  points `S ⊆ σ → k` is the extension of the vanishing ideal over `k`.
* `KLOS.Ji.ringKrullDim_quot_le_ringKrullDim_quot_map`: for a field extension `K / k` and an ideal
  `I` of `k[x]`, `dim k[x]/I ≤ dim K[x]/I K[x]`.
-/

@[expose] public noncomputable section

open TensorProduct

namespace KLOS.Ji

theorem ringKrullDim_le_of_faithfullyFlat'
    (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] : ringKrullDim A ≤ ringKrullDim B := by
  apply ringKrullDim_le_of_goingDown (algebraMap A B) ?_
    PrimeSpectrum.comap_surjective_of_faithfullyFlat
  intro p p' hp hp' hle q' hq' hqover
  let : p.IsPrime := hp
  let : p'.IsPrime := hp'
  let : q'.IsPrime := hq'
  let : q'.LiesOver p' := ⟨hqover.symm⟩
  obtain ⟨q, hqle, hqprime, hqover⟩ :=
    Ideal.exists_ideal_le_liesOver_of_le (p := p) (q := p') q' hle
  exact ⟨q, hqprime, hqle, hqover.over.symm⟩

end KLOS.Ji

namespace MvPolynomial

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K]

/-- The extension of a `k`-rational point to a `K`-point. -/
theorem vanishingIdeal_map_algebraMap (S : Set (σ → k)) :
    vanishingIdeal K ((fun s => algebraMap k K ∘ s) '' S) =
      (vanishingIdeal k S).map (MvPolynomial.map (algebraMap k K)) := by
  apply le_antisymm
  · intro F hF
    classical
    let b := Module.Free.chooseBasis k K
    -- the `j`-th `k`-coordinate polynomial of `F`
    let Fj : Module.Free.ChooseBasisIndex k K → MvPolynomial σ k := fun j =>
      ∑ m ∈ F.support, monomial m (b.coord j (F.coeff m))
    have hcoeff : ∀ j m, (Fj j).coeff m = b.coord j (F.coeff m) := by
      intro j m
      simp only [Fj, coeff_sum, coeff_monomial]
      by_cases hm : m ∈ F.support
      · simp [hm]
      · rw [mem_support_iff, not_not] at hm
        simp [hm]
    let J : Finset (Module.Free.ChooseBasisIndex k K) :=
      F.support.biUnion (fun m => (b.repr (F.coeff m)).support)
    have hF_eq : F = ∑ j ∈ J, C (b j) * MvPolynomial.map (algebraMap k K) (Fj j) := by
      ext m
      simp only [coeff_sum, coeff_C_mul, coeff_map, hcoeff]
      have hsub : (b.repr (F.coeff m)).support ⊆ J := by
        intro j hj
        by_cases hm : m ∈ F.support
        · exact Finset.mem_biUnion.2 ⟨m, hm, hj⟩
        · rw [mem_support_iff, not_not] at hm
          simp [hm] at hj
      conv_lhs => rw [← b.linearCombination_repr (F.coeff m)]
      rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hsub _ (by simp)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Algebra.smul_def, mul_comm]
    have hval : ∀ s : σ → k, aeval (algebraMap k K ∘ s) F =
        ∑ m ∈ F.support, (∏ i ∈ m.support, s i ^ m i) • F.coeff m := by
      intro s
      rw [aeval_def, eval₂_eq]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [Algebra.smul_def, map_prod, mul_comm]
    have hFj : ∀ j, Fj j ∈ vanishingIdeal k S := by
      intro j
      rw [mem_vanishingIdeal_iff]
      intro s hs
      have h0 := (mem_vanishingIdeal_iff.mp hF) _ ⟨s, hs, rfl⟩
      have h1 := congrArg (b.coord j) h0
      rw [hval, map_sum] at h1
      simp only [map_smul, smul_eq_mul, map_zero] at h1
      simp only [Fj, map_sum, aeval_monomial, Finsupp.prod, Algebra.algebraMap_self,
        RingHom.id_apply]
      rw [← h1]
      exact Finset.sum_congr rfl fun m _ => mul_comm _ _
    rw [hF_eq]
    exact Ideal.sum_mem _ fun j _ =>
      Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hFj j))
  · rw [Ideal.map_le_iff_le_comap]
    intro F hF
    rw [Ideal.mem_comap, mem_vanishingIdeal_iff]
    rintro _ ⟨s, hs, rfl⟩
    rw [aeval_map_algebraMap, aeval_algebraMap_apply]
    have := (mem_vanishingIdeal_iff.mp hF) s hs
    simp [this]

end MvPolynomial

namespace KLOS.Ji

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K]

attribute [local instance] MvPolynomial.algebraMvPolynomial in
instance faithfullyFlat_mvPolynomial_aux :
    Module.FaithfullyFlat (MvPolynomial σ k) (MvPolynomial σ K) := by
  letI := Algebra.TensorProduct.rightAlgebra (R := k) (A := K) (B := MvPolynomial σ k)
  have h0 : Module.FaithfullyFlat (MvPolynomial σ k) (MvPolynomial σ k ⊗[k] K) := inferInstance
  have h : Module.FaithfullyFlat (MvPolynomial σ k) (K ⊗[k] MvPolynomial σ k) :=
    .of_linearEquiv _ _ (Algebra.TensorProduct.commRight k (MvPolynomial σ k) K).symm.toLinearEquiv
  refine .of_linearEquiv _ _
    ({ (MvPolynomial.algebraTensorAlgEquiv k K).symm.toLinearEquiv with
       map_smul' := fun p x => ?_ } : MvPolynomial σ K ≃ₗ[MvPolynomial σ k] K ⊗[k] MvPolynomial σ k)
  obtain ⟨y, rfl⟩ := (MvPolynomial.algebraTensorAlgEquiv k K).surjective x
  change (MvPolynomial.algebraTensorAlgEquiv k K).symm (p • _) =
    p • (MvPolynomial.algebraTensorAlgEquiv k K).symm (MvPolynomial.algebraTensorAlgEquiv k K y)
  have key : MvPolynomial.algebraTensorAlgEquiv k K (p • y) =
      p • MvPolynomial.algebraTensorAlgEquiv k K y := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a q =>
      simp [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply, mul_comm,
        Algebra.TensorProduct.algebraMap_eq_includeRight]
      ring
    | add a b ha hb => simp [ha, hb]
  rw [← key, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- Extending scalars along a field extension `K / k` does not decrease the Krull dimension of a
quotient `k[x]/I`. -/
theorem ringKrullDim_quot_le_ringKrullDim_quot_map (I : Ideal (MvPolynomial σ k)) :
    ringKrullDim (MvPolynomial σ k ⧸ I) ≤
      ringKrullDim (MvPolynomial σ K ⧸ I.map (MvPolynomial.map (algebraMap k K))) := by
  have e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor (MvPolynomial σ K) I
  have : Module.FaithfullyFlat (MvPolynomial σ k ⧸ I)
      ((MvPolynomial σ k ⧸ I) ⊗[MvPolynomial σ k] MvPolynomial σ K) := inferInstance
  calc ringKrullDim (MvPolynomial σ k ⧸ I)
      ≤ ringKrullDim ((MvPolynomial σ k ⧸ I) ⊗[MvPolynomial σ k] MvPolynomial σ K) :=
        ringKrullDim_le_of_faithfullyFlat' _ _
    _ = _ := (ringKrullDim_eq_of_ringEquiv e.symm.toRingEquiv)

/-- The linear form `x ↦ M x i` as a polynomial. -/
def linearFormPoly {σ τ : Type*} [Fintype σ] [DecidableEq σ] (M : (σ → K) →ₗ[K] (τ → K))
    (i : τ) : MvPolynomial σ K :=
  ∑ j, MvPolynomial.C (M (Pi.single j 1) i) * MvPolynomial.X j

theorem aeval_linearFormPoly {σ τ : Type*} [Fintype σ] [DecidableEq σ]
    (M : (σ → K) →ₗ[K] (τ → K)) (i : τ) (x : σ → K) :
    MvPolynomial.aeval x (linearFormPoly M i) = M x i := by
  have hx : x = ∑ j, x j • (Pi.single j 1 : σ → K) := by
    ext l; simp [Pi.single_apply, Finset.sum_apply]
  rw [linearFormPoly, map_sum]
  simp only [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
    smul_eq_mul, mul_one]
  conv_rhs => rw [hx]
  simp [map_sum, mul_comm]

/-- The substitution `F ↦ F ∘ M` along a linear map `M`. -/
def comapLinear {σ τ : Type*} [Fintype σ] [DecidableEq σ] (M : (σ → K) →ₗ[K] (τ → K)) :
    MvPolynomial τ K →ₐ[K] MvPolynomial σ K :=
  MvPolynomial.aeval (linearFormPoly M)

theorem aeval_comapLinear {σ τ : Type*} [Fintype σ] [DecidableEq σ]
    (M : (σ → K) →ₗ[K] (τ → K)) (F : MvPolynomial τ K) (x : σ → K) :
    MvPolynomial.aeval x (comapLinear M F) = MvPolynomial.aeval (M x) F := by
  have : (MvPolynomial.aeval x).comp (comapLinear M) = MvPolynomial.aeval (M x) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, comapLinear, MvPolynomial.aeval_X]
    exact aeval_linearFormPoly M i x
  exact congrArg (fun f => f F) this

theorem comapLinear_surjective {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq σ]
    [DecidableEq τ] (M : (σ → K) ≃ₗ[K] (τ → K)) :
    Function.Surjective (comapLinear (M : (σ → K) →ₗ[K] (τ → K))) := by
  have hX : ∀ j, MvPolynomial.X j ∈ (comapLinear (M : (σ → K) →ₗ[K] (τ → K))).range := by
    intro j
    refine ⟨linearFormPoly (M.symm : (τ → K) →ₗ[K] (σ → K)) j, ?_⟩
    have key : ∀ t, ∑ l, M.symm (Pi.single l 1) j * M (Pi.single t 1) l =
        (Pi.single t 1 : σ → K) j := by
      intro t
      have h1 : M (Pi.single t 1) = ∑ l, M (Pi.single t 1) l • (Pi.single l 1 : τ → K) := by
        ext l; simp [Pi.single_apply, Finset.sum_apply]
      have h2 := congrArg (fun v => M.symm v j) h1
      simp only [LinearEquiv.symm_apply_apply, map_sum, map_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] at h2
      rw [h2]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    have e1 : comapLinear (M : (σ → K) →ₗ[K] (τ → K)) (linearFormPoly
        (M.symm : (τ → K) →ₗ[K] (σ → K)) j) =
        ∑ l, MvPolynomial.C (M.symm (Pi.single l 1) j) *
          linearFormPoly (M : (σ → K) →ₗ[K] (τ → K)) l := by
      simp [linearFormPoly, comapLinear, map_sum, MvPolynomial.algebraMap_eq]
    change comapLinear (M : (σ → K) →ₗ[K] (τ → K)) _ = _
    rw [e1]
    simp only [linearFormPoly, Finset.mul_sum]
    rw [Finset.sum_comm]
    have e2 : ∀ t, ∑ l, MvPolynomial.C (M.symm (Pi.single l 1) j) *
        (MvPolynomial.C (M (Pi.single t 1) l) * MvPolynomial.X t) =
        MvPolynomial.C ((Pi.single t 1 : σ → K) j) * MvPolynomial.X t := by
      intro t
      rw [← key t, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, mul_assoc]
    simp only [LinearEquiv.coe_coe, e2]
    rw [Finset.sum_eq_single j]
    · simp
    · intro t _ ht
      simp [Pi.single_apply, Ne.symm ht]
    · simp
  intro F
  have htop : (comapLinear (M : (σ → K) →ₗ[K] (τ → K))).range = ⊤ := by
    rw [eq_top_iff, ← MvPolynomial.adjoin_range_X]
    exact Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact hX j)
  have : F ∈ (comapLinear (M : (σ → K) →ₗ[K] (τ → K))).range := htop ▸ Algebra.mem_top
  exact this

/-- A linear isomorphism of `Kⁿ`'s induces an isomorphism of the coordinate rings, carrying the
vanishing ideal of `M '' X` onto that of `X`; in particular the Krull dimension of the closure of
a set of points is invariant (we only need `≤`). -/
theorem ringKrullDim_vanishingIdeal_le_of_linearEquiv {σ τ : Type*} [Fintype σ] [Fintype τ]
    (M : (σ → K) ≃ₗ[K] (τ → K)) (X : Set (σ → K)) :
    ringKrullDim (MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K X) ≤
      ringKrullDim (MvPolynomial τ K ⧸ MvPolynomial.vanishingIdeal K (M '' X)) := by
  classical
  have hle : MvPolynomial.vanishingIdeal K (M '' X) ≤
      (MvPolynomial.vanishingIdeal K X).comap (comapLinear (M : (σ → K) →ₗ[K] (τ → K))) := by
    intro F hF
    rw [Ideal.mem_comap, MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    rw [aeval_comapLinear]
    exact (MvPolynomial.mem_vanishingIdeal_iff.mp hF) _ ⟨x, hx, rfl⟩
  refine ringKrullDim_le_of_surjective
    (Ideal.quotientMap (MvPolynomial.vanishingIdeal K X)
      (comapLinear (M : (σ → K) →ₗ[K] (τ → K))).toRingHom hle) ?_
  exact Ideal.quotientMap_surjective (comapLinear_surjective M)

end KLOS.Ji
