module

public import LeanEval.Ore.Lie.RCF.Cyclic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.Module.AEval

/-!
# Rational canonical form: quotients

`Good` for `AdjoinRoot` and for quotient modules (`good_adjoinRoot`, `good_quot`, `good_quot'`).
-/

public section

open Polynomial

namespace CFSG.LeanEval.Ore.RCF
variable {K : Type*} [Field K]

theorem good_adjoinRoot (q : Polynomial K) (hq : q.Monic) (hd : 0 < q.natDegree) :
    Good (LinearMap.mulLeft K (AdjoinRoot.root q)) := by
  have hq0 : q ≠ 0 := hq.ne_zero
  set pb := AdjoinRoot.powerBasis hq0 with hpb
  set c : List K := (List.range q.natDegree).map q.coeff with hc
  have hlen : c.length = q.natDegree := by simp [hc]
  have hdim : pb.dim = q.natDegree := AdjoinRoot.powerBasis_dim hq0
  have hcne : c ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen; omega
  let b : Module.Basis (Fin c.length) K (AdjoinRoot q) :=
    pb.basis.reindex (finCongr (by rw [hlen, hdim]))
  have hb' : ∀ j : Fin c.length, b j = (AdjoinRoot.root q) ^ (j : ℕ) := by
    intro j
    simp [b, hpb, AdjoinRoot.powerBasis_gen]
  refine good_of_basis _ 1 c hcne b (fun j => ?_) ?_
  · rw [hb', LinearMap.pow_mulLeft]; simp
  · have h0 : aeval (AdjoinRoot.root q) q = 0 := by
      rw [AdjoinRoot.aeval_eq]; exact AdjoinRoot.mk_self
    have h1 := congrArg (aeval (AdjoinRoot.root q)) hq.as_sum
    rw [h0] at h1
    simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C] at h1
    have h2 : ∑ j : Fin c.length, c.get j • (LinearMap.mulLeft K (AdjoinRoot.root q) ^ (j : ℕ)) 1 =
        ∑ i ∈ Finset.range c.length, algebraMap K (AdjoinRoot q) (q.coeff i) * AdjoinRoot.root q ^ i := by
      rw [← Fin.sum_univ_eq_sum_range
        (fun i => algebraMap K (AdjoinRoot q) (q.coeff i) * AdjoinRoot.root q ^ i) c.length]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [hc, Algebra.smul_def]
    rw [h2]
    simp only [LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, mul_one]
    rw [hlen]
    exact eq_neg_of_add_eq_zero_left h1.symm

/-- multiplication by `X` as a `K`-linear map -/
noncomputable abbrev Xmul (K : Type*) [Field K] (P : Type*) [AddCommGroup P] [Module K[X] P] [Module K P]
    [IsScalarTower K K[X] P] : P →ₗ[K] P where
  toFun x := (X : K[X]) • x
  map_add' := smul_add _
  map_smul' c x := by
    rw [RingHom.id_apply, ← algebraMap_smul K[X] c x, ← algebraMap_smul K[X] c ((X : K[X]) • x),
      smul_comm]

theorem good_quot (q : Polynomial K) (hq : q.Monic) :
    Good (Xmul K (K[X] ⧸ (K[X] ∙ q))) := by
  by_cases hd : q.natDegree = 0
  · have h1 : q = 1 := (Polynomial.Monic.natDegree_eq_zero hq).1 hd
    subst h1
    have : Subsingleton (K[X] ⧸ (K[X] ∙ (1 : K[X]))) := by
      show Subsingleton (K[X] ⧸ Ideal.span {(1 : K[X])})
      rw [Ideal.Quotient.subsingleton_iff, Ideal.span_singleton_one]
    exact good_of_subsingleton _
  · refine Good.congr (g := LinearMap.mulLeft K (AdjoinRoot.root q))
      (LinearEquiv.refl K (AdjoinRoot q) : AdjoinRoot q ≃ₗ[K] (K[X] ⧸ (K[X] ∙ q))) ?_
      (good_adjoinRoot q hq (Nat.pos_of_ne_zero hd))
    intro x
    induction x using AdjoinRoot.induction_on with
    | ih p => rfl

theorem good_quot' (q : Polynomial K) (hq : q ≠ 0) :
    Good (Xmul K (K[X] ⧸ (K[X] ∙ q))) := by
  have hm : (q * C q.leadingCoeff⁻¹).Monic := Polynomial.monic_mul_leadingCoeff_inv hq
  have hu : IsUnit (C q.leadingCoeff⁻¹ : K[X]) :=
    Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 (inv_ne_zero (leadingCoeff_ne_zero.2 hq)))
  have hspan : (K[X] ∙ (q * C q.leadingCoeff⁻¹)) = (K[X] ∙ q) :=
    Ideal.span_singleton_mul_right_unit hu q
  refine Good.congr (g := Xmul K (K[X] ⧸ (K[X] ∙ (q * C q.leadingCoeff⁻¹))))
    ((Submodule.quotEquivOfEq _ _ hspan).restrictScalars K) ?_ (good_quot _ hm)
  intro x
  exact map_smul (Submodule.quotEquivOfEq _ _ hspan) (X : K[X]) x

end CFSG.LeanEval.Ore.RCF
