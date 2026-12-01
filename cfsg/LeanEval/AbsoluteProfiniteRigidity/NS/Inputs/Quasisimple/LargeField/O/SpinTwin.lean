module

public import CFSG.LieType.Universal.Spin.Chevalley.Commutator
public import CFSG.ClassicalInvolution.ModelFacts.ClassicalIsFundamentalSpinBridge

/-!
# Twin long-root `SL₂`'s commute (node `om_lf_spintwin`)
-/

public section

namespace CFSG.LieType.Universal.Spin

open CliffordAlgebra QuadraticMap
open scoped MatrixGroups

variable {K : Type} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}
  {n : ℕ} (F : HypFrame Q n)

theorem HypFrame.commute_longRoot_cross {i j : Fin n} (hij : i ≠ j) (s t : Bool) (a b : K) :
    Commute (F.longRoot hij s t (.ofAdd a)) (F.longRoot hij.symm t (!s) (.ofAdd b)) := by
  refine commute_of_coe ?_
  rw [HypFrame.coe_longRoot, HypFrame.coe_longRoot]
  refine commute_one_add_smul ?_ a b
  change _ * _ = _ * _
  have h1 : ι Q (F.vec i s) * ι Q (F.vec j t) * (ι Q (F.vec j t) * ι Q (F.vec i (!s))) = 0 := by
    rw [mul_assoc, F.ι_vec_mul_ι_vec_self_mul, mul_zero]
  have h2 : ι Q (F.vec j t) * ι Q (F.vec i (!s)) * (ι Q (F.vec i s) * ι Q (F.vec j t)) = 0 := by
    have hc := ι_mul_ι_mul_ι_comm Q (F.polar_vec_of_ne hij.symm t (!s))
      (F.polar_vec_of_ne hij.symm t s)
    calc ι Q (F.vec j t) * ι Q (F.vec i (!s)) * (ι Q (F.vec i s) * ι Q (F.vec j t))
        = ι Q (F.vec j t) * (ι Q (F.vec i (!s)) * ι Q (F.vec i s)) * ι Q (F.vec j t) := by
          simp only [mul_assoc]
      _ = (ι Q (F.vec i (!s)) * ι Q (F.vec i s)) * (ι Q (F.vec j t) * ι Q (F.vec j t)) := by
          rw [hc, mul_assoc]
      _ = 0 := by rw [F.ι_vec_mul_ι_vec_self, mul_zero]
  rw [h1, h2]

theorem HypFrame.commute_longSL2_twin {i j : Fin n} (hij : i ≠ j) (s t : Bool) (M N : SL(2, K)) :
    Commute (F.longSL2 hij s t M) (F.longSL2 hij s (!t) N) := by
  -- step 1: generators of the second against everything in the first
  have gen : ∀ (c d : K),
      (Commute (F.longSL2 hij s t (upperSL2 c)) (F.longSL2 hij s (!t) (upperSL2 d))) ∧
      (Commute (F.longSL2 hij s t (upperSL2 c)) (F.longSL2 hij s (!t) (lowerSL2 d))) ∧
      (Commute (F.longSL2 hij s t (lowerSL2 c)) (F.longSL2 hij s (!t) (upperSL2 d))) ∧
      (Commute (F.longSL2 hij s t (lowerSL2 c)) (F.longSL2 hij s (!t) (lowerSL2 d))) := by
    intro c d
    simp only [HypFrame.longSL2_upperSL2, HypFrame.longSL2_lowerSL2, Bool.not_not]
    refine ⟨F.commute_longRoot_longRoot_left hij hij s t (!t) c d, ?_, ?_, ?_⟩
    · exact F.commute_longRoot_cross hij s t c d
    · exact (F.commute_longRoot_cross hij s (!t) d c).symm
    · exact F.commute_longRoot_longRoot_right hij.symm hij.symm (!t) (!s) t c d
  -- step 2: against a generator of the second
  have h2 : ∀ N0 : SL(2, K),
      (∀ c, Commute (F.longSL2 hij s t (upperSL2 c)) (F.longSL2 hij s (!t) N0)) →
      (∀ c, Commute (F.longSL2 hij s t (lowerSL2 c)) (F.longSL2 hij s (!t) N0)) →
      ∀ M0 : SL(2, K), Commute (F.longSL2 hij s t M0) (F.longSL2 hij s (!t) N0) := by
    intro N0 hu hl M0
    have := CFSG.ClassicalInvolution.Models.OrthogonalPairs.Frame.sl2_apply_mem
      (F.longSL2 hij s t) (Subgroup.centralizer ({F.longSL2 hij s (!t) N0} : Set (spinGroup Q)))
      (fun c => ?_) (fun c => ?_) M0
    · rw [Subgroup.mem_centralizer_iff] at this
      exact (this _ rfl).symm
    · rw [← CFSG.ClassicalInvolution.ModelFacts.coe_upperSL2_eq_transvection,
        Subgroup.mem_centralizer_iff]
      intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
      exact (hu c).symm.eq
    · rw [← CFSG.ClassicalInvolution.ModelFacts.coe_lowerSL2_eq_transvection,
        Subgroup.mem_centralizer_iff]
      intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
      exact (hl c).symm.eq
  -- assemble: the set of `N0` with the property is a subgroup containing the generators
  have := CFSG.ClassicalInvolution.Models.OrthogonalPairs.Frame.sl2_apply_mem
    (F.longSL2 hij s (!t)) (Subgroup.centralizer ({F.longSL2 hij s t M} : Set (spinGroup Q)))
    (fun c => ?_) (fun c => ?_) N
  · rw [Subgroup.mem_centralizer_iff] at this
    exact (this _ rfl)
  · rw [← CFSG.ClassicalInvolution.ModelFacts.coe_upperSL2_eq_transvection,
      Subgroup.mem_centralizer_iff]
    intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
    refine (h2 (upperSL2 c) (fun d => (gen d c).1) (fun d => (gen d c).2.2.1) M).eq
  · rw [← CFSG.ClassicalInvolution.ModelFacts.coe_lowerSL2_eq_transvection,
      Subgroup.mem_centralizer_iff]
    intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
    refine (h2 (lowerSL2 c) (fun d => (gen d c).2.1) (fun d => (gen d c).2.2.2) M).eq

end CFSG.LieType.Universal.Spin
