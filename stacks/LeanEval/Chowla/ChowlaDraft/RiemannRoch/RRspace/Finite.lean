module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.RiemannRoch.RRspace.LocalResidueSteps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-
Copyright (c) 2026 Guanghao Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guanghao Li
-/

/-!
# Finite-dimensionality and bounds on `ℓ(D)`

Finite-dimensionality of `L(D)`, vanishing for negative degree, `ℓ(0) = 1`, and the bounds
`ell_le`, `ell_le_nonneg`, `defect_mono`.
-/

@[expose] public section

open scoped nonZeroDivisors Polynomial RatFunc WithZero

noncomputable section

namespace FunctionField.Chart

variable (k K : Type*) [Field k] [Field K]

variable [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K]

/-- The classical decidable equality on `k(X)` used by the coordinate places. -/
local instance instDecidableEqRatFuncRRspaceFin : DecidableEq k⟮X⟯ := Classical.decEq _

theorem finiteDimensional_add_effective (D E : DivisorA k K)
    (hE : IsEffective k K E) [FiniteDimensional k (RRspace k K D)] :
    FiniteDimensional k (RRspace k K (D + E)) := by
  classical
  induction E using Finsupp.induction generalizing D with
  | zero =>
      rw [add_zero]
      infer_instance
  | single_add a b f ha hb ih =>
      have hfa : f a = 0 := Finsupp.notMem_support_iff.mp ha
      have hff : IsEffective k K f := by
        intro w
        by_cases hw : w = a
        · subst w
          rw [hfa]
        · have hwE := hE w
          simpa [Finsupp.single_apply, hw] using hwE
      have hb0 : 0 ≤ b := by
        have haE := hE a
        simpa [Finsupp.single_apply, hfa] using haE
      let : FiniteDimensional k (RRspace k K (D + f)) := ih D hff
      have hsingle := finiteDimensional_add_single_nat k K (D + f) a b.toNat
      have hbcast : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb0
      have heq : D + (Finsupp.single a b + f) =
          (D + f) + Finsupp.single a (b.toNat : ℤ) := by
        rw [hbcast]
        abel
      rw [heq]
      exact hsingle

theorem finrankRRspaceDiff_add_effective_le (D E : DivisorA k K)
    (hE : IsEffective k K E) [FiniteDimensional k (RRspace k K D)] :
    finrankRRspaceDiff k K D (D + E) ≤ (deg k K E).toNat := by
  classical
  induction E using Finsupp.induction generalizing D with
  | zero =>
      rw [add_zero, finrankRRspaceDiff]
      have hp : Submodule.comap (RRspace k K D).subtype (RRspace k K D) = ⊤ := by
        ext f
        simp
      rw [hp, deg_zero]
      have h := Submodule.finrank_quotient_add_finrank
        (⊤ : Submodule k (RRspace k K D))
      simp only [finrank_top] at h
      omega
  | single_add a b f ha hb ih =>
      have hfa : f a = 0 := Finsupp.notMem_support_iff.mp ha
      have hff : IsEffective k K f := by
        intro w
        by_cases hw : w = a
        · subst w
          rw [hfa]
        · have hwE := hE w
          simpa [Finsupp.single_apply, hw] using hwE
      have hb0 : 0 ≤ b := by
        have haE := hE a
        simpa [Finsupp.single_apply, hfa] using haE
      let M := D + f
      let N := M + Finsupp.single a (b.toNat : ℤ)
      let : FiniteDimensional k (RRspace k K M) :=
        finiteDimensional_add_effective k K D f hff
      let : FiniteDimensional k (RRspace k K N) :=
        finiteDimensional_add_single_nat k K M a b.toNat
      have hDM : D ≤ M := by
        intro w
        dsimp only [M]
        simp only [Finsupp.add_apply]
        exact le_add_of_nonneg_right (hff w)
      have hMN : M ≤ N := by
        intro w
        dsimp only [N]
        simp only [Finsupp.add_apply]
        exact le_add_of_nonneg_right (by
          simp only [Finsupp.single_apply]
          split <;> omega)
      have hDN : D ≤ N := hDM.trans hMN
      have hsumDM := finrankRRspaceDiff_add_finrank_of_finite k K hDM
      have hsumMN := finrankRRspaceDiff_add_finrank_of_finite k K hMN
      have hsumDN := finrankRRspaceDiff_add_finrank_of_finite k K hDN
      have hfirst := ih D hff
      change finrankRRspaceDiff k K D M ≤ (deg k K f).toNat at hfirst
      have hsecond := finrankRRspaceDiff_single_nat_le k K M a b.toNat
      change finrankRRspaceDiff k K M N ≤ b.toNat * placeDegree k K a at hsecond
      have hbcast : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb0
      have hdegf : 0 ≤ deg k K f := deg_nonneg k K hff
      have hdegE : deg k K (Finsupp.single a b + f) =
          b * (placeDegree k K a : ℤ) + deg k K f := by
        rw [deg_add]
        simp [deg]
      have hdegE0 : 0 ≤ deg k K (Finsupp.single a b + f) := deg_nonneg k K hE
      have hdegNat : (deg k K (Finsupp.single a b + f)).toNat =
          b.toNat * placeDegree k K a + (deg k K f).toNat := by
        have hfcast : ((deg k K f).toNat : ℤ) = deg k K f :=
          Int.toNat_of_nonneg hdegf
        have hEcast : ((deg k K (Finsupp.single a b + f)).toNat : ℤ) =
            deg k K (Finsupp.single a b + f) := Int.toNat_of_nonneg hdegE0
        apply Int.ofNat_injective
        change ((deg k K (Finsupp.single a b + f)).toNat : ℤ) =
          ((b.toNat * placeDegree k K a + (deg k K f).toNat : ℕ) : ℤ)
        rw [hEcast, Nat.cast_add, Nat.cast_mul, hbcast, hfcast]
        exact hdegE
      have htotal : finrankRRspaceDiff k K D N ≤
          (deg k K (Finsupp.single a b + f)).toNat := by omega
      have heq : D + (Finsupp.single a b + f) = N := by
        dsimp only [N, M]
        rw [hbcast]
        abel
      rw [heq]
      exact htotal

omit [Algebra k K] [IsScalarTower k k[X] K] in
theorem deg_principalDivisor_eq_zero (x : Kˣ) :
    deg k K (principalDivisorA k K (Additive.ofMul x)) = 0 := by
  exact deg_principalDivisorA_eq_zero k K x

theorem RRspace_neg_deg {D : DivisorA k K} (h : deg k K D < 0) :
    RRspace k K D = ⊥ := by
  apply le_antisymm
  · intro f hf
    rw [Submodule.mem_bot]
    by_contra hf0
    let x : Kˣ := Units.mk0 f hf0
    have hdiv : -D ≤ principalDivisorA k K (Additive.ofMul x) := by
      intro v
      have hv := hf v
      have hxval := placeValuation_eq_exp_neg_principalDivisor k K (Additive.ofMul x) v
      change placeValuation k K v f ≤ WithZero.exp (D v) at hv
      change placeValuation k K v f =
        WithZero.exp (-(principalDivisorA k K (Additive.ofMul x) v)) at hxval
      rw [hxval] at hv
      have hexp := WithZero.exp_le_exp.mp hv
      simp only [Finsupp.neg_apply]
      omega
    have hdeg := deg_mono k K hdiv
    rw [deg_neg, deg_principalDivisor_eq_zero k K x] at hdeg
    omega
  · exact bot_le

theorem RRspace_neg_deg_ell {D : DivisorA k K} (h : deg k K D < 0) : ell k K D = 0 := by
  show Module.finrank k (RRspace k K D) = 0
  rw [RRspace_neg_deg k K h]
  exact finrank_bot k K

theorem finiteDimensional_RRspace_aux (D : DivisorA k K) :
    FiniteDimensional k (RRspace k K D) := by
  classical
  let v : PlaceA k K := Classical.choice (nonempty_placeA k K)
  let n : ℕ := (deg k K D).toNat + 1
  let D₀ : DivisorA k K := D - Finsupp.single v (n : ℤ)
  have hdegSingle : deg k K (Finsupp.single v (n : ℤ)) =
      (n : ℤ) * placeDegree k K v := by
    simp [deg]
  have hnpos : 0 < (n : ℤ) := by
    dsimp only [n]
    omega
  have hvpos : 0 < (placeDegree k K v : ℤ) := by
    exact_mod_cast placeDegree_pos k K v
  have hdegDle : deg k K D < (n : ℤ) * placeDegree k K v := by
    by_cases hdeg0 : 0 ≤ deg k K D
    · have hcast : ((deg k K D).toNat : ℤ) = deg k K D :=
        Int.toNat_of_nonneg hdeg0
      have hdlt : deg k K D < (n : ℤ) := by
        dsimp only [n]
        push_cast
        omega
      have hnle : (n : ℤ) ≤ (n : ℤ) * placeDegree k K v := by
        have hvone : (1 : ℤ) ≤ placeDegree k K v := by omega
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hvone hnpos.le
      exact hdlt.trans_le hnle
    · have hprod : 0 < (n : ℤ) * placeDegree k K v :=
        mul_pos hnpos hvpos
      omega
  have hD₀neg : deg k K D₀ < 0 := by
    dsimp only [D₀]
    rw [deg_sub, hdegSingle]
    omega
  have hbot := RRspace_neg_deg k K hD₀neg
  let : FiniteDimensional k (RRspace k K D₀) := by
    rw [hbot]
    infer_instance
  have hfin := finiteDimensional_add_single_nat k K D₀ v n
  have heq : D₀ + Finsupp.single v (n : ℤ) = D := by
    dsimp only [D₀]
    abel
  rw [heq] at hfin
  exact hfin

/-- The local residue-field estimate for an increment of Riemann–Roch spaces. -/
theorem finrank_RRspace_quotient_le {D D' : DivisorA k K} (h : D ≤ D') :
    finrankRRspaceDiff k K D D' ≤ (deg k K (D' - D)).toNat := by
  let : FiniteDimensional k (RRspace k K D) := finiteDimensional_RRspace_aux k K D
  have hE : IsEffective k K (D' - D) := (le_iff_sub_effective k K).mp h
  have hrank := finrankRRspaceDiff_add_effective_le k K D (D' - D) hE
  have heq : D + (D' - D) = D' := by abel
  rw [heq] at hrank
  exact hrank

/-- A function integral at every coordinate place is algebraic over the constant field. -/
theorem isAlgebraic_of_placeValuation_le_one (f : K)
    (hf : ∀ v : PlaceA k K, placeValuation k K v f ≤ 1) : IsAlgebraic k f := by
  by_cases hf0 : f = 0
  · subst f
    exact isAlgebraic_zero
  have hfin := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := ringOfIntegers k K) K f (fun v => hf (Sum.inl v))
  have hinf := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := infiniteIntegers k K) K f (fun v => hf (Sum.inr v))
  obtain ⟨a, ha⟩ := hfin
  obtain ⟨b, hb⟩ := hinf
  let p : k[X][X] := minpoly k[X] a
  let q : (inftyValuationSubring k)[X] := minpoly (inftyValuationSubring k) b
  have hpmap : minpoly k⟮X⟯ f = p.map (algebraMap k[X] k⟮X⟯) := by
    rw [← ha]
    exact minpoly.isIntegrallyClosed_eq_field_fractions k⟮X⟯ K
      (Algebra.IsIntegral.isIntegral a)
  have hqmap : minpoly k⟮X⟯ f =
      q.map (algebraMap (inftyValuationSubring k) k⟮X⟯) := by
    rw [← hb]
    exact minpoly.isIntegrallyClosed_eq_field_fractions k⟮X⟯ K
      (Algebra.IsIntegral.isIntegral b)
  have hpcoeff : ∀ i, p.coeff i ∈ Set.range (Polynomial.C : k →+* k[X]) := by
    intro i
    let c := p.coeff i
    have hcval : RatFunc.inftyValuation k (algebraMap k[X] k⟮X⟯ c) ≤ 1 := by
      have hc : algebraMap k[X] k⟮X⟯ c =
          algebraMap (inftyValuationSubring k) k⟮X⟯ (q.coeff i) := by
        have hc' := congrArg (fun r : k⟮X⟯[X] => r.coeff i) (hpmap.symm.trans hqmap)
        simpa [p, q, c] using hc'
      rw [hc]
      exact (q.coeff i).property
    by_cases hc0 : c = 0
    · refine ⟨0, ?_⟩
      change Polynomial.C 0 = c
      simp [hc0]
    have hdeg : c.natDegree = 0 := by
      rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation.polynomial (F := k) hc0,
        ← WithZero.exp_zero, WithZero.exp_le_exp] at hcval
      omega
    exact ⟨c.coeff 0, (Polynomial.eq_C_of_natDegree_eq_zero hdeg).symm⟩
  have hprange : p ∈ (Polynomial.mapRingHom (Polynomial.C : k →+* k[X])).range := by
    rw [Polynomial.mem_map_range]
    exact hpcoeff
  obtain ⟨P, hP⟩ := hprange
  have hP0 : P ≠ 0 := by
    intro hP0
    rw [hP0, map_zero] at hP
    have hpmonic : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral a)
    exact hpmonic.ne_zero hP.symm
  refine ⟨P, hP0, ?_⟩
  have hroot : Polynomial.aeval a p = 0 := minpoly.aeval _ _
  rw [← hP] at hroot
  change Polynomial.aeval a (P.map (Polynomial.C : k →+* k[X])) = 0 at hroot
  calc
    Polynomial.aeval f P = Polynomial.aeval f
        (P.map (Polynomial.C : k →+* k[X])) := by
      symm
      exact Polynomial.aeval_map_algebraMap k[X] f P
    _ = algebraMap (ringOfIntegers k K) K
        (Polynomial.aeval a (P.map (Polynomial.C : k →+* k[X]))) := by
      rw [← ha]
      symm
      simp
    _ = 0 := by rw [hroot, map_zero]

theorem ell_zero [IsFullConstantField k K] : ell k K (0 : DivisorA k K) = 1 := by
  let φ : k →ₗ[k] RRspace k K (0 : DivisorA k K) :=
    { toFun := fun c => ⟨algebraMap k K c, by
        intro v
        simpa using placeValuation_algebraMap_le_one k K v c⟩
      map_add' := fun x y => Subtype.ext (map_add (algebraMap k K) x y)
      map_smul' := fun c x => Subtype.ext (by simp [Algebra.smul_def]) }
  have hφ : Function.Bijective φ := by
    constructor
    · intro c d hcd
      apply (algebraMap k K).injective
      exact congrArg Subtype.val hcd
    · intro f
      have hfalg : IsAlgebraic k (f : K) := by
        apply isAlgebraic_of_placeValuation_le_one k K f
        intro v
        simpa [memRRspace] using f.property v
      obtain ⟨c, hc⟩ := IsFullConstantField.algebraic_mem
        (k := k) (K := K) (f : K) hfalg
      refine ⟨c, Subtype.ext ?_⟩
      exact hc.symm
  let e : k ≃ₗ[k] RRspace k K (0 : DivisorA k K) := LinearEquiv.ofBijective φ hφ
  change Module.finrank k (RRspace k K (0 : DivisorA k K)) = 1
  rw [← e.finrank_eq]
  exact Module.finrank_self k

instance finiteDimensional_RRspace (D : DivisorA k K) :
    FiniteDimensional k (RRspace k K D) := by
  exact finiteDimensional_RRspace_aux k K D

/-- Rank-nullity for an inclusion of Riemann–Roch spaces. -/
theorem finrankRRspaceDiff_add_ell {D D' : DivisorA k K} (h : D ≤ D') :
    finrankRRspaceDiff k K D D' + ell k K D = ell k K D' := by
  let : AddCommGroup (RRspace k K D') := Submodule.addCommGroup _
  let : Module k (RRspace k K D') := Submodule.module _
  rw [finrankRRspaceDiff, ell, ell,
    ← (Submodule.comapSubtypeEquivOfLe (RRspace_mono k K h)).finrank_eq]
  exact Submodule.finrank_quotient_add_finrank _

theorem ell_le [IsFullConstantField k K] (D : DivisorA k K) :
    (ell k K D : ℤ) ≤ deg k K (D ⊔ 0) + 1 := by
  let E := D ⊔ 0
  have h0E : (0 : DivisorA k K) ≤ E := le_sup_right
  have hDE : D ≤ E := le_sup_left
  have hdegE : 0 ≤ deg k K E := deg_nonneg k K h0E
  have hq := finrank_RRspace_quotient_le k K h0E
  have hsum := finrankRRspaceDiff_add_ell k K h0E
  have hmono : ell k K D ≤ ell k K E := by
    exact Submodule.finrank_mono (RRspace_mono k K hDE)
  rw [ell_zero k K] at hsum
  have htoNat : ((deg k K E).toNat : ℤ) = deg k K E := Int.toNat_of_nonneg hdegE
  have hqZ : (finrankRRspaceDiff k K 0 E : ℤ) ≤
      ((deg k K (E - 0)).toNat : ℤ) := by exact_mod_cast hq
  simp only [sub_zero] at hqZ
  rw [htoNat] at hqZ
  change (ell k K D : ℤ) ≤ deg k K E + 1
  omega

theorem ell_le_nonneg [IsFullConstantField k K] {D : DivisorA k K} (hD : 0 ≤ D) :
    (ell k K D : ℤ) ≤ deg k K D + 1 := by
  simpa [sup_eq_left.mpr hD] using ell_le k K D

theorem defect_mono {D D' : DivisorA k K} (h : D ≤ D') :
    deg k K D - ell k K D ≤ deg k K D' - ell k K D' := by
  have hdeg : 0 ≤ deg k K (D' - D) :=
    deg_nonneg k K ((le_iff_sub_effective k K).mp h)
  have hq := finrank_RRspace_quotient_le k K h
  have hsum := finrankRRspaceDiff_add_ell k K h
  have htoNat : ((deg k K (D' - D)).toNat : ℤ) = deg k K (D' - D) :=
    Int.toNat_of_nonneg hdeg
  have hqZ : (finrankRRspaceDiff k K D D' : ℤ) ≤
      ((deg k K (D' - D)).toNat : ℤ) := by exact_mod_cast hq
  rw [deg_sub] at htoNat
  rw [deg_sub] at hqZ
  rw [htoNat] at hqZ
  omega

end FunctionField.Chart
