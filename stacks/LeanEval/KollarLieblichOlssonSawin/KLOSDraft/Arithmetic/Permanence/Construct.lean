module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertianDef
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Permanence.Spec
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.FieldTheory.SeparableClosure
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Permanence.Gauss

set_option maxSynthPendingDepth 3

/-!
# The auxiliary polynomial attached to `g` (proof of [FJ08, Cor. 12.2.3])
-/

@[expose] public noncomputable section

open Polynomial
open scoped RatFunc

namespace KLOS

attribute [local instance] Polynomial.algebra

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem finrank_ratFunc [Module.Finite k K] :
    Module.finrank (RatFunc k) (RatFunc K) = Module.finrank k K := by
  have : Algebra.IsAlgebraic k K := Algebra.IsAlgebraic.of_finite k K
  exact RatFunc.finrank_ratFunc_ratFunc k K

theorem finite_ratFunc [Module.Finite k K] : Module.Finite (RatFunc k) (RatFunc K) :=
  Module.finite_of_finrank_pos (by rw [finrank_ratFunc]; exact Module.finrank_pos)

theorem algebraMap_ratFunc_comm (p : Polynomial k) :
    algebraMap (RatFunc k) (RatFunc K) (algebraMap (Polynomial k) (RatFunc k) p) =
      algebraMap (Polynomial K) (RatFunc K) (p.map (algebraMap k K)) := by
  rw [← IsScalarTower.algebraMap_apply (Polynomial k) (RatFunc k) (RatFunc K),
    IsScalarTower.algebraMap_apply (Polynomial k) (Polynomial K) (RatFunc K)]
  rfl

theorem algebraMap_ratFunc_comp :
    (algebraMap (RatFunc k) (RatFunc K)).comp (algebraMap k (RatFunc k)) =
      (algebraMap K (RatFunc K)).comp (algebraMap k K) := by
  ext a
  have h := algebraMap_ratFunc_comm (K := K) (Polynomial.C a)
  simp only [RingHom.comp_apply]
  rw [IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k) a,
    IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K) (algebraMap k K a)]
  simpa [Polynomial.algebraMap_eq] using h

theorem isSeparable_algebraMap_ratFunc [Algebra.IsSeparable k K] (c : K) :
    IsSeparable (RatFunc k) (algebraMap K (RatFunc K) c) := by
  have hp : (minpoly k c).Separable := Algebra.IsSeparable.isSeparable k c
  have hx : Polynomial.aeval (algebraMap K (RatFunc K) c)
      ((minpoly k c).map (algebraMap k (RatFunc k))) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, algebraMap_ratFunc_comp,
      ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  exact (hp.map).of_dvd (minpoly.dvd _ _ hx)

theorem isSeparable_ratFunc [Algebra.IsSeparable k K] :
    Algebra.IsSeparable (RatFunc k) (RatFunc K) := by
  rw [← separableClosure.eq_top_iff]
  rw [eq_top_iff]
  intro z _
  have hX : algebraMap (Polynomial K) (RatFunc K) Polynomial.X ∈ separableClosure (RatFunc k) (RatFunc K) := by
    rw [mem_separableClosure_iff]
    have := algebraMap_ratFunc_comm (K := K) (Polynomial.X : Polynomial k)
    simp only [Polynomial.map_X] at this
    rw [← this]
    exact isSeparable_algebraMap _
  have hP : ∀ p : Polynomial K, algebraMap (Polynomial K) (RatFunc K) p ∈
      separableClosure (RatFunc k) (RatFunc K) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      refine mul_mem ?_ (pow_mem hX n)
      rw [mem_separableClosure_iff]
      have : algebraMap (Polynomial K) (RatFunc K) (Polynomial.C a) = algebraMap K (RatFunc K) a := by
        rw [IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K) a]; rfl
      rw [this]
      exact isSeparable_algebraMap_ratFunc a
  rw [← RatFunc.num_div_denom z]
  exact div_mem (hP _) (hP _)

theorem exists_construction [Module.Finite k K] [Algebra.IsSeparable k K]
    (g : (Polynomial K)[X]) (hirr : Irreducible g) (hdeg : 0 < g.natDegree)
    (hsep : (g.map (algebraMap (Polynomial K) (RatFunc K))).Separable) :
    ∃ (f : (Polynomial k)[X]) (D : Polynomial K) (P : (Polynomial K)[X]),
      Irreducible f ∧ f.natDegree = g.natDegree * Module.finrank k K ∧
      (f.map (algebraMap (Polynomial k) (RatFunc k))).Separable ∧ D ≠ 0 ∧
      g ∣ homogenization f D P := by
  have hgprim : g.IsPrimitive := hirr.isPrimitive hdeg.ne'
  set gL := g.map (algebraMap (Polynomial K) (RatFunc K)) with hgL
  have hgLirr : Irreducible gL :=
    (hgprim.irreducible_iff_irreducible_map_fraction_map).mp hirr
  have hgLdeg : gL.natDegree = g.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ _) g
  haveI : Fact (Irreducible gL) := ⟨hgLirr⟩
  let E := AdjoinRoot gL
  letI instKE : Algebra (RatFunc K) E := inferInstance
  letI instkE : Algebra (RatFunc k) E := inferInstance
  let pb := AdjoinRoot.powerBasis hgLirr.ne_zero
  haveI : Module.Finite (RatFunc K) E := pb.finite
  have hLE : Module.finrank (RatFunc K) E = g.natDegree := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hgLdeg]
  haveI := finite_ratFunc (k := k) (K := K)
  haveI := isSeparable_ratFunc (k := k) (K := K)
  haveI : Algebra.IsAlgebraic (RatFunc K) E := Algebra.IsAlgebraic.of_finite _ _
  haveI : Algebra.IsSeparable (RatFunc K) E := by
    have hx : IsSeparable (RatFunc K) (AdjoinRoot.root gL) := by
      unfold IsSeparable
      rw [AdjoinRoot.minpoly_root hgLirr.ne_zero]
      exact hsep.mul_unit (Polynomial.isUnit_C.mpr
        (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hgLirr.ne_zero)).isUnit)
    rw [← separableClosure.eq_top_iff, eq_top_iff,
      ← (IntermediateField.adjoin_eq_top_iff).mpr (AdjoinRoot.adjoinRoot_eq_top (f := gL)),
      IntermediateField.adjoin_simple_le_iff]
    exact (mem_separableClosure_iff).2 hx
  haveI : Module.Finite (RatFunc k) E := Module.Finite.trans (RatFunc K) E
  haveI : Algebra.IsSeparable (RatFunc k) E := Algebra.IsSeparable.trans (RatFunc k) (RatFunc K) E
  haveI : Module.Free (RatFunc K) E := Module.Free.of_divisionRing _ _
  haveI : Module.Free (RatFunc k) (RatFunc K) := Module.Free.of_divisionRing _ _
  have hFE : Module.finrank (RatFunc k) E = g.natDegree * Module.finrank k K := by
    rw [← Module.finrank_mul_finrank (RatFunc k) (RatFunc K) E, hLE, finrank_ratFunc, mul_comm]
  obtain ⟨z, hz⟩ := Field.exists_primitive_element (RatFunc k) E
  have hmdeg := (Field.primitive_element_iff_minpoly_natDegree_eq (RatFunc k) z).mp hz
  set m := minpoly (RatFunc k) z with hm
  have hm_irr : Irreducible m := minpoly.irreducible (IsIntegral.of_finite _ z)
  have hm_sep : m.Separable := Algebra.IsSeparable.isSeparable _ z
  obtain ⟨f, hfprim, u, hu, hfu⟩ :=
    exists_primitive_scalar_multiple (R := Polynomial k) (F := RatFunc k) m hm_irr.ne_zero
  have hCu : IsUnit (Polynomial.C u) := Polynomial.isUnit_C.mpr hu.isUnit
  have hfmap_irr : Irreducible (f.map (algebraMap (Polynomial k) (RatFunc k))) := by
    rw [hfu]; exact (irreducible_isUnit_mul hCu).mpr hm_irr
  have hfirr : Irreducible f :=
    (hfprim.irreducible_iff_irreducible_map_fraction_map).mpr hfmap_irr
  have hfdeg : f.natDegree = m.natDegree := by
    have h1 := Polynomial.natDegree_map_eq_of_injective
      (IsFractionRing.injective (Polynomial k) (RatFunc k)) f
    rw [hfu, Polynomial.natDegree_C_mul hu] at h1
    exact h1.symm
  have hfsep : (f.map (algebraMap (Polynomial k) (RatFunc k))).Separable := by
    rw [hfu, mul_comm]; exact hm_sep.mul_unit hCu
  have hfz : Polynomial.aeval z (f.map (algebraMap (Polynomial k) (RatFunc k))) = 0 := by
    have h1 : Polynomial.aeval z m = 0 := minpoly.aeval _ z
    have h2 := congrArg (Polynomial.aeval (R := RatFunc k) z) hfu
    rw [map_mul, h1, mul_zero] at h2
    exact h2
  obtain ⟨Pl, hPl⟩ : ∃ Pl, AdjoinRoot.mk gL Pl = z := AdjoinRoot.mk_surjective z
  obtain ⟨D, hDmem, hPD⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors (Polynomial K)) Pl
  set P := IsLocalization.integerNormalization (nonZeroDivisors (Polynomial K)) Pl with hP
  have hD0 : D ≠ 0 := nonZeroDivisors.ne_zero hDmem
  refine ⟨f, D, P, hfirr, by rw [hfdeg, hmdeg, hFE], hfsep, hD0, ?_⟩
  set δ : E := algebraMap (RatFunc K) E (algebraMap (Polynomial K) (RatFunc K) D) with hδ
  have hmkP : AdjoinRoot.mk gL (P.map (algebraMap (Polynomial K) (RatFunc K))) = δ * z := by
    have hsm : P.map (algebraMap (Polynomial K) (RatFunc K)) =
        Polynomial.C (algebraMap (Polynomial K) (RatFunc K) D) * Pl := by
      rw [hPD]; ext n; simp [Polynomial.coeff_smul, Algebra.smul_def]
    rw [hsm, map_mul, AdjoinRoot.mk_C, hPl]
    rfl
  have hmkH : AdjoinRoot.mk gL ((homogenization f D P).map
      (algebraMap (Polynomial K) (RatFunc K))) = 0 := by
    have hz' := hfz
    rw [Polynomial.aeval_eq_sum_range, Polynomial.natDegree_map_eq_of_injective
      (IsFractionRing.injective _ _)] at hz'
    simp only [homogenization, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, map_sum, map_mul, map_pow, AdjoinRoot.mk_C, hmkP]
    have hterm : ∀ i ∈ Finset.range (f.natDegree + 1),
        (AdjoinRoot.of gL) ((algebraMap (Polynomial K) (RatFunc K))
          ((Polynomial.mapRingHom (algebraMap k K)) (f.coeff i))) *
          (AdjoinRoot.of gL) ((algebraMap (Polynomial K) (RatFunc K)) D) ^ (f.natDegree - i) *
          (δ * z) ^ i =
        δ ^ f.natDegree * ((f.map (algebraMap (Polynomial k) (RatFunc k))).coeff i •  z ^ i) := by
      intro i hi
      have hi' : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 : δ ^ f.natDegree = δ ^ (f.natDegree - i) * δ ^ i := by
        rw [← pow_add]; congr 1; omega
      have h2 : (AdjoinRoot.of gL) ((algebraMap (Polynomial K) (RatFunc K))
          ((Polynomial.mapRingHom (algebraMap k K)) (f.coeff i))) =
          algebraMap (RatFunc k) E (algebraMap (Polynomial k) (RatFunc k) (f.coeff i)) := by
        rw [IsScalarTower.algebraMap_apply (RatFunc k) (RatFunc K) E, algebraMap_ratFunc_comm]
        rfl
      have h3 : (AdjoinRoot.of gL) ((algebraMap (Polynomial K) (RatFunc K)) D) = δ := rfl
      rw [Polynomial.coeff_map, Algebra.smul_def, h2, h1, mul_pow, h3]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hz', mul_zero]
  refine hgprim.dvd_of_fraction_map_dvd_fraction_map (K := RatFunc K) ?_
  exact (AdjoinRoot.mk_eq_zero).mp hmkH

end KLOS

end
