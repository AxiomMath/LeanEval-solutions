module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Minpoly.Finite
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertianDef

set_option maxSynthPendingDepth 3

/-!
# Specialisation step in the proof that finite extensions of Hilbertian fields are Hilbertian
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- `D ^ n • f(P / D)` as a polynomial over `K[T]`, where `n = deg f`. -/
def homogenization (f : (Polynomial k)[X]) (D : Polynomial K) (P : (Polynomial K)[X]) :
    (Polynomial K)[X] :=
  ∑ i ∈ Finset.range (f.natDegree + 1),
    C ((Polynomial.mapRingHom (algebraMap k K) (f.coeff i)) * D ^ (f.natDegree - i)) * P ^ i

theorem homogenization_map_eval (f : (Polynomial k)[X]) (D : Polynomial K) (P : (Polynomial K)[X])
    (a : k) :
    (homogenization f D P).map (Polynomial.evalRingHom (algebraMap k K a)) =
      ∑ i ∈ Finset.range (f.natDegree + 1),
        C (algebraMap k K ((f.map (Polynomial.evalRingHom a)).coeff i) *
          (D.eval (algebraMap k K a)) ^ (f.natDegree - i)) *
          (P.map (Polynomial.evalRingHom (algebraMap k K a))) ^ i := by
  simp only [homogenization, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.coeff_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Polynomial.eval_map, Polynomial.eval₂_at_apply (algebraMap k K) a]


/-- The specialisation step: if `g` divides the homogenization of `f` at `P / D`, and `f(a, X)` is
irreducible of degree `deg g * [K : k]`, then `g(a, X)` is irreducible. -/
theorem irreducible_specialization [Module.Finite k K]
    (g : (Polynomial K)[X]) (f : (Polynomial k)[X]) (D : Polynomial K) (P : (Polynomial K)[X])
    (hg : 0 < g.natDegree) (hn : f.natDegree = g.natDegree * Module.finrank k K)
    (hdiv : g ∣ homogenization f D P) (a : k)
    (hfa : Irreducible (f.map (Polynomial.evalRingHom a)))
    (hfdeg : (f.map (Polynomial.evalRingHom a)).natDegree = f.natDegree)
    (hD : D.eval (algebraMap k K a) ≠ 0)
    (hgdeg : (g.map (Polynomial.evalRingHom (algebraMap k K a))).natDegree = g.natDegree) :
    Irreducible (g.map (Polynomial.evalRingHom (algebraMap k K a))) := by
  set a' := algebraMap k K a with ha'
  set ga := g.map (Polynomial.evalRingHom a') with hga
  have hga0 : ga ≠ 0 := by
    intro h0; rw [h0] at hgdeg; simp at hgdeg; omega
  have hnu : ¬ IsUnit ga := by
    intro hu; have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  obtain ⟨q, hq, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hga0
  haveI : Fact (Irreducible q) := ⟨hq⟩
  have hHa : q ∣ (homogenization f D P).map (Polynomial.evalRingHom a') :=
    hqd.trans (Polynomial.map_dvd _ hdiv)
  have hy : Polynomial.aeval (AdjoinRoot.root q) ((homogenization f D P).map
      (Polynomial.evalRingHom a')) = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]; exact hHa
  set n := f.natDegree with hn_def
  set fa := f.map (Polynomial.evalRingHom a) with hfa_def
  set Dv : K := D.eval a' with hDv
  set y : AdjoinRoot q := AdjoinRoot.root q with hy_def
  set Pa : AdjoinRoot q := Polynomial.aeval y (P.map (Polynomial.evalRingHom a')) with hPa
  set δ : AdjoinRoot q := algebraMap K (AdjoinRoot q) Dv with hδ
  have hδ0 : δ ≠ 0 := (map_ne_zero_iff _ (algebraMap K (AdjoinRoot q)).injective).mpr hD
  set w : AdjoinRoot q := Pa / δ with hw_def
  have key : δ ^ n * Polynomial.aeval w fa = 0 := by
    rw [Polynomial.aeval_eq_sum_range, hfdeg, Finset.mul_sum]
    rw [homogenization_map_eval] at hy
    simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, ← hn_def, ← hfa_def,
      ← hDv, ← hPa] at hy
    rw [← hy]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : δ ^ n = δ ^ (n - i) * δ ^ i := by rw [← pow_add]; congr 1; omega
    simp only [hw_def, div_pow, Algebra.smul_def, ← hδ]
    rw [h1]
    field_simp
    rw [IsScalarTower.algebraMap_apply k K (AdjoinRoot q)]
    ring
  have hwroot : Polynomial.aeval w fa = 0 :=
    (mul_eq_zero.mp key).resolve_left (pow_ne_zero _ hδ0)
  have hmp := minpoly.eq_of_irreducible hfa hwroot
  have hdegmp : (minpoly k w).natDegree = n := by
    rw [← hmp, Polynomial.natDegree_mul_C (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hfa.ne_zero)), hfdeg]
  have hq0 : q ≠ 0 := hq.ne_zero
  let pb := AdjoinRoot.powerBasis hq0
  haveI : Module.Finite K (AdjoinRoot q) := pb.finite
  haveI : Module.Finite k (AdjoinRoot q) := Module.Finite.trans K (AdjoinRoot q)
  have h1 : n ≤ Module.finrank k (AdjoinRoot q) := hdegmp ▸ minpoly.natDegree_le w
  have h2 : Module.finrank k (AdjoinRoot q) = Module.finrank k K * q.natDegree := by
    rw [← Module.finrank_mul_finrank k K (AdjoinRoot q), pb.finrank, AdjoinRoot.powerBasis_dim]
  have hpos : 0 < Module.finrank k K := Module.finrank_pos
  have h3 : g.natDegree ≤ q.natDegree := by
    by_contra hlt
    push Not at hlt
    have : Module.finrank k K * q.natDegree < n := by
      rw [hn]; nlinarith
    omega
  obtain ⟨c, hc⟩ := hqd
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hga0 hc
  have hdc : ga.natDegree = q.natDegree + c.natDegree := by
    rw [hc]; exact Polynomial.natDegree_mul hq0 hc0
  have hcdeg : c.natDegree = 0 := by omega
  have hcC := Polynomial.eq_C_of_natDegree_eq_zero hcdeg
  have hc0' : c.coeff 0 ≠ 0 := by intro h; rw [h] at hcC; simp at hcC; exact hc0 hcC
  rw [hc, hcC]
  exact (irreducible_mul_isUnit (Polynomial.isUnit_C.mpr (Ne.isUnit hc0'))).mpr hq

end KLOS

end
