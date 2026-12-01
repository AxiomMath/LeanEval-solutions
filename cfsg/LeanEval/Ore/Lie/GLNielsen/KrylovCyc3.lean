module

public import LeanEval.Ore.Lie.GLNielsen.KrylovCyc2
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Cyclicity from a Krylov-type recurrence: `IsCyc`
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix Polynomial CFSG.LeanEval.Ore.GLCore

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem minpoly_natDegree_ge (E : Matrix ι ι K) (n : ℕ) (hn : 0 < n) (κ : ℕ → ι → K) (ρ : ℕ → K)
    (hrec : ∀ t, t < n → E *ᵥ κ t = κ (t + 1) + ρ t • κ 0)
    (hli : LinearIndependent K (fun t : Fin n => κ t)) : n ≤ (minpoly K E).natDegree := by
  by_contra hlt
  push Not at hlt
  set q := minpoly K E with hq
  set d := q.natDegree with hd
  have hqm : q.Monic := minpoly.monic (Matrix.isIntegral E)
  have hq0 : aeval E q = 0 := minpoly.aeval K E
  set W : ℕ → Submodule K (ι → K) := fun i =>
    Submodule.span K (Set.image (fun t : Fin n => κ t) {t | t.val < i}) with hW
  have hmono : ∀ i j, i ≤ j → W i ≤ W j := fun i j hij =>
    Submodule.span_mono (Set.image_mono fun t ht => by simp only [Set.mem_setOf_eq] at ht ⊢; omega)
  have hκ : ∀ s, s < n → s < d → κ s ∈ W d := fun s hs hsd =>
    Submodule.subset_span ⟨⟨s, hs⟩, hsd, rfl⟩
  have hflag := krylov_flag E n hn κ ρ hrec
  have hsum : ∑ i ∈ Finset.range (d + 1), q.coeff i • ((E ^ i) *ᵥ κ 0) = 0 := by
    have := congrArg (fun A => A *ᵥ κ 0) hq0
    simp only [Polynomial.aeval_eq_sum_range, Matrix.zero_mulVec, Matrix.sum_mulVec,
      Matrix.smul_mulVec] at this
    exact this
  have hcoef : q.coeff d = 1 := hqm
  have h1 : ∑ i ∈ Finset.range (d + 1), q.coeff i • ((E ^ i) *ᵥ κ 0 - κ i)
      + ∑ i ∈ Finset.range (d + 1), q.coeff i • κ i = 0 := by
    rw [← hsum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_sub]; abel
  rw [Finset.sum_range_succ (fun i => q.coeff i • κ i), hcoef, one_smul] at h1
  have h2 : κ d = -(∑ i ∈ Finset.range (d + 1), q.coeff i • ((E ^ i) *ᵥ κ 0 - κ i))
      - ∑ i ∈ Finset.range d, q.coeff i • κ i := by
    have : κ d - (-(∑ i ∈ Finset.range (d + 1), q.coeff i • ((E ^ i) *ᵥ κ 0 - κ i))
      - ∑ i ∈ Finset.range d, q.coeff i • κ i) = (∑ i ∈ Finset.range (d + 1),
        q.coeff i • ((E ^ i) *ᵥ κ 0 - κ i)) + (∑ i ∈ Finset.range d, q.coeff i • κ i + κ d) := by
      abel
    rw [← sub_eq_zero, this]; exact h1
  have hmem : κ d ∈ W d := by
    rw [h2]
    refine (W d).sub_mem ((W d).neg_mem ((W d).sum_mem fun i hi => (W d).smul_mem _ ?_))
      ((W d).sum_mem fun i hi => (W d).smul_mem _ (hκ i (by have := Finset.mem_range.1 hi; omega)
        (Finset.mem_range.1 hi)))
    have hi' := Finset.mem_range.1 hi
    exact hmono i d (by omega) (hflag i (by omega))
  exact hli.notMem_span_image (s := {t : Fin n | t.val < d}) (x := ⟨d, hlt⟩)
    (by simp) hmem


theorem isCyc_of_krylov (E : Matrix ι ι K) (n : ℕ) (hn : 0 < n) (hcard : Fintype.card ι = n)
    (κ : ℕ → ι → K) (ρ : ℕ → K)
    (hrec : ∀ t, t < n → E *ᵥ κ t = κ (t + 1) + ρ t • κ 0) (hlast : κ n = 0)
    (hli : LinearIndependent K (fun t : Fin n => κ t)) : IsCyc E (recPoly n ρ) := by
  have hz := aeval_recPoly_eq_zero E n hn hcard κ ρ hrec hlast hli
  have hge := minpoly_natDegree_ge E n hn κ ρ hrec hli
  have hmon : (recPoly n ρ).Monic := recPoly_monic n hn ρ
  have hdeg : (recPoly n ρ).natDegree = n := recPoly_natDegree n hn ρ
  have hqm : (minpoly K E).Monic := minpoly.monic (Matrix.isIntegral E)
  have hmin : minpoly K E = recPoly n ρ :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hqm hmon (minpoly.dvd K E hz) (by omega)).symm
  refine ⟨?_, hmin⟩
  have hd := Matrix.minpoly_dvd_charpoly E
  rw [hmin] at hd
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon E.charpoly_monic hd
    (by rw [Matrix.charpoly_natDegree_eq_dim, hcard]; omega)

end CFSG.LeanEval.Ore.GLNielsen
