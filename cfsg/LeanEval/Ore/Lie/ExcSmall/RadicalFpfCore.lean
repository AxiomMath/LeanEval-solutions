module

public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Tactic.Abel

/-!
# Graded-unipotent core of `RadicalFpf`

Abstract statement: `V = ι →₀ K` graded by `φ : ι → ℤ`; `z` scales the degree-`d` part by `lam ^ d`,
`b` is a unipotent degree-preserving operator and `n` commutes with `c = z * b`.  Then every matrix
entry of `n` of shift `h` vanishes as soon as `lam ^ h ≠ 1`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcSmall.Fpf

open Finsupp

variable {ι K : Type*} [Field K]

open Classical in
/-- Projection onto the degree-`d` coordinates. -/
@[expose] def proj (K : Type*) [Field K] (φ : ι → ℤ) (d : ℤ) : Module.End K (ι →₀ K) where
  toFun x := x.filter (fun a => φ a = d)
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

theorem proj_apply (φ : ι → ℤ) (d : ℤ) (x : ι →₀ K) (a : ι) :
    proj K φ d x a = if φ a = d then x a else 0 := by
  classical
  simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.filter_apply]

theorem lin_ext {M : Type*} [AddCommMonoid M] [Module K M] {f g : (ι →₀ K) →ₗ[K] M}
    (h : ∀ i, f (single i 1) = g (single i 1)) : f = g :=
  Finsupp.lhom_ext fun a b => by
    rw [← Finsupp.smul_single_one, map_smul, map_smul, h]

theorem proj_single (φ : ι → ℤ) (d : ℤ) (i : ι) :
    proj K φ d (single i 1) = if φ i = d then single i 1 else 0 := by
  ext a
  rw [proj_apply]
  by_cases h : φ i = d
  · by_cases ha : a = i
    · subst ha; simp [h]
    · simp [h, Finsupp.single_apply, Ne.symm ha]
  · by_cases ha : a = i
    · subst ha; simp [h]
    · simp [h, Finsupp.single_apply, Ne.symm ha]

theorem proj_eq_of_mem_supported (φ : ι → ℤ) (d e : ℤ) {x : ι →₀ K}
    (hx : x ∈ Finsupp.supported K K {a | φ a = e}) :
    proj K φ d x = if e = d then x else 0 := by
  ext a
  rw [proj_apply]
  have hxa : x a ≠ 0 → φ a = e := fun h =>
    (Finsupp.mem_supported K x).1 hx (Finsupp.mem_support_iff.2 h)
  by_cases h : e = d
  · subst h
    by_cases ha : φ a = e
    · simp [ha]
    · have : x a = 0 := by_contra fun h' => ha (hxa h')
      simp [ha, this]
  · rw [if_neg h, Finsupp.zero_apply]
    by_cases ha : φ a = d
    · have : x a = 0 := by_contra fun h' => h ((hxa h').symm.trans ha)
      simp [ha, this]
    · simp [ha]

/-- A degree-preserving operator commutes with the projections. -/
theorem proj_comm (φ : ι → ℤ) (f : Module.End K (ι →₀ K))
    (hf : ∀ i, f (single i 1) ∈ Finsupp.supported K K {a | φ a = φ i}) (d : ℤ) :
    proj K φ d * f = f * proj K φ d := by
  refine lin_ext fun i => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, proj_eq_of_mem_supported φ d _ (hf i),
    proj_single]
  by_cases h : φ i = d <;> simp [h]

theorem proj_scale (φ : ι → ℤ) (z : Module.End K (ι →₀ K)) (lam : Kˣ)
    (hz : ∀ i, z (single i 1) = ((lam ^ φ i : Kˣ) : K) • single i 1) (d : ℤ) :
    z * proj K φ d = ((lam ^ d : Kˣ) : K) • proj K φ d := by
  refine lin_ext fun i => ?_
  rw [Module.End.mul_apply, LinearMap.smul_apply, proj_single]
  by_cases h : φ i = d
  · simp [h, hz]
  · simp [h]

theorem proj_scale' (φ : ι → ℤ) (z : Module.End K (ι →₀ K)) (lam : Kˣ)
    (hz : ∀ i, z (single i 1) = ((lam ^ φ i : Kˣ) : K) • single i 1) (d : ℤ) :
    proj K φ d * z = ((lam ^ d : Kˣ) : K) • proj K φ d := by
  refine lin_ext fun i => ?_
  rw [Module.End.mul_apply, LinearMap.smul_apply, hz, map_smul, proj_single]
  by_cases h : φ i = d
  · simp [h]
  · simp [h]

theorem ring_lemma {R : Type*} [Ring R] [Algebra K R] (A b : R) (μ : K) (hμ : μ ≠ 1)
    (key2 : A * b = μ • (b * A)) (hbu : ∃ N : ℕ, (b - 1) ^ N = 0) : A = 0 := by
  have hstep : A * (b - 1) = (μ • b - 1) * A := by
    rw [mul_sub, mul_one, key2, sub_mul, one_mul, smul_mul_assoc]
  have key3 : ∀ k : ℕ, A * (b - 1) ^ k = (μ • b - 1) ^ k * A := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', ← mul_assoc, hstep, mul_assoc, ih, mul_assoc]
  obtain ⟨N, hN⟩ := hbu
  have hunit : IsUnit (μ • b - 1) := by
    have e : μ • b - 1 = (μ - 1) • (1 : R) + μ • (b - 1) := by
      rw [sub_smul, smul_sub, one_smul]; abel
    rw [e, add_comm]
    refine IsNilpotent.isUnit_add_right_of_commute ?_ ?_ ?_
    · exact ⟨N, by rw [smul_pow, hN, smul_zero]⟩
    · rw [Algebra.smul_def, mul_one]
      exact (Ne.isUnit (sub_ne_zero.2 hμ)).map (algebraMap K R)
    · exact ((Commute.one_right _).smul_right _).smul_left _
  have := key3 N
  rw [hN, mul_zero] at this
  exact ((hunit.pow N).mul_right_eq_zero).1 this.symm

theorem core_vanish (φ : ι → ℤ) (z b n : Module.End K (ι →₀ K)) (lam : Kˣ)
    (hz : ∀ i, z (single i 1) = ((lam ^ φ i : Kˣ) : K) • single i 1)
    (hb : ∀ i, b (single i 1) ∈ Finsupp.supported K K {a | φ a = φ i})
    (hbu : ∃ N : ℕ, (b - 1) ^ N = 0)
    (hcomm : (z * b) * n = n * (z * b)) (h : ℤ) (hh : ((lam ^ h : Kˣ) : K) ≠ 1) :
    ∀ i a, φ a = φ i + h → n (single i 1) a = 0 := by
  intro i a ha
  set e := φ i
  set A : Module.End K (ι →₀ K) := proj K φ (e + h) * n * proj K φ e with hA
  have hbP := proj_comm φ b hb
  have hzP := proj_scale φ z lam hz
  have hzP' := proj_scale' φ z lam hz
  set μ : K := ((lam ^ h : Kˣ) : K)
  have key : ((lam ^ (e + h) : Kˣ) : K) • (b * A) = ((lam ^ e : Kˣ) : K) • (A * b) := by
    have h1 : proj K φ (e + h) * ((z * b) * n) * proj K φ e =
        ((lam ^ (e + h) : Kˣ) : K) • (b * A) := by
      calc proj K φ (e + h) * ((z * b) * n) * proj K φ e
          = (proj K φ (e + h) * z) * b * n * proj K φ e := by simp only [mul_assoc]
        _ = ((lam ^ (e + h) : Kˣ) : K) • (proj K φ (e + h) * b * n * proj K φ e) := by
            rw [hzP']; simp only [smul_mul_assoc]
        _ = ((lam ^ (e + h) : Kˣ) : K) • (b * A) := by
            rw [hbP (e + h)]; simp only [hA, mul_assoc]
    have h2 : proj K φ (e + h) * (n * (z * b)) * proj K φ e =
        ((lam ^ e : Kˣ) : K) • (A * b) := by
      calc proj K φ (e + h) * (n * (z * b)) * proj K φ e
          = proj K φ (e + h) * n * z * (b * proj K φ e) := by simp only [mul_assoc]
        _ = proj K φ (e + h) * n * z * (proj K φ e * b) := by rw [hbP e]
        _ = proj K φ (e + h) * n * (z * proj K φ e) * b := by simp only [mul_assoc]
        _ = ((lam ^ e : Kˣ) : K) • (A * b) := by
            rw [hzP e]; simp only [hA, mul_smul_comm, smul_mul_assoc, mul_assoc]
    rw [← h1, ← h2, hcomm]
  have hμ : ((lam ^ (e + h) : Kˣ) : K) = ((lam ^ e : Kˣ) : K) * μ := by
    simp [μ, zpow_add]
  have key2 : A * b = μ • (b * A) := by
    rw [hμ, mul_smul] at key
    exact (smul_right_injective _ (Units.ne_zero (lam ^ e))) key.symm
  have hA0 : A = 0 := ring_lemma (K := K) A b μ hh key2 hbu
  have := congrArg (fun f => f (single i 1) a) hA0
  simp only [hA, Module.End.mul_apply, LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply,
    proj_single, if_true, proj_apply, ha, show φ i = e from rfl] at this
  simpa using this

end CFSG.LeanEval.Ore.ExcSmall.Fpf
