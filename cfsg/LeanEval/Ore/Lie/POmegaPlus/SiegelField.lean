module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Field-theoretic core of `exists_siegelRegular`
-/

public section

namespace CFSG.LeanEval.Ore

open Polynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Fintype K] [Finite L]

/-- Kernel of an intertwiner is an ideal. -/
theorem intertwiner_ker (g : Lˣ) (hg : ∀ x : Lˣ, x ∈ Subgroup.zpowers g)
    (X : L →ₗ[K] L) (hX : ∀ x, (g : L) * X ((g : L) * x) = X x) (v : L) (hv : X v = 0) (hv0 : v ≠ 0) :
    X = 0 := by
  have hstep : ∀ y, X y = 0 → X ((g : L) * y) = 0 := by
    intro y hy
    have := hX y
    rw [hy] at this
    exact (mul_eq_zero.mp this).resolve_left g.ne_zero
  have hstep' : ∀ y, X y = 0 → X ((g⁻¹ : Lˣ) * y) = 0 := by
    intro y hy
    have := hX ((g⁻¹ : Lˣ) * y)
    rw [← mul_assoc, show (g : L) * ((g⁻¹ : Lˣ) : L) = 1 from by simp, one_mul, hy, mul_zero] at this
    exact this.symm
  have hz : ∀ k : ℤ, ∀ y, X y = 0 → X (((g ^ k : Lˣ) : L) * y) = 0 := by
    intro k
    induction k using Int.induction_on with
    | zero => intro y hy; simpa using hy
    | succ k ih =>
      intro y hy
      have e : ((g ^ ((k : ℤ) + 1) : Lˣ) : L) * y = (g : L) * (((g ^ (k : ℤ) : Lˣ) : L) * y) := by
        rw [zpow_add_one, Units.val_mul]; ring
      rw [e]; exact hstep _ (ih y hy)
    | pred k ih =>
      intro y hy
      have e : ((g ^ (-(k : ℤ) - 1) : Lˣ) : L) * y =
          ((g⁻¹ : Lˣ) : L) * (((g ^ (-(k : ℤ)) : Lˣ) : L) * y) := by
        rw [zpow_sub_one, Units.val_mul]; ring
      rw [e]; exact hstep' _ (ih y hy)
  ext w
  by_cases hw : w = 0
  · subst hw; simp
  · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
      (hg (Units.mk0 (w * v⁻¹) (mul_ne_zero hw (inv_ne_zero hv0))))
    have := hz k v hv
    rw [hk] at this
    simpa [mul_assoc, inv_mul_cancel₀ hv0] using this



/-- Frobenius powers of a generator are distinct. -/
theorem frob_pow_injOn (g : Lˣ) (hg : ∀ x : Lˣ, x ∈ Subgroup.zpowers g) :
    Set.InjOn (fun i : ℕ => ((FiniteField.frobeniusAlgHom K L) ^ i) (g : L))
      (Set.Iio (Module.finrank K L)) := by
  intro i hi j hj hij
  simp only at hij
  have hφ : (FiniteField.frobeniusAlgHom K L) ^ i = (FiniteField.frobeniusAlgHom K L) ^ j := by
    ext x
    by_cases hx : x = 0
    · subst hx; simp
    · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 x hx))
      have hk' : (g : L) ^ k = x := by
        have := congrArg (fun u : Lˣ => (u : L)) hk
        simpa using this
      rw [← hk']
      simp only [map_zpow₀]
      rw [hij]
  have hi' : i ∈ Set.Iio (orderOf (FiniteField.frobeniusAlgHom K L)) := by
    rw [FiniteField.orderOf_frobeniusAlgHom]; exact hi
  have hj' : j ∈ Set.Iio (orderOf (FiniteField.frobeniusAlgHom K L)) := by
    rw [FiniteField.orderOf_frobeniusAlgHom]; exact hj
  exact pow_injOn_Iio_orderOf hi' hj' hφ

theorem no_intertwiner (g : Lˣ) (hg : ∀ x : Lˣ, x ∈ Subgroup.zpowers g)
    (hneg : ∀ i < Module.finrank K L,
      ((FiniteField.frobeniusAlgHom K L) ^ i) (g : L) * (g : L) ≠ 1)
    (X : L →ₗ[K] L) (hX : ∀ x, (g : L) * X ((g : L) * x) = X x) : X = 0 := by
  by_contra hX0
  have hker : ∀ v, X v = 0 → v = 0 := fun v hv => by
    by_contra hv0; exact hX0 (intertwiner_ker g hg X hX v hv hv0)
  have hinj : Function.Injective X := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']; exact hker
  haveI : Module.Finite K L := Module.Finite.of_finite
  have hsurj : Function.Surjective X := Finite.injective_iff_surjective.mp hinj
  obtain ⟨x1, hx1⟩ := hsurj 1
  have hg0 : (g : L) ≠ 0 := g.ne_zero
  have hmono : ∀ x, X ((g : L) * x) = (g : L)⁻¹ * X x := by
    intro x
    calc X ((g : L) * x) = (g : L)⁻¹ * ((g : L) * X ((g : L) * x)) :=
          (inv_mul_cancel_left₀ hg0 _).symm
      _ = (g : L)⁻¹ * X x := by rw [hX x]
  have hpow : ∀ (m : ℕ) (x : L), X ((g : L) ^ m * x) = ((g : L)⁻¹) ^ m * X x := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      have : (g : L) ^ (m + 1) * x = (g : L) ^ m * ((g : L) * x) := by ring
      rw [this, ih, hmono]; ring
  have hpoly : ∀ (p : K[X]) (x : L), X (Polynomial.aeval (g : L) p * x) =
      Polynomial.aeval ((g : L)⁻¹) p * X x := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => intro x; simp only [map_add, add_mul, hp, hq]
    | monomial m a =>
      intro x
      simp only [Polynomial.aeval_monomial]
      have : algebraMap K L a * (g : L) ^ m * x = a • ((g : L) ^ m * x) := by
        rw [Algebra.smul_def]; ring
      rw [this, map_smul, hpow, Algebra.smul_def]; ring
  have hmin : Polynomial.aeval ((g : L)⁻¹) (minpoly K (g : L)) = 0 := by
    have h := hpoly (minpoly K (g : L)) x1
    rw [minpoly.aeval, zero_mul, map_zero, hx1, mul_one] at h
    exact h.symm
  classical
  set φ := FiniteField.frobeniusAlgHom K L with hφ
  set f := minpoly K (g : L) with hf
  have hf0 : f ≠ 0 := minpoly.ne_zero (IsIntegral.of_finite K _)
  have hroot : ∀ y : L, Polynomial.aeval y f = 0 → y ∈ (f.aroots L).toFinset := by
    intro y hy
    rw [Multiset.mem_toFinset, Polynomial.mem_aroots]; exact ⟨hf0, hy⟩
  have hroot1 : ∀ i : ℕ, (φ ^ i) (g : L) ∈ (f.aroots L).toFinset := by
    intro i
    apply hroot
    rw [Polynomial.aeval_algHom_apply, hf, minpoly.aeval, map_zero]
  have hroot2 : (g : L)⁻¹ ∈ (f.aroots L).toFinset := hroot _ hmin
  set n := Module.finrank K L with hn
  let S : Finset L := (Finset.range n).image (fun i => (φ ^ i) (g : L)) ∪ {(g : L)⁻¹}
  have hSsub : S ⊆ (f.aroots L).toFinset := by
    intro y hy
    rcases Finset.mem_union.mp hy with h | h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
      exact hroot1 i
    · rw [Finset.mem_singleton.mp h]; exact hroot2
  have himg : ((Finset.range n).image (fun i => (φ ^ i) (g : L))).card = n := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    exact frob_pow_injOn g hg (by simpa using hi) (by simpa using hj) hij
  have hnot : (g : L)⁻¹ ∉ (Finset.range n).image (fun i => (φ ^ i) (g : L)) := by
    intro h
    obtain ⟨i, hi, hie⟩ := Finset.mem_image.mp h
    apply hneg i (Finset.mem_range.mp hi)
    rw [hie]; exact inv_mul_cancel₀ hg0
  have hScard : S.card = n + 1 := by
    simp only [S]
    rw [Finset.card_union_of_disjoint, himg, Finset.card_singleton]
    exact Finset.disjoint_singleton_right.mpr hnot
  have hle : (f.aroots L).toFinset.card ≤ n := by
    calc (f.aroots L).toFinset.card ≤ Multiset.card (f.aroots L) := Multiset.toFinset_card_le _
      _ ≤ (f.map (algebraMap K L)).natDegree := Polynomial.card_roots' _
      _ = f.natDegree := Polynomial.natDegree_map _
      _ ≤ n := minpoly.natDegree_le _
  have := Finset.card_le_card hSsub
  omega

end CFSG.LeanEval.Ore
