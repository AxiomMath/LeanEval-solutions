module

public import LeanEval.AbsoluteProfiniteRigidity.Basic
public import LeanEval.AbsoluteProfiniteRigidity.Eisenstein
public import LeanEval.AbsoluteProfiniteRigidity.EisensteinEuclidean
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# `PSL(2, ℤ[ω])` is finitely generated (node FG)

Main result: `fg_Γ`. Elementary matrices over the Euclidean ring `ℤ[ω]` (node E1, via
`exists_euclid_norm`) generate `SL(2, ℤ[ω])`, hence `PSL(2, ℤ[ω])`; see `closure_eq_top`.
Reference: Bridson–McReynolds–Reid–Spitler, Ann. of Math. 192 (2020).
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission

section Gen

open Matrix

variable {R : Type*} [CommRing R]

/-- Upper elementary matrix. -/
def E12 (r : R) : SpecialLinearGroup (Fin 2) R := ⟨!![1, r; 0, 1], by simp [det_fin_two]⟩

/-- Lower elementary matrix. -/
def E21 (r : R) : SpecialLinearGroup (Fin 2) R := ⟨!![1, 0; r, 1], by simp [det_fin_two]⟩

/-- `E12` is additive in its argument. -/
theorem E12_add (r s : R) : E12 (r + s) = E12 r * E12 s := by
  apply Subtype.ext; rw [Matrix.SpecialLinearGroup.coe_mul]; simp [E12, Matrix.mul_fin_two, add_comm]

/-- `E21` is additive in its argument. -/
theorem E21_add (r s : R) : E21 (r + s) = E21 r * E21 s := by
  apply Subtype.ext; rw [Matrix.SpecialLinearGroup.coe_mul]; simp [E21, Matrix.mul_fin_two, add_comm]

/-- `E12 0` is the identity. -/
theorem E12_zero : E12 (0 : R) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [E12]

/-- `E21 0` is the identity. -/
theorem E21_zero : E21 (0 : R) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [E21]

/-- `E12 (-r)` is the inverse of `E12 r`. -/
theorem E12_neg (r : R) : E12 (-r) = (E12 r)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← E12_add]; simpa using E12_zero)

/-- `E21 (-r)` is the inverse of `E21 r`. -/
theorem E21_neg (r : R) : E21 (-r) = (E21 r)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← E21_add]; simpa using E21_zero)

/-- `E12 (n * r) = E12 r ^ n` for integers `n`. -/
theorem E12_intCast_mul (n : ℤ) (r : R) : E12 ((n : R) * r) = E12 r ^ n := by
  induction n using Int.induction_on with
  | zero => simpa using E12_zero
  | succ k ih => rw [zpow_add_one, ← ih, ← E12_add]; push_cast; ring_nf
  | pred k ih =>
    rw [zpow_sub_one, ← ih, ← E12_neg, ← E12_add]; push_cast; ring_nf

/-- `E21 (n * r) = E21 r ^ n` for integers `n`. -/
theorem E21_intCast_mul (n : ℤ) (r : R) : E21 ((n : R) * r) = E21 r ^ n := by
  induction n using Int.induction_on with
  | zero => simpa using E21_zero
  | succ k ih => rw [zpow_add_one, ← ih, ← E21_add]; push_cast; ring_nf
  | pred k ih =>
    rw [zpow_sub_one, ← ih, ← E21_neg, ← E21_add]; push_cast; ring_nf

/-- The Weyl element. -/
def W (u d : R) : SpecialLinearGroup (Fin 2) R := E12 u * E21 (-d) * E12 u

/-- Matrix form of the Weyl element `W u d` when `u * d = 1`. -/
theorem W_coe {u d : R} (h : u * d = 1) : ((W u d : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)
    = !![0, u; -d, 0] := by
  simp only [W, Matrix.SpecialLinearGroup.coe_mul]
  simp only [E12, E21]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_fin_two] <;> first | linear_combination h | linear_combination (-1 : R) * h | linear_combination (-u) * h

/-- The `(1,0)` entry of `W 1 1 * (E12 q * g)`, used in the Euclidean reduction step. -/
theorem W_one_mul_E12_mul_apply10 (q : R) (g : SpecialLinearGroup (Fin 2) R) :
    ((W (1 : R) 1 * (E12 q * g) : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0
      = -((g : Matrix (Fin 2) (Fin 2) R) 0 0 + q * (g : Matrix (Fin 2) (Fin 2) R) 1 0) := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, W_coe (one_mul 1)]
  simp [E12, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

/-- For a Euclidean ring `R = ℤ[ω]`, the elementary matrices `E12 1, E12 ω, E21 1, E21 ω` generate `SL(2, R)`. -/
theorem closure_eq_top (ω : R) (hgen : ∀ r : R, ∃ a b : ℤ, r = a + b * ω) (N : R → ℤ)
    (hN0 : ∀ z, 0 ≤ N z) (hNz : ∀ z, N z = 0 → z = 0)
    (hdiv : ∀ a c : R, c ≠ 0 → ∃ q, N (a - q * c) < N c) :
    Subgroup.closure ({E12 1, E12 ω, E21 1, E21 ω} : Set (SpecialLinearGroup (Fin 2) R)) = ⊤ := by
  set H := Subgroup.closure ({E12 1, E12 ω, E21 1, E21 ω} : Set (SpecialLinearGroup (Fin 2) R))
  have h12 : ∀ r : R, E12 r ∈ H := by
    intro r
    obtain ⟨a, b, rfl⟩ := hgen r
    have : ((a : R) + b * ω) = (a : R) * 1 + (b : R) * ω := by ring
    rw [this, E12_add, E12_intCast_mul, E12_intCast_mul]
    exact H.mul_mem (H.zpow_mem (Subgroup.subset_closure (by simp)) _)
      (H.zpow_mem (Subgroup.subset_closure (by simp)) _)
  have h21 : ∀ r : R, E21 r ∈ H := by
    intro r
    obtain ⟨a, b, rfl⟩ := hgen r
    have : ((a : R) + b * ω) = (a : R) * 1 + (b : R) * ω := by ring
    rw [this, E21_add, E21_intCast_mul, E21_intCast_mul]
    exact H.mul_mem (H.zpow_mem (Subgroup.subset_closure (by simp)) _)
      (H.zpow_mem (Subgroup.subset_closure (by simp)) _)
  have hW : ∀ u d : R, W u d ∈ H := fun u d =>
    H.mul_mem (H.mul_mem (h12 u) (h21 _)) (h12 u)
  rw [eq_top_iff]
  intro g _
  suffices key : ∀ k : ℕ, ∀ g : SpecialLinearGroup (Fin 2) R, (N ((g : Matrix (Fin 2) (Fin 2) R) 1 0)).toNat = k → g ∈ H from
    key _ g rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro g hk
  by_cases hc : (g : Matrix (Fin 2) (Fin 2) R) 1 0 = 0
  · have hdet := g.2
    rw [Matrix.det_fin_two, hc] at hdet
    set a := (g : Matrix (Fin 2) (Fin 2) R) 0 0
    set b := (g : Matrix (Fin 2) (Fin 2) R) 0 1
    set d := (g : Matrix (Fin 2) (Fin 2) R) 1 1
    have had : a * d = 1 := by simpa using hdet
    have hg : g = E12 (b * a) * (W a d * (W 1 1)⁻¹) := by
      rw [← mul_assoc, eq_mul_inv_iff_mul_eq]
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        W_coe (one_mul 1), W_coe had]
      have hg' : (g : Matrix (Fin 2) (Fin 2) R) = !![a, b; 0, d] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, d, hc]
      rw [hg']
      ext i j; fin_cases i <;> fin_cases j <;> simp [E12, Matrix.mul_fin_two] <;>
        first | ring1 | linear_combination (-b) * had
    rw [hg]
    exact H.mul_mem (h12 _) (H.mul_mem (hW _ _) (H.inv_mem (hW _ _)))
  · obtain ⟨q, hq⟩ := hdiv (-(g : Matrix (Fin 2) (Fin 2) R) 0 0) _ hc
    set g2 := W (1 : R) 1 * (E12 q * g) with hg2
    have h10 := W_one_mul_E12_mul_apply10 q g
    have hlt : (N ((g2 : Matrix (Fin 2) (Fin 2) R) 1 0)).toNat < k := by
      rw [← hk, ← hg2] at *
      have : (g2 : Matrix (Fin 2) (Fin 2) R) 1 0 = -(g : Matrix (Fin 2) (Fin 2) R) 0 0 - q * (g : Matrix (Fin 2) (Fin 2) R) 1 0 := by
        rw [h10]; ring
      rw [this]
      have := hN0 (-(g : Matrix (Fin 2) (Fin 2) R) 0 0 - q * (g : Matrix (Fin 2) (Fin 2) R) 1 0)
      omega
    have hmem := ih _ hlt g2 rfl
    have : g = (E12 q)⁻¹ * ((W (1 : R) 1)⁻¹ * g2) := by
      rw [hg2]; group
    rw [this]
    exact H.mul_mem (H.inv_mem (h12 q)) (H.mul_mem (H.inv_mem (hW _ _)) hmem)

end Gen

/-- Node FG: `Γ = PSL(2, ℤ[ω])` is finitely generated. -/
theorem fg_Γ : Group.FG Γ := by
  classical
  obtain ⟨ω, hω, huniq⟩ := exists_omega
  obtain ⟨N, hN0, hNz, hdiv⟩ := exists_euclid_norm ω hω huniq
  have hgen : ∀ r : RingOfIntegers 3, ∃ a b : ℤ, r = a + b * ω := fun r => by
    obtain ⟨⟨a, b⟩, h, _⟩ := huniq r
    exact ⟨a, b, h⟩
  have htop := closure_eq_top ω hgen N hN0 hNz hdiv
  have hSL : Group.FG (Matrix.SpecialLinearGroup (Fin 2) (RingOfIntegers 3)) := by
    rw [Group.fg_iff]
    exact ⟨_, htop, by simp⟩
  exact Group.fg_of_surjective (f := QuotientGroup.mk' (Subgroup.center
    (Matrix.SpecialLinearGroup (Fin 2) (RingOfIntegers 3)))) (QuotientGroup.mk'_surjective _)

end AbsoluteProfiniteRigidity.Submission
