module

public import LeanEval.Ore.Sporadic.M3B.UPure3
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# u-pure 2-groups, part 4: no element of order 16 in `Sp₄(3)`

`four_dim_no_ord16`: an isometry `z` of a 4-dimensional nondegenerate piece cannot satisfy
`z⁸ = -1`. Proof: `x⁸ + 1 = (x⁴ + 2x² + 2)(x⁴ + x² + 2)` over `𝔽₃`; the two kernels `W₁, W₂` split
the piece, are totally isotropic, hence 2-dimensional, and `x⁴ + x² + 2` has no 2-dimensional
module (checked on the normal form `z (z w) = a w + b z w`).
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.M3B.UPure

open Module Polynomial

theorem three_eq_zero_poly : (3 : K[X]) = 0 := by
  exact_mod_cast CharP.cast_eq_zero K[X] 3

theorem poly_factor : ((X ^ 4 + 2 * X ^ 2 + 2) * (X ^ 4 + X ^ 2 + 2) : K[X]) = X ^ 8 + 1 := by
  linear_combination (X ^ 6 + 2 * X ^ 4 + 2 * X ^ 2 + 1) * three_eq_zero_poly

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {B : LinearMap.BilinForm K V}

/-- `x⁴ + x² + 2` evaluated at `z`. -/
noncomputable def q1 (z : V →ₗ[K] V) : Module.End K V := aeval z (X ^ 4 + X ^ 2 + 2 : K[X])
/-- `x⁴ + 2x² + 2` evaluated at `z`. -/
noncomputable def q2 (z : V →ₗ[K] V) : Module.End K V := aeval z (X ^ 4 + 2 * X ^ 2 + 2 : K[X])

theorem end_two_apply (v : V) : (2 : Module.End K V) v = v + v := by
  rw [show (2 : Module.End K V) = 1 + 1 from one_add_one_eq_two.symm]; rfl

theorem q1_apply (z : V →ₗ[K] V) (v : V) : q1 z v = (z ^ 4) v + (z ^ 2) v + (v + v) := by
  simp [q1, map_ofNat, end_two_apply, two_smul]

theorem q2_apply (z : V →ₗ[K] V) (v : V) :
    q2 z v = (z ^ 4) v + ((z ^ 2) v + (z ^ 2) v) + (v + v) := by
  simp [q2, map_ofNat, end_two_apply, two_smul]

theorem q2_q1 (z : V →ₗ[K] V) : q2 z * q1 z = z ^ 8 + 1 := by
  rw [q2, q1, ← map_mul, poly_factor]; simp

theorem q1_q2 (z : V →ₗ[K] V) : q1 z * q2 z = z ^ 8 + 1 := by
  rw [q2, q1, ← map_mul, mul_comm, poly_factor]; simp

theorem q1_sub_q2 (z : V →ₗ[K] V) : q1 z - q2 z = -z ^ 2 := by
  rw [q2, q1, ← map_sub]
  have : (X ^ 4 + X ^ 2 + 2 - (X ^ 4 + 2 * X ^ 2 + 2) : K[X]) = -X ^ 2 := by ring
  rw [this]; simp

theorem pow_apply_eq (z : V →ₗ[K] V) (v : V) : (z ^ 4) v = z (z (z (z v))) := by
  simp [pow_succ, Module.End.mul_apply]

theorem pow2_apply_eq (z : V →ₗ[K] V) (v : V) : (z ^ 2) v = z (z v) := by
  simp [pow_succ, Module.End.mul_apply]

theorem two_ne_zero_K : (2 : K) ≠ 0 := by decide

theorem eq_zero_of_two_mul {c : K} (h : 2 * c = 0) : c = 0 :=
  (mul_eq_zero.mp h).resolve_left two_ne_zero_K

theorem quartic_eigen_ne : ∀ c : K, c ^ 4 + c ^ 2 + 2 ≠ 0 := by decide

theorem quartic_coeffs : ∀ a b : K,
    a * a + b * (b * a) + a + 2 = 0 → a * b + b * (a + b * b) + b = 0 → False := by decide

section Main

variable {z : V →ₗ[K] V} {W : Submodule K V}

theorem stab_pow (hzW : ∀ v ∈ W, z v ∈ W) (n : ℕ) {v : V} (hv : v ∈ W) : (z ^ n) v ∈ W :=
  pow_mem hzW n v hv

theorem q1_mem (hzW : ∀ v ∈ W, z v ∈ W) {v : V} (hv : v ∈ W) : q1 z v ∈ W := by
  rw [q1_apply]
  exact W.add_mem (W.add_mem (stab_pow hzW 4 hv) (stab_pow hzW 2 hv)) (W.add_mem hv hv)

theorem q2_mem (hzW : ∀ v ∈ W, z v ∈ W) {v : V} (hv : v ∈ W) : q2 z v ∈ W := by
  rw [q2_apply]
  exact W.add_mem (W.add_mem (stab_pow hzW 4 hv)
    (W.add_mem (stab_pow hzW 2 hv) (stab_pow hzW 2 hv))) (W.add_mem hv hv)

/-- On `W₁ = ker q1`, `z⁴ = 1 - z²`; on `W₂ = ker q2`, `z⁴ = z² + 1`. -/
theorem z4_of_q1 {v : V} (h : q1 z v = 0) : (z ^ 4) v = v - (z ^ 2) v := by
  rw [q1_apply] at h
  have h3 : (3 : K) • v = 0 := by rw [show (3 : K) = 0 by decide, zero_smul]
  linear_combination (norm := module) h - h3

theorem z4_of_q2 {v : V} (h : q2 z v = 0) : (z ^ 4) v = (z ^ 2) v + v := by
  rw [q2_apply] at h
  have h3 : (3 : K) • ((z ^ 2) v + v) = 0 := by rw [show (3 : K) = 0 by decide, zero_smul]
  linear_combination (norm := module) h - h3

theorem pres_sq (hp : Pres B z) : Pres B (z ^ 2) := pres_pow hp 2

theorem sq_sq_apply (v : V) : (z ^ 2) ((z ^ 2) v) = (z ^ 4) v := by
  rw [← Module.End.mul_apply, ← pow_add]

theorem iso_W1 (hp : Pres B z) {u v : V} (hu : q1 z u = 0) (hv : q1 z v = 0) : B u v = 0 := by
  have hs := pres_sq (B := B) hp
  have e1 := hs ((z ^ 2) u) ((z ^ 2) v)
  have e2 := hs u ((z ^ 2) v)
  have e3 := hs ((z ^ 2) u) v
  have hd := hs u v
  rw [sq_sq_apply, sq_sq_apply, z4_of_q1 hu, z4_of_q1 hv] at e1
  rw [sq_sq_apply, z4_of_q1 hv] at e2
  rw [sq_sq_apply, z4_of_q1 hu] at e3
  simp only [map_sub, LinearMap.sub_apply] at e1 e2 e3
  -- a = B u v, b = B (s u) v, c = B u (s v), d = B (s u) (s v) = a
  have hc : B u ((z ^ 2) v) = 0 := eq_zero_of_two_mul (by linear_combination -e1 - e2 - hd)
  have : 2 * B u v = 0 := by linear_combination e1 - e3 - hd + 2 * hc
  exact eq_zero_of_two_mul this

theorem iso_W2 (hp : Pres B z) {u v : V} (hu : q2 z u = 0) (hv : q2 z v = 0) : B u v = 0 := by
  have hs := pres_sq (B := B) hp
  have e2 := hs u ((z ^ 2) v)
  have e3 := hs ((z ^ 2) u) v
  have hd := hs u v
  rw [sq_sq_apply, z4_of_q2 hv] at e2
  rw [sq_sq_apply, z4_of_q2 hu] at e3
  simp only [map_add, LinearMap.add_apply] at e2 e3
  exact eq_zero_of_two_mul (by linear_combination e2 + e3 - 2 * hd)

theorem q1_comm (v : V) : q1 z (z v) = z (q1 z v) := by
  have h1 : ∀ n : ℕ, (z ^ n) (z v) = z ((z ^ n) v) := fun n => by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_succ, ← pow_succ']
  rw [q1_apply, q1_apply, map_add, map_add, map_add, h1, h1]

theorem q2q1_apply (h8 : ∀ v ∈ W, (z ^ 8) v = -v) {y : V} (hy : y ∈ W) : q2 z (q1 z y) = 0 := by
  rw [← Module.End.mul_apply, q2_q1, LinearMap.add_apply, h8 y hy, Module.End.one_apply,
    neg_add_cancel]

theorem q1q2_apply (h8 : ∀ v ∈ W, (z ^ 8) v = -v) {y : V} (hy : y ∈ W) : q1 z (q2 z y) = 0 := by
  rw [← Module.End.mul_apply, q1_q2, LinearMap.add_apply, h8 y hy, Module.End.one_apply,
    neg_add_cancel]

theorem decomp_q (hzW : ∀ v ∈ W, z v ∈ W) (h8 : ∀ v ∈ W, (z ^ 8) v = -v) {v : V} (hv : v ∈ W) :
    q1 z ((z ^ 6) v) - q2 z ((z ^ 6) v) = v := by
  rw [← LinearMap.sub_apply, q1_sub_q2, LinearMap.neg_apply, ← Module.End.mul_apply, ← pow_add,
    h8 v hv, neg_neg]

/-- **No element of order 16 in `Sp₄(3)`.** -/
theorem four_dim_no_ord16 (hA : Alt B) (hW4 : finrank K W = 4) (hN : NondegOn B W)
    (hp : Pres B z) (hzW : ∀ v ∈ W, z v ∈ W) (h8 : ∀ v ∈ W, (z ^ 8) v = -v) : False := by
  set W1 : Submodule K V := W ⊓ LinearMap.ker (q1 z) with hW1
  set W2 : Submodule K V := W ⊓ LinearMap.ker (q2 z) with hW2
  have hsup : W1 ⊔ W2 = W := by
    apply le_antisymm (sup_le inf_le_left inf_le_left)
    intro v hv
    have hy := stab_pow hzW 6 hv
    rw [← decomp_q hzW h8 hv, sub_eq_add_neg, add_comm]
    refine Submodule.add_mem_sup ?_ ?_
    · exact ⟨W.neg_mem (q2_mem hzW hy),
        LinearMap.mem_ker.mpr (by rw [map_neg, q1q2_apply h8 hy, neg_zero])⟩
    · exact ⟨q1_mem hzW hy, LinearMap.mem_ker.mpr (q2q1_apply h8 hy)⟩
  have hinf : W1 ⊓ W2 = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    have h1 : q1 z v = 0 := hv.1.2
    have h2 : q2 z v = 0 := hv.2.2
    have h3 : (q1 z - q2 z) v = 0 := by rw [LinearMap.sub_apply, h1, h2, sub_zero]
    rw [q1_sub_q2, LinearMap.neg_apply, neg_eq_zero] at h3
    have h4 := h8 v hv.1.1
    rw [show (8 : ℕ) = 6 + 2 from rfl, pow_add, Module.End.mul_apply, h3, map_zero] at h4
    exact (Submodule.mem_bot K).mpr (neg_eq_zero.mp h4.symm)
  have hsum : finrank K W1 + finrank K W2 = 4 := by
    have := Submodule.finrank_sup_add_finrank_inf_eq W1 W2
    rw [hsup, hinf, finrank_bot, add_zero, hW4] at this
    exact this.symm
  -- both pieces are totally isotropic, hence of dimension ≤ the other
  have hiso1 : ∀ u ∈ W1, ∀ v ∈ W1, B u v = 0 := fun u hu v hv => iso_W1 hp hu.2 hv.2
  have hiso2 : ∀ u ∈ W2, ∀ v ∈ W2, B u v = 0 := fun u hu v hv => iso_W2 hp hu.2 hv.2
  have hle : ∀ (A C : Submodule K V), A ⊔ C = W → A ≤ W → (∀ u ∈ A, ∀ v ∈ A, B u v = 0) →
      finrank K A ≤ finrank K C := by
    intro A C hAC hAW hiso
    let φ : A →ₗ[K] Module.Dual K C := B.compl₁₂ A.subtype C.subtype
    have hφ : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro u hu
      rw [LinearMap.mem_ker] at hu
      have hu' : ∀ c ∈ C, B u c = 0 := fun c hc => by
        have := congrArg (fun f => f ⟨c, hc⟩) hu
        simpa [φ] using this
      have : (u : V) = 0 := by
        apply hN u (hAW u.2)
        intro v hv
        rw [← hAC] at hv
        obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp hv
        rw [map_add, hiso u u.2 a ha, hu' c hc, add_zero]
      exact (Submodule.mem_bot K).mpr (Subtype.ext this)
    have := LinearMap.finrank_le_finrank_of_injective hφ
    rwa [Subspace.dual_finrank_eq] at this
  have h12 := hle W1 W2 hsup inf_le_left hiso1
  have h21 := hle W2 W1 (by rw [sup_comm]; exact hsup) inf_le_left hiso2
  have hW1_2 : finrank K W1 = 2 := by omega
  have hzW1 : ∀ v ∈ W1, z v ∈ W1 := fun v hv =>
    ⟨hzW v hv.1, LinearMap.mem_ker.mpr (by rw [q1_comm, LinearMap.mem_ker.mp hv.2, map_zero])⟩
  obtain ⟨w, hw, hw0⟩ := exists_ne_zero_of_finrank_pos (P := W1) (by omega)
  have hq : q1 z w = 0 := hw.2
  rw [q1_apply, pow_apply_eq, pow2_apply_eq] at hq
  rcases eigen_or_pair hW1_2 hzW1 hw hw0 with ⟨c, hc⟩ | ⟨hi, -, a, b, hab⟩
  · simp only [hc, map_smul, smul_smul] at hq
    have : (c ^ 4 + c ^ 2 + 2) • w = 0 := by linear_combination (norm := module) hq
    rcases smul_eq_zero.mp this with h3 | h3
    · exact quartic_eigen_ne c h3
    · exact hw0 h3
  · simp only [hab, map_add, map_smul] at hq
    have key : (a * a + b * (b * a) + a + 2) • w + (a * b + b * (a + b * b) + b) • z w = 0 := by
      linear_combination (norm := module) hq
    obtain ⟨h1, h2⟩ := coeff_zero hi key
    exact quartic_coeffs a b h1 h2

end Main

end CFSG.LeanEval.Ore.M3B.UPure
