module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.EisensteinBridge
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7Presentation

@[expose] public section

namespace Submission.BianchiPresentationGenerators

open Matrix
open AbsoluteProfiniteRigidity

noncomputable section

abbrev R3 := AbsoluteProfiniteRigidity.RingOfIntegers 3
abbrev SL3 := Matrix.SpecialLinearGroup (Fin 2) R3
abbrev PSL3 := AbsoluteProfiniteRigidity.BianchiGroup 3

def omega : R3 :=
  ringOfIntegersThreeEquivEisenstein.symm eisensteinTheta

lemma omega_sq : omega ^ 2 = omega - 1 := by
  apply ringOfIntegersThreeEquivEisenstein.injective
  simp [omega, eisensteinTheta]
  rfl

lemma omega_cube : omega ^ 3 = -1 := by
  calc
    omega ^ 3 = omega ^ 2 * omega := by ring
    _ = (omega - 1) * omega := by rw [omega_sq]
    _ = omega ^ 2 - omega := by ring
    _ = -1 := by rw [omega_sq]; ring

lemma ring_decompose (r : R3) :
    r = ((ringOfIntegersThreeEquivEisenstein r).re : R3) +
      ((ringOfIntegersThreeEquivEisenstein r).im : R3) * omega := by
  apply ringOfIntegersThreeEquivEisenstein.injective
  simpa [omega] using
    (eisenstein_decompose (ringOfIntegersThreeEquivEisenstein r))

def upper (r : R3) : SL3 :=
  Matrix.SpecialLinearGroup.transvection
    (show (0 : Fin 2) ≠ 1 by decide) r

def lower (r : R3) : SL3 :=
  Matrix.SpecialLinearGroup.transvection
    (show (1 : Fin 2) ≠ 0 by decide) r

def s : SL3 := upper (-1) * lower 1 * upper (-1)
def u : SL3 := upper 1
def v : SL3 := upper omega

def project : SL3 →* PSL3 :=
  QuotientGroup.mk' (Subgroup.center SL3)

def S : PSL3 := project s
def U : PSL3 := project u
def V : PSL3 := project v

lemma upper_coe (r : R3) :
    ((upper r : SL3) : Matrix (Fin 2) (Fin 2) R3) = !![1, r; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upper, Matrix.SpecialLinearGroup.transvection_coe]

lemma lower_coe (r : R3) :
    ((lower r : SL3) : Matrix (Fin 2) (Fin 2) R3) = !![1, 0; r, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lower, Matrix.SpecialLinearGroup.transvection_coe]

lemma s_coe :
    ((s : SL3) : Matrix (Fin 2) (Fin 2) R3) = !![0, -1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [s, upper_coe, lower_coe, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply]

lemma u_coe :
    ((u : SL3) : Matrix (Fin 2) (Fin 2) R3) = !![1, 1; 0, 1] := upper_coe 1

lemma v_coe :
    ((v : SL3) : Matrix (Fin 2) (Fin 2) R3) = !![1, omega; 0, 1] := upper_coe omega

lemma lower_mul_s (r : R3) : lower r * s = s * upper (-r) := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [lower_coe, s_coe, upper_coe, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply]

/-- The three standard matrices `S`, `T¹`, and `Tᵠ` generate `SL₂` over the
chosen model of the Eisenstein integers. -/
theorem sl_standard_generators :
    Subgroup.closure ({s, u, v} : Set SL3) = ⊤ := by
  let H : Subgroup SL3 := Subgroup.closure ({s, u, v} : Set SL3)
  have hs : s ∈ H := Subgroup.mem_closure_of_mem (by simp)
  have hu : u ∈ H := Subgroup.mem_closure_of_mem (by simp)
  have hv : v ∈ H := Subgroup.mem_closure_of_mem (by simp)
  have hupper : ∀ r : R3, upper r ∈ H := by
    let K : AddSubgroup R3 := {
      carrier := {r | upper r ∈ H}
      zero_mem' := by
        change upper 0 ∈ H
        rw [upper, Matrix.SpecialLinearGroup.transvection_coeff_zero]
        exact H.one_mem
      add_mem' := by
        intro a b ha hb
        change upper (a + b) ∈ H
        rw [upper, Matrix.SpecialLinearGroup.transvection_add]
        exact H.mul_mem ha hb
      neg_mem' := by
        intro a ha
        change upper (-a) ∈ H
        rw [upper, ← Matrix.SpecialLinearGroup.transvection_inv]
        exact H.inv_mem ha
    }
    have h1 : (1 : R3) ∈ K := by
      change upper 1 ∈ H
      exact hu
    have homega : omega ∈ K := by
      change upper omega ∈ H
      exact hv
    intro r
    change r ∈ K
    rw [ring_decompose r]
    apply K.add_mem
    · simpa [Int.smul_one_eq_cast] using
        K.zsmul_mem h1 (ringOfIntegersThreeEquivEisenstein r).re
    · simpa [zsmul_eq_mul] using
        K.zsmul_mem homega (ringOfIntegersThreeEquivEisenstein r).im
  have hlower : ∀ r : R3, lower r ∈ H := by
    intro r
    have hp : lower r * s ∈ H := by
      rw [lower_mul_s]
      exact H.mul_mem hs (hupper (-r))
    have := H.mul_mem hp (H.inv_mem hs)
    simpa [mul_assoc] using this
  exact sl2_subgroup_eq_top_of_transvections_mem H hupper hlower

/-- The projective images of the standard Eisenstein matrices generate the
Bianchi group. -/
theorem psl_standard_generators :
    Subgroup.closure ({S, U, V} : Set PSL3) = ⊤ := by
  let H : Subgroup PSL3 := Subgroup.closure ({S, U, V} : Set PSL3)
  let K : Subgroup SL3 := H.comap project
  have hs : s ∈ K := by
    change S ∈ H
    exact Subgroup.mem_closure_of_mem (by simp)
  have hu : u ∈ K := by
    change U ∈ H
    exact Subgroup.mem_closure_of_mem (by simp)
  have hv : v ∈ K := by
    change V ∈ H
    exact Subgroup.mem_closure_of_mem (by simp)
  have hK : K = ⊤ := by
    apply top_unique
    rw [← sl_standard_generators, Subgroup.closure_le]
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    · exact hs
    · exact hu
    · exact hv
  apply top_unique
  intro g hg
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL3) g
  change project a ∈ H
  have ha : a ∈ K := by rw [hK]; trivial
  exact ha

def xLift : SL3 := s * u
def yLift : SL3 := v⁻¹ * s * v
def zLift : SL3 := u⁻¹ * v * s * u * v⁻¹

def x : PSL3 := project xLift
def y : PSL3 := project yLift
def z : PSL3 := project zLift

lemma xLift_coe :
    ((xLift : SL3) : Matrix (Fin 2) (Fin 2) R3) = !![0, -1; 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [xLift, s_coe, u_coe, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply]

lemma yLift_coe :
    ((yLift : SL3) : Matrix (Fin 2) (Fin 2) R3) =
      !![-omega, -omega; 1, omega] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [yLift, s_coe, v_coe,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two_of, Matrix.mul_apply] <;>
    ring_nf <;> rw [omega_sq] <;> ring

lemma zLift_coe :
    ((zLift : SL3) : Matrix (Fin 2) (Fin 2) R3) =
      !![-1 + omega, -1 + omega; 1, 1 - omega] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [zLift, s_coe, u_coe, v_coe,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two_of,
      Matrix.mul_apply] <;>
    ring_nf <;> rw [omega_sq] <;> ring

lemma xLift_inv_coe :
    ((xLift⁻¹ : SL3) : Matrix (Fin 2) (Fin 2) R3) = !![1, 1; -1, 0] := by
  rw [Matrix.SpecialLinearGroup.coe_inv, xLift_coe,
    Matrix.adjugate_fin_two_of]
  simp

lemma yxLift_coe :
    (((yLift * xLift⁻¹ : SL3)) : Matrix (Fin 2) (Fin 2) R3) =
      !![0, -omega; 1 - omega, 1] := by
  rw [Matrix.SpecialLinearGroup.coe_mul, yLift_coe, xLift_inv_coe]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring

lemma zxLift_coe :
    (((zLift * xLift⁻¹ : SL3)) : Matrix (Fin 2) (Fin 2) R3) =
      !![0, -1 + omega; omega, 1] := by
  rw [Matrix.SpecialLinearGroup.coe_mul, zLift_coe, xLift_inv_coe]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring

lemma yzLift_coe :
    (((yLift * zLift : SL3)) : Matrix (Fin 2) (Fin 2) R3) =
      !![1 - omega, 0; -1 + 2 * omega, omega] := by
  rw [Matrix.SpecialLinearGroup.coe_mul, yLift_coe, zLift_coe]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;>
    ring_nf <;> rw [omega_sq] <;> ring

lemma xLift_cube : xLift ^ 3 = s ^ 2 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_pow, xLift_coe, s_coe,
      pow_succ, Matrix.mul_apply]

lemma yLift_square : yLift ^ 2 = s ^ 2 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_pow, yLift_coe, s_coe,
      pow_succ, Matrix.mul_apply] <;>
    ring_nf <;> simp [omega_sq, omega_cube] <;> ring

lemma zLift_square : zLift ^ 2 = s ^ 2 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_pow, zLift_coe, s_coe,
      pow_succ, Matrix.mul_apply] <;>
    ring_nf <;> simp [omega_sq, omega_cube] <;> ring

lemma yxLift_cube : (yLift * xLift⁻¹) ^ 3 = s ^ 2 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [Matrix.SpecialLinearGroup.coe_pow, yxLift_coe,
    Matrix.SpecialLinearGroup.coe_pow, s_coe]
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.mul_apply] <;>
    ring_nf <;> simp [omega_sq, omega_cube] <;> ring

lemma zxLift_cube : (zLift * xLift⁻¹) ^ 3 = s ^ 2 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [Matrix.SpecialLinearGroup.coe_pow, zxLift_coe,
    Matrix.SpecialLinearGroup.coe_pow, s_coe]
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.mul_apply] <;>
    ring_nf <;> simp [omega_sq, omega_cube] <;> ring

lemma yzLift_cube : (yLift * zLift) ^ 3 = s ^ 2 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [Matrix.SpecialLinearGroup.coe_pow, yzLift_coe,
    Matrix.SpecialLinearGroup.coe_pow, s_coe]
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.mul_apply] <;>
    ring_nf <;> simp [omega_sq, omega_cube] <;> ring

lemma s_sq_mem_center : s ^ 2 ∈ Subgroup.center SL3 := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, s_coe, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply]

lemma S_sq : S ^ 2 = 1 := by
  change (project s) ^ 2 = 1
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff (s ^ 2)).mpr s_sq_mem_center

private lemma project_s_sq : project (s ^ 2) = 1 := by
  simpa [S, map_pow] using S_sq

lemma x_cube : x ^ 3 = 1 := by
  change (project xLift) ^ 3 = 1
  rw [← map_pow, xLift_cube]
  exact project_s_sq

lemma y_square : y ^ 2 = 1 := by
  change (project yLift) ^ 2 = 1
  rw [← map_pow, yLift_square]
  exact project_s_sq

lemma z_square : z ^ 2 = 1 := by
  change (project zLift) ^ 2 = 1
  rw [← map_pow, zLift_square]
  exact project_s_sq

lemma yx_cube : (y * x⁻¹) ^ 3 = 1 := by
  change (project yLift * (project xLift)⁻¹) ^ 3 = 1
  rw [← map_inv, ← map_mul, ← map_pow, yxLift_cube]
  exact project_s_sq

lemma zx_cube : (z * x⁻¹) ^ 3 = 1 := by
  change (project zLift * (project xLift)⁻¹) ^ 3 = 1
  rw [← map_inv, ← map_mul, ← map_pow, zxLift_cube]
  exact project_s_sq

lemma yz_cube : (y * z) ^ 3 = 1 := by
  change (project yLift * project zLift) ^ 3 = 1
  rw [← map_mul, ← map_pow, yzLift_cube]
  exact project_s_sq

/-- The explicit matrices satisfy exactly the six relators used in the
three-generator presentation of `BianchiGroup 3`. -/
theorem bianchi_relators :
    AbsoluteProfiniteRigidity.Section7Presentation.SatisfiesRelators x y z :=
  ⟨x_cube, y_square, z_square, yx_cube, zx_cube, yz_cube⟩

lemma s_as_lift_word : xLift⁻¹ * yLift * zLift * yLift * xLift = s := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two_of,
      xLift_coe, yLift_coe, zLift_coe, s_coe, Matrix.mul_apply] <;>
    ring_nf <;> simp [omega_sq, omega_cube] <;> ring

lemma u_as_lift_word :
    xLift⁻¹ * yLift * zLift * yLift * xLift⁻¹ = u := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two_of,
      xLift_coe, yLift_coe, zLift_coe, u_coe, Matrix.mul_apply] <;>
    ring_nf <;> simp [omega_sq, omega_cube] <;> ring

lemma v_as_lift_word :
    xLift⁻¹ * zLift * xLift * yLift * xLift⁻¹ = s ^ 2 * v := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.SpecialLinearGroup.coe_pow,
      Matrix.adjugate_fin_two_of, pow_succ,
      xLift_coe, yLift_coe, zLift_coe, s_coe, v_coe,
      Matrix.mul_apply] <;>
    ring_nf <;> simp [omega_sq, omega_cube] <;> ring

lemma lift_word_eq_S : x⁻¹ * y * z * y * x = S := by
  simpa only [x, y, z, S, map_inv, map_mul] using
    congrArg project s_as_lift_word

lemma lift_word_eq_U : x⁻¹ * y * z * y * x⁻¹ = U := by
  simpa only [x, y, z, U, map_inv, map_mul] using
    congrArg project u_as_lift_word

lemma lift_word_eq_V : x⁻¹ * z * x * y * x⁻¹ = V := by
  have h := congrArg project v_as_lift_word
  simp only [map_inv, map_mul, map_pow] at h
  change x⁻¹ * z * x * y * x⁻¹ = S ^ 2 * V at h
  simpa only [S_sq, one_mul] using h

/-- The explicit Section 7 triple generates the Bianchi group. -/
theorem bianchi_generators :
    Subgroup.closure ({x, y, z} : Set PSL3) = ⊤ := by
  let H : Subgroup PSL3 := Subgroup.closure ({x, y, z} : Set PSL3)
  have hx : x ∈ H := Subgroup.mem_closure_of_mem (by simp)
  have hy : y ∈ H := Subgroup.mem_closure_of_mem (by simp)
  have hz : z ∈ H := Subgroup.mem_closure_of_mem (by simp)
  have hS : S ∈ H := by
    rw [← lift_word_eq_S]
    exact H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.inv_mem hx) hy) hz) hy) hx
  have hU : U ∈ H := by
    rw [← lift_word_eq_U]
    exact H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.inv_mem hx) hy) hz) hy)
      (H.inv_mem hx)
  have hV : V ∈ H := by
    rw [← lift_word_eq_V]
    exact H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.inv_mem hx) hz) hx) hy)
      (H.inv_mem hx)
  apply top_unique
  rw [← psl_standard_generators, Subgroup.closure_le]
  intro a ha
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl
  · exact hS
  · exact hU
  · exact hV

end

end Submission.BianchiPresentationGenerators
