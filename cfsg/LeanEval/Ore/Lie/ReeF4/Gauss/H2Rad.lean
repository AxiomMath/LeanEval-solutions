module

public import LeanEval.Ore.Lie.ReeF4.Coord.Group
public import LeanEval.Ore.Lie.ReeF4.Coord.Tri

/-!
# Radical decompositions of `U^σ` in coordinates (for `ree4_h2`)

`radA = {ucElt x | x 0 = 0}`, `radS = {ucElt x | x 1 = 0 ∧ x 2 = 0}`: normal in `U`, with
`U = radA · ⟨X₀⟩`, `U = radS · ⟨X₁X₂⟩`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Ree4

open CFSG.LieType.Ree CFSG.LieType.Ree.LargeReeInvolution CFSG.Blueprint.Chevalley
  CFSG.LieType.Ree.ReeTag CFSG.LieType.Simplicity

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

theorem ree4_c0_mul (x y : Fin 12 → K) : mulCoord m x y 0 = x 0 + y 0 := by
  have h : mulZ.getD 0 [] = [[0], [24]] := by decide +kernel
  unfold mulCoord
  change polyEval (xiOf m x y) (mulZ.getD 0 []) = _
  rw [h]
  simp [polyEval_cons, polyEval_nil, monoEval, xiOf]

theorem ree4_c1_mul (x y : Fin 12 → K) : mulCoord m x y 1 = x 1 + y 1 := by
  have h : mulZ.getD 1 [] = [[1], [25]] := by decide +kernel
  unfold mulCoord
  change polyEval (xiOf m x y) (mulZ.getD 1 []) = _
  rw [h]
  simp [polyEval_cons, polyEval_nil, monoEval, xiOf]

theorem ree4_c2_mul (x y : Fin 12 → K) :
    mulCoord m x y 2 = x 2 + y 2 + largeReeSigma m (x 1) * y 1 := by
  have h : mulZ.getD 2 [] = [[2], [13, 25], [26]] := by decide +kernel
  unfold mulCoord
  change polyEval (xiOf m x y) (mulZ.getD 2 []) = _
  rw [h]
  simp [polyEval_cons, polyEval_nil, monoEval, xiOf]
  ring

variable (hK : Nat.card K = 2 ^ (2 * m + 1))
include hK

/-- Inverse coordinates of a unipotent element. -/
theorem exists_inv_coord (x : Fin 12 → K) :
    ∃ w, ucElt hK w = (ucElt hK x)⁻¹ ∧ mulCoord m x w = 0 := by
  obtain ⟨w, hw⟩ := exists_ucElt_eq hK
    (inv_mem (ucElt_mem_unip hK x) : (ucElt hK x)⁻¹ ∈ reeUnipPart ReeTag.F4 K m)
  refine ⟨w, hw, ?_⟩
  apply ucElt_injective hK
  rw [← ucElt_mul hK, hw, mul_inv_cancel, ucElt_zero hK]

theorem char2_eq_of_add_zero {a b : K} (h : a + b = 0) : a = b := by
  have : (2 : K) = 0 := CharP.cast_eq_zero_iff K 2 2 |>.2 dvd_rfl
  linear_combination h - b * this

/-- `{ucElt x | x 0 = 0}`. -/
@[expose] def radA : Subgroup (reeFixed ReeTag.F4 K m) where
  carrier := {g | ∃ x : Fin 12 → K, g = ucElt hK x ∧ x 0 = 0}
  one_mem' := ⟨0, (ucElt_zero hK).symm, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
    exact ⟨_, ucElt_mul hK x y, by rw [ree4_c0_mul, hx, hy, add_zero]⟩
  inv_mem' := by
    rintro _ ⟨x, rfl, hx⟩
    obtain ⟨w, hw, hxw⟩ := exists_inv_coord hK x
    refine ⟨w, hw.symm, ?_⟩
    have := congrFun hxw 0
    rw [ree4_c0_mul, hx, zero_add] at this
    simpa using this

/-- `{ucElt x | x 1 = 0 ∧ x 2 = 0}`. -/
@[expose] def radS : Subgroup (reeFixed ReeTag.F4 K m) where
  carrier := {g | ∃ x : Fin 12 → K, g = ucElt hK x ∧ x 1 = 0 ∧ x 2 = 0}
  one_mem' := ⟨0, (ucElt_zero hK).symm, rfl, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨x, rfl, hx1, hx2⟩ ⟨y, rfl, hy1, hy2⟩
    refine ⟨_, ucElt_mul hK x y, ?_, ?_⟩
    · rw [ree4_c1_mul, hx1, hy1, add_zero]
    · rw [ree4_c2_mul, hx2, hy2, hx1]; simp [hy1]
  inv_mem' := by
    rintro _ ⟨x, rfl, hx1, hx2⟩
    obtain ⟨w, hw, hxw⟩ := exists_inv_coord hK x
    have e1 := congrFun hxw 1
    have e2 := congrFun hxw 2
    rw [ree4_c1_mul, hx1, zero_add] at e1
    rw [ree4_c2_mul, hx2, hx1] at e2
    have h1 : w 1 = 0 := by simpa using e1
    refine ⟨w, hw.symm, h1, ?_⟩
    simpa [h1] using e2

theorem radA_le_unip : radA hK ≤ reeUnipPart ReeTag.F4 K m := by
  rintro _ ⟨x, rfl, -⟩; exact ucElt_mem_unip hK x

theorem radS_le_unip : radS hK ≤ reeUnipPart ReeTag.F4 K m := by
  rintro _ ⟨x, rfl, -⟩; exact ucElt_mem_unip hK x

theorem radA_normal {u q : reeFixed ReeTag.F4 K m} (hu : u ∈ reeUnipPart ReeTag.F4 K m)
    (hq : q ∈ radA hK) : u * q * u⁻¹ ∈ radA hK := by
  obtain ⟨z, rfl, hz⟩ := hq
  obtain ⟨x, rfl⟩ := exists_ucElt_eq hK hu
  obtain ⟨w, hw, hxw⟩ := exists_inv_coord hK x
  refine ⟨_, by rw [← hw, ucElt_mul, ucElt_mul], ?_⟩
  have := congrFun hxw 0
  rw [ree4_c0_mul] at this ⊢
  rw [ree4_c0_mul, hz, add_zero]
  exact this

theorem radS_normal {u q : reeFixed ReeTag.F4 K m} (hu : u ∈ reeUnipPart ReeTag.F4 K m)
    (hq : q ∈ radS hK) : u * q * u⁻¹ ∈ radS hK := by
  obtain ⟨z, rfl, hz1, hz2⟩ := hq
  obtain ⟨x, rfl⟩ := exists_ucElt_eq hK hu
  obtain ⟨w, hw, hxw⟩ := exists_inv_coord hK x
  refine ⟨_, by rw [← hw, ucElt_mul, ucElt_mul], ?_, ?_⟩
  · have := congrFun hxw 1
    rw [ree4_c1_mul] at this ⊢
    rw [ree4_c1_mul, hz1, add_zero]
    exact this
  · have := congrFun hxw 2
    simp only [ree4_c2_mul, ree4_c1_mul, hz1, hz2, mul_zero, add_zero, Pi.zero_apply] at this ⊢
    linear_combination this

theorem unip_eq_radA_mul {u : reeFixed ReeTag.F4 K m} (hu : u ∈ reeUnipPart ReeTag.F4 K m) :
    ∃ q ∈ radA hK, ∃ b : K, u = q * ucElt hK (Pi.single 0 b) := by
  obtain ⟨x, rfl⟩ := exists_ucElt_eq hK hu
  obtain ⟨y, hy⟩ := exists_ucElt_eq hK
    (mul_mem hu (inv_mem (ucElt_mem_unip hK (Pi.single 0 (x 0))) :
      (ucElt hK (Pi.single 0 (x 0)))⁻¹ ∈ reeUnipPart ReeTag.F4 K m))
  refine ⟨ucElt hK y, ?_, x 0, by rw [hy]; group⟩
  refine ⟨_, rfl, ?_⟩
  obtain ⟨w, hw, hgw⟩ := exists_inv_coord hK (Pi.single 0 (x 0) : Fin 12 → K)
  rw [← hw] at hy
  have h2 : ucElt hK y = ucElt hK (mulCoord m x w) := by
    rw [hy, ucElt_mul hK]
  have h3 := ucElt_injective hK h2
  rw [h3, ree4_c0_mul]
  have := congrFun hgw 0
  rw [ree4_c0_mul] at this
  simp at this
  exact this

theorem unip_eq_radS_mul {u : reeFixed ReeTag.F4 K m} (hu : u ∈ reeUnipPart ReeTag.F4 K m) :
    ∃ q ∈ radS hK, ∃ t v : K,
      u = q * ucElt hK (Pi.single 1 t + Pi.single 2 v) := by
  obtain ⟨x, rfl⟩ := exists_ucElt_eq hK hu
  set g : Fin 12 → K := Pi.single 1 (x 1) + Pi.single 2 (x 2) with hg
  obtain ⟨y, hy⟩ := exists_ucElt_eq hK
    (mul_mem hu (inv_mem (ucElt_mem_unip hK g) : (ucElt hK g)⁻¹ ∈ reeUnipPart ReeTag.F4 K m))
  refine ⟨ucElt hK y, ?_, x 1, x 2, by change _ = _ * ucElt hK g; rw [hy]; group⟩
  refine ⟨_, rfl, ?_⟩
  obtain ⟨w, hw, hgw⟩ := exists_inv_coord hK g
  rw [← hw] at hy
  have h3 := ucElt_injective hK (hy.trans (ucElt_mul hK x w))
  have e1 := congrFun hgw 1
  have e2 := congrFun hgw 2
  rw [ree4_c1_mul] at e1
  rw [ree4_c2_mul] at e2
  have g1 : g 1 = x 1 := by simp [hg]
  have g2 : g 2 = x 2 := by simp [hg]
  rw [g1] at e1
  rw [g1, g2] at e2
  have c1 : y 1 = 0 := by rw [h3, ree4_c1_mul]; simpa using e1
  refine ⟨c1, ?_⟩
  rw [h3, ree4_c2_mul]
  simpa using e2

end CFSG.LeanEval.Ore.Ree4
