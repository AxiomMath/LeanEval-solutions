module

public import LeanEval.Ore.Lie.ReeF4.Gauss.H2Defs
public import LeanEval.Ore.Lie.ReeF4.Gauss.H2Rad

/-!
# `ree4_h2` P6: `U_A(s)`-conjugation in coordinates, and propagation S → A

`U_A(s) = ucElt (single 0 s)` is an involution and conjugating `ucElt x` by it changes the coordinates
only above height 1:  `x'₀,x'₁,x'₂` unchanged,
`x'₃ = x₃ + s·x₁`,  `x'₅ = x₅ + s·(σ x₁ · x₁ + x₂)`  (kernel-checked from `mulZ`).
Hence an A-degenerate state whose S-block `(x₁,x₂)` is nonzero can be conjugated (by some `U_A(s)`,
which preserves `V`, `T` in an A-degenerate state) to one with `x₃ ≠ 0 ∨ x₅ ≠ 0`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LeanEval.Ore.Ree4 CFSG.LieType.Ree.LargeReeInvolution CFSG.LieType.Ree.ReeTag

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

theorem monoEval_eq_zero_of {R : Type*} [CommRing R] (ξ : ℕ → R) {v : ℕ} (h0 : ξ v = 0) :
    ∀ {mo : Mono}, v ∈ mo → monoEval ξ mo = 0
  | [], hv => by simp at hv
  | a :: mo, hv => by
    rw [monoEval_cons]
    rcases List.mem_cons.1 hv with rfl | hv'
    · rw [h0, zero_mul]
    · rw [monoEval_eq_zero_of ξ h0 hv', mul_zero]

theorem polyEval_eq_zero_of {R : Type*} [CommRing R] (ξ : ℕ → R) :
    ∀ {p : Poly}, (∀ mo ∈ p, ∃ v ∈ mo, ξ v = 0) → polyEval ξ p = 0
  | [], _ => polyEval_nil ξ
  | mo :: p, h => by
    rw [polyEval_cons, polyEval_eq_zero_of ξ (fun mo' hm => h mo' (List.mem_cons_of_mem _ hm))]
    obtain ⟨v, hv, hv0⟩ := h mo List.mem_cons_self
    rw [monoEval_eq_zero_of ξ hv0 hv, zero_add]

theorem mulZ_support_off : ∀ k : Fin 12, k.1 ≠ 0 → ∀ mo ∈ mulZ.getD k.1 [],
    ∃ v ∈ mo, v ≠ 0 ∧ v ≠ 12 ∧ v ≠ 24 ∧ v ≠ 36 := by
  decide +kernel

theorem sigma_zero' : largeReeSigma m (0 : K) = 0 := by
  simp [largeReeSigma, zero_pow]

theorem mulCoord_UA_self (s : K) :
    mulCoord m (Pi.single 0 s : Fin 12 → K) (Pi.single 0 s) = 0 := by
  funext k
  by_cases hk : k.1 = 0
  · have : k = 0 := Fin.ext hk
    subst this
    rw [ree4_c0_mul]
    have h2 : (2 : K) = 0 := CharP.cast_eq_zero_iff K 2 2 |>.2 dvd_rfl
    simp only [Pi.single_eq_same, Pi.zero_apply]
    linear_combination s * h2
  · unfold mulCoord
    simp only [Pi.zero_apply]
    refine polyEval_eq_zero_of _ fun mo hmo => ?_
    obtain ⟨v, hv, h0, h12, h24, h36⟩ := mulZ_support_off k hk mo hmo
    refine ⟨v, hv, ?_⟩
    unfold xiOf
    by_cases a : v < 12
    · have : (⟨v, a⟩ : Fin 12) ≠ 0 := fun e => h0 (by simpa using congrArg Fin.val e)
      simp [a, Pi.single_apply, this]
    by_cases b : v < 24
    · have : (⟨v - 12, by omega⟩ : Fin 12) ≠ 0 := fun e => h12 (by
        have := congrArg Fin.val e; simp at this; omega)
      simp [a, b, Pi.single_apply, this, sigma_zero']
    by_cases c : v < 36
    · have : (⟨v - 24, by omega⟩ : Fin 12) ≠ 0 := fun e => h24 (by
        have := congrArg Fin.val e; simp at this; omega)
      simp [a, b, c, Pi.single_apply, this]
    by_cases d : v < 48
    · have : (⟨v - 36, by omega⟩ : Fin 12) ≠ 0 := fun e => h36 (by
        have := congrArg Fin.val e; simp at this; omega)
      simp [a, b, c, d, Pi.single_apply, this, sigma_zero']
    · simp [a, b, c, d]

theorem ree4_c3_mul (x y : Fin 12 → K) :
    mulCoord m x y 3 = x 1 * y 0 + x 3 + y 3 := by
  have h : mulZ.getD 3 [] = [[1, 24], [3], [27]] := by decide +kernel
  unfold mulCoord
  change polyEval (xiOf m x y) (mulZ.getD 3 []) = _
  rw [h]
  simp [polyEval_cons, polyEval_nil, monoEval, xiOf]
  ring

theorem ree4_c5_mul (x y : Fin 12 → K) :
    mulCoord m x y 5 = x 1 * largeReeSigma m (x 1) * y 0 + x 1 * y 0 * largeReeSigma m (y 1) +
      x 2 * y 0 + x 3 * largeReeSigma m (y 1) + x 5 + y 5 := by
  have h : mulZ.getD 5 [] = [[1, 13, 24], [1, 24, 37], [2, 24], [3, 37], [5], [29]] := by
    decide +kernel
  unfold mulCoord
  change polyEval (xiOf m x y) (mulZ.getD 5 []) = _
  rw [h]
  simp [polyEval_cons, polyEval_nil, monoEval, xiOf]
  ring

variable (hK : Nat.card K = 2 ^ (2 * m + 1))
include hK

theorem reeUA_inv (s : K) : (reeUA hK s)⁻¹ = reeUA hK s := by
  apply inv_eq_of_mul_eq_one_right
  unfold reeUA
  rw [ucElt_mul hK, mulCoord_UA_self, ucElt_zero hK]

/-- `U_A(s)`-conjugation on coordinates. -/
theorem conj_UA_coords (s : K) (x : Fin 12 → K) :
    ∃ x' : Fin 12 → K, reeUA hK s * ucElt hK x * (reeUA hK s)⁻¹ = ucElt hK x' ∧
      x' 0 = x 0 ∧ x' 1 = x 1 ∧ x' 2 = x 2 ∧ x' 3 = x 3 + s * x 1 ∧
      x' 5 = x 5 + s * (largeReeSigma m (x 1) * x 1 + x 2) := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero_iff K 2 2 |>.2 dvd_rfl
  set U : Fin 12 → K := Pi.single 0 s with hU
  set P := mulCoord m U x with hP
  refine ⟨mulCoord m P U, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [reeUA_inv hK, reeUA, ← ucElt_mul hK, ← ucElt_mul hK]
  · have hP0 : P 0 = s + x 0 := by rw [hP, ree4_c0_mul]; simp [hU]
    rw [ree4_c0_mul, hP0]; simp only [hU, Pi.single_eq_same]
    linear_combination s * h2
  · rw [ree4_c1_mul, hP, ree4_c1_mul]; simp [hU]
  · have hP1 : P 1 = x 1 := by rw [hP, ree4_c1_mul]; simp [hU]
    have hP2 : P 2 = x 2 := by
      rw [hP, ree4_c2_mul]; simp [hU, sigma_zero']
    rw [ree4_c2_mul, hP1, hP2]; simp [hU, sigma_zero']
  · have hP1 : P 1 = x 1 := by rw [hP, ree4_c1_mul]; simp [hU]
    have hP3 : P 3 = x 3 := by rw [hP, ree4_c3_mul]; simp [hU]
    rw [ree4_c3_mul, hP1, hP3]; simp [hU]; ring
  · have hP1 : P 1 = x 1 := by rw [hP, ree4_c1_mul]; simp [hU]
    have hP2 : P 2 = x 2 := by rw [hP, ree4_c2_mul]; simp [hU, sigma_zero']
    have hP3 : P 3 = x 3 := by rw [hP, ree4_c3_mul]; simp [hU]
    have hP5 : P 5 = x 5 := by rw [hP, ree4_c5_mul]; simp [hU, sigma_zero']
    rw [ree4_c5_mul, hP1, hP2, hP3, hP5]; simp [hU, sigma_zero']
    ring

/-- **P6 (propagate S → A).** If the "A–S string" coordinates `x₃, x₅` vanish but the S-block
`(x₁, x₂)` is nonzero, some `U_A(s)`-conjugate has `x'₃ ≠ 0 ∨ x'₅ ≠ 0` (and the same
`x₀, x₁, x₂`). -/
theorem ree4_propagate (x : Fin 12 → K) (hx3 : x 3 = 0) (hx5 : x 5 = 0)
    (hS : x 1 ≠ 0 ∨ x 2 ≠ 0) :
    ∃ (s : K) (x' : Fin 12 → K), reeUA hK s * ucElt hK x * (reeUA hK s)⁻¹ = ucElt hK x' ∧
      x' 0 = x 0 ∧ x' 1 = x 1 ∧ x' 2 = x 2 ∧ (x' 3 ≠ 0 ∨ x' 5 ≠ 0) := by
  by_cases h1 : x 1 = 0
  · have h2 : x 2 ≠ 0 := hS.resolve_left (not_not.2 h1)
    obtain ⟨x', he, e0, e1, e2, e3, e5⟩ := conj_UA_coords hK (x 2)⁻¹ x
    refine ⟨(x 2)⁻¹, x', he, e0, e1, e2, Or.inr ?_⟩
    rw [e5, hx5, h1]
    simp [sigma_zero', h2]
  · obtain ⟨x', he, e0, e1, e2, e3, e5⟩ := conj_UA_coords hK (x 1)⁻¹ x
    refine ⟨(x 1)⁻¹, x', he, e0, e1, e2, Or.inl ?_⟩
    rw [e3, hx3]
    simp [h1]

end CFSG.LeanEval.Ore
