module

public import LeanEval.Ore.Sporadic.B3B.HeisHom
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The homomorphism `Heis → G` of a Heisenberg presentation

Given `H : HPres G` (generators `r_0,…,r_{n-1}` and `z`) the map
`⟨v, a⟩ ↦ (∏ r_i^{v_i}) · z^{a + q v}` is a homomorphism from the Heisenberg group of the alternating form
`B(v,w) = Σ_{j<i} ω_ji (v_j w_i − v_i w_j)`, where `q v = Σ_{j<i} ω_ji v_i v_j`.
-/

public section

namespace CFSG.LeanEval.Ore.B3B

variable {G : Type*} [Group G]

namespace HPres

variable (H : HPres G) (n : ℕ)

/-- extension of `v : Fin n → 𝔽₃` by zero to `ℕ` -/
@[expose] def ext (v : Fin n → F3) : ℕ → F3 := fun i => if h : i < n then v ⟨i, h⟩ else 0

theorem ext_add (v w : Fin n → F3) : ext n (v + w) = ext n v + ext n w := by
  funext i; unfold ext; by_cases h : i < n <;> simp [h]

theorem ext_smul (c : F3) (v : Fin n → F3) : ext n (c • v) = c • ext n v := by
  funext i; unfold ext; by_cases h : i < n <;> simp [h]

/-- double sum over `j < i < n` -/
@[expose] def S (f : ℕ → ℕ → F3) : F3 := ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, f i j

theorem S_add (f g : ℕ → ℕ → F3) : S n (fun i j => f i j + g i j) = S n f + S n g := by
  simp [S, Finset.sum_add_distrib]

theorem S_smul (c : F3) (f : ℕ → ℕ → F3) : S n (fun i j => c * f i j) = c * S n f := by
  simp [S, Finset.mul_sum]

theorem S_congr {f g : ℕ → ℕ → F3} (h : ∀ i j, f i j = g i j) : S n f = S n g := by
  simp [S, h]

/-- the alternating form `B(v,w) = Σ_{j<i} ω_ji (v_j w_i − v_i w_j)` -/
@[expose] def Bv (v w : Fin n → F3) : F3 :=
  S n (fun i j => H.ω j i * (ext n v j * ext n w i - ext n v i * ext n w j))

/-- the quadratic correction `q v = Σ_{j<i} ω_ji v_i v_j` -/
@[expose] def qv (v : Fin n → F3) : F3 := S n (fun i j => H.ω j i * (ext n v i * ext n v j))

theorem Bv_alt (v : Fin n → F3) : Bv H n v v = 0 := by
  unfold Bv
  have : S n (fun i j => H.ω j i * (ext n v j * ext n v i - ext n v i * ext n v j)) =
      S n (fun _ _ => 0) := S_congr n (fun i j => by ring)
  rw [this]; simp [S]

/-- the bundled alternating form -/
@[expose] def altForm (H : HPres G) (n : ℕ) : AltForm (Fin n → F3) where
  B := LinearMap.mk₂ F3 (Bv H n)
    (fun v v' w => by
      unfold Bv; rw [← S_add]; apply S_congr; intro i j; simp [ext_add]; ring)
    (fun c v w => by
      unfold Bv; rw [smul_eq_mul, ← S_smul]; apply S_congr; intro i j; simp [ext_smul]; ring)
    (fun v w w' => by
      unfold Bv; rw [← S_add]; apply S_congr; intro i j; simp [ext_add]; ring)
    (fun c v w => by
      unfold Bv; rw [smul_eq_mul, ← S_smul]; apply S_congr; intro i j; simp [ext_smul]; ring)
  alt := Bv_alt H n

theorem altForm_B (v w : Fin n → F3) : (altForm H n).B v w = Bv H n v w := rfl

theorem E_eq (v w : Fin n → F3) :
    H.E n (ext n v) (ext n w) = S n (fun i j => -(ext n v i * (H.ω j i * ext n w j))) := by
  unfold HPres.E HPres.mv S
  simp [Finset.mul_sum, Finset.sum_neg_distrib]

/-- the cocycle identity making `φ` a homomorphism -/
theorem cocycle (v w : Fin n → F3) :
    H.E n (ext n v) (ext n w) + qv H n v + qv H n w = 2 * Bv H n v w + qv H n (v + w) := by
  have h3 : (3 : F3) = 0 := by decide
  rw [E_eq]
  unfold qv Bv
  calc S n (fun i j => -(ext n v i * (H.ω j i * ext n w j))) +
        S n (fun i j => H.ω j i * (ext n v i * ext n v j)) +
        S n (fun i j => H.ω j i * (ext n w i * ext n w j))
      = S n (fun i j => -(ext n v i * (H.ω j i * ext n w j)) + H.ω j i * (ext n v i * ext n v j)
          + H.ω j i * (ext n w i * ext n w j)) := by rw [← S_add, ← S_add]
    _ = S n (fun i j => 2 * (H.ω j i * (ext n v j * ext n w i - ext n v i * ext n w j))
          + H.ω j i * (ext n (v + w) i * ext n (v + w) j)) := by
        apply S_congr; intro i j
        simp only [ext_add, Pi.add_apply]
        linear_combination (-(H.ω j i * ext n v j * ext n w i)) * h3
    _ = 2 * S n (fun i j => H.ω j i * (ext n v j * ext n w i - ext n v i * ext n w j))
          + S n (fun i j => H.ω j i * (ext n (v + w) i * ext n (v + w) j)) := by
        rw [S_add, S_smul]

end HPres

end CFSG.LeanEval.Ore.B3B
