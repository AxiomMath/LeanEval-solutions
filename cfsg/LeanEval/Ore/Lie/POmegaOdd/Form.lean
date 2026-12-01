module

public import LeanEval.Ore.Lie.POmegaOdd.Torus

/-!
# The bilinear form of `Q = Σ xᵢyᵢ + z²` and isometries
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- Polar form `B(v,w) = Q(v+w) - Q(v) - Q(w)`, written out. -/
@[expose] def Bf (v w : Ix n → K) : K :=
  ∑ i, (v (.inl i) * w (.inr (.inl i)) + v (.inr (.inl i)) * w (.inl i)) +
    2 * (v (.inr (.inr ())) * w (.inr (.inr ())))

theorem Q_add (v w : Ix n → K) :
    StatedQuadOdd n K (v + w) = StatedQuadOdd n K v + StatedQuadOdd n K w + Bf v w := by
  unfold StatedQuadOdd Bf
  simp only [Pi.add_apply]
  have : ∀ i : Fin n, (v (.inl i) + w (.inl i)) * (v (.inr (.inl i)) + w (.inr (.inl i))) =
      v (.inl i) * v (.inr (.inl i)) + w (.inl i) * w (.inr (.inl i)) +
        (v (.inl i) * w (.inr (.inl i)) + v (.inr (.inl i)) * w (.inl i)) := fun i => by ring
  simp only [this, Finset.sum_add_distrib]
  ring

theorem Bf_comm (v w : Ix n → K) : Bf v w = Bf w v := by
  unfold Bf
  have : ∀ i : Fin n, v (.inl i) * w (.inr (.inl i)) + v (.inr (.inl i)) * w (.inl i) =
      w (.inl i) * v (.inr (.inl i)) + w (.inr (.inl i)) * v (.inl i) := fun i => by ring
  simp only [this]
  ring

theorem Bf_add_left (u v w : Ix n → K) : Bf (u + v) w = Bf u w + Bf v w := by
  unfold Bf
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem Bf_smul_left (c : K) (v w : Ix n → K) : Bf (c • v) w = c * Bf v w := by
  unfold Bf
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [mul_add]
  congr 1
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  · ring

theorem Bf_sub_left (u v w : Ix n → K) : Bf (u - v) w = Bf u w - Bf v w := by
  have := Bf_add_left (u - v) v w
  rw [sub_add_cancel] at this
  linear_combination (-1 : K) * this

theorem Bf_add_right (u v w : Ix n → K) : Bf u (v + w) = Bf u v + Bf u w := by
  rw [Bf_comm, Bf_add_left, Bf_comm v, Bf_comm w]

theorem Bf_smul_right (c : K) (v w : Ix n → K) : Bf v (c • w) = c * Bf v w := by
  rw [Bf_comm, Bf_smul_left, Bf_comm]

theorem Bf_self (v : Ix n → K) : Bf v v = 2 * StatedQuadOdd n K v := by
  unfold Bf StatedQuadOdd
  have : ∀ i : Fin n, v (.inl i) * v (.inr (.inl i)) + v (.inr (.inl i)) * v (.inl i) =
      2 * (v (.inl i) * v (.inr (.inl i))) := fun i => by ring
  simp only [this, ← Finset.mul_sum]
  ring

theorem Q_smul (c : K) (v : Ix n → K) :
    StatedQuadOdd n K (c • v) = c ^ 2 * StatedQuadOdd n K v := by
  unfold StatedQuadOdd
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [mul_add]
  congr 1
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  · ring

end CFSG.LeanEval.Ore
