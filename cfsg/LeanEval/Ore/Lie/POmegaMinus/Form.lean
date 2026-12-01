module

public import LeanEval.Ore.Lie.POmegaMinus.Defs

/-!
# The polar form of `Q = Σ xᵢyᵢ + u² + b u v + c v²` (any characteristic)
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

variable {m : ℕ} {K : Type} [Field K]

/-- Polar form `B(v,w) = Q(v+w) - Q(v) - Q(w)`, written out. -/
@[expose] def Bf (b c : K) (v w : Idx m → K) : K :=
  ∑ i, (v (.inl i) * w (.inr (.inl i)) + v (.inr (.inl i)) * w (.inl i)) +
    (2 * (v (.inr (.inr 0)) * w (.inr (.inr 0))) +
      b * (v (.inr (.inr 0)) * w (.inr (.inr 1)) + v (.inr (.inr 1)) * w (.inr (.inr 0))) +
      2 * c * (v (.inr (.inr 1)) * w (.inr (.inr 1))))

theorem Q_add {b c : K} (v w : Idx m → K) :
    Q m K b c (v + w) = Q m K b c v + Q m K b c w + Bf b c v w := by
  unfold Q CFSG.MatrixModel.minusQuadCore Bf
  simp only [Pi.add_apply]
  have : ∀ i : Fin m, (v (.inl i) + w (.inl i)) * (v (.inr (.inl i)) + w (.inr (.inl i))) =
      v (.inl i) * v (.inr (.inl i)) + w (.inl i) * w (.inr (.inl i)) +
        (v (.inl i) * w (.inr (.inl i)) + v (.inr (.inl i)) * w (.inl i)) := fun i => by ring
  simp only [this, Finset.sum_add_distrib]
  ring

theorem Bf_comm {b c : K} (v w : Idx m → K) : Bf b c v w = Bf b c w v := by
  unfold Bf
  have : ∀ i : Fin m, v (.inl i) * w (.inr (.inl i)) + v (.inr (.inl i)) * w (.inl i) =
      w (.inl i) * v (.inr (.inl i)) + w (.inr (.inl i)) * v (.inl i) := fun i => by ring
  simp only [this]
  ring

theorem Bf_add_left {b c : K} (u v w : Idx m → K) :
    Bf b c (u + v) w = Bf b c u w + Bf b c v w := by
  unfold Bf
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem Bf_smul_left {b c : K} (r : K) (v w : Idx m → K) : Bf b c (r • v) w = r * Bf b c v w := by
  unfold Bf
  simp only [Pi.smul_apply, smul_eq_mul]
  have : ∑ x : Fin m, (r * v (.inl x) * w (.inr (.inl x)) + r * v (.inr (.inl x)) * w (.inl x)) =
      r * ∑ i : Fin m, (v (.inl i) * w (.inr (.inl i)) + v (.inr (.inl i)) * w (.inl i)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]; ring

theorem Bf_sub_left {b c : K} (u v w : Idx m → K) :
    Bf b c (u - v) w = Bf b c u w - Bf b c v w := by
  have := Bf_add_left (b := b) (c := c) (u - v) v w
  rw [sub_add_cancel] at this
  linear_combination (-1 : K) * this

theorem Bf_add_right {b c : K} (u v w : Idx m → K) :
    Bf b c u (v + w) = Bf b c u v + Bf b c u w := by
  rw [Bf_comm, Bf_add_left, Bf_comm (v := v), Bf_comm (v := w)]

theorem Bf_smul_right {b c : K} (r : K) (v w : Idx m → K) : Bf b c v (r • w) = r * Bf b c v w := by
  rw [Bf_comm, Bf_smul_left, Bf_comm]

theorem Bf_sub_right {b c : K} (u v w : Idx m → K) :
    Bf b c u (v - w) = Bf b c u v - Bf b c u w := by
  rw [Bf_comm, Bf_sub_left, Bf_comm (v := v), Bf_comm (v := w)]

theorem Bf_self {b c : K} (v : Idx m → K) : Bf b c v v = 2 * Q m K b c v := by
  unfold Bf Q CFSG.MatrixModel.minusQuadCore
  have : ∀ i : Fin m, v (.inl i) * v (.inr (.inl i)) + v (.inr (.inl i)) * v (.inl i) =
      2 * (v (.inl i) * v (.inr (.inl i))) := fun i => by ring
  simp only [this, ← Finset.mul_sum]
  ring

theorem Q_smul {b c : K} (r : K) (v : Idx m → K) : Q m K b c (r • v) = r ^ 2 * Q m K b c v := by
  unfold Q CFSG.MatrixModel.minusQuadCore
  simp only [Pi.smul_apply, smul_eq_mul]
  have : ∑ x : Fin m, r * v (.inl x) * (r * v (.inr (.inl x))) =
      r ^ 2 * ∑ i : Fin m, v (.inl i) * v (.inr (.inl i)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]; ring

end CFSG.LeanEval.Ore.OmegaMinus
