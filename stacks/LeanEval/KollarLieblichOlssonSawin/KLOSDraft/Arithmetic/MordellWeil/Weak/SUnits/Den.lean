module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# `units_fg` for number fields: elements with a bounded denominator

For `m : ℕ`, `Den m x` says that `m ^ k * x` is integral over `ℤ` for some `k`; i.e. `x` lies in
`𝓞 K [1/m]`.  A finitely generated `ℤ`-subalgebra of a number field lies in `𝓞 K [1/m]` for some
`m ≥ 1`.
-/

@[expose] public noncomputable section

namespace KLOS.MordellWeil.Weak.SUnits

variable {K : Type*} [Field K] [NumberField K]

/-- `x ∈ 𝓞 K [1/m]`. -/
def Den (m : ℕ) (x : K) : Prop := ∃ k : ℕ, IsIntegral ℤ ((m : K) ^ k * x)

theorem Den.of_isIntegral (m : ℕ) {x : K} (hx : IsIntegral ℤ x) : Den m x :=
  ⟨0, by simpa using hx⟩

theorem Den.mul {m : ℕ} {x y : K} (hx : Den m x) (hy : Den m y) : Den m (x * y) := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨l, hl⟩ := hy
  refine ⟨k + l, ?_⟩
  have e : (m : K) ^ (k + l) * (x * y) = (m : K) ^ k * x * ((m : K) ^ l * y) := by ring
  rw [e]
  exact hk.mul hl

theorem Den.add {m : ℕ} {x y : K} (hx : Den m x) (hy : Den m y) : Den m (x + y) := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨l, hl⟩ := hy
  refine ⟨k + l, ?_⟩
  have h1 : IsIntegral ℤ ((m : K) ^ l * ((m : K) ^ k * x)) :=
    (IsIntegral.pow (isIntegral_algebraMap (x := (m : ℤ))  |> fun h => by simpa using h) l).mul hk
  have h2 : IsIntegral ℤ ((m : K) ^ k * ((m : K) ^ l * y)) :=
    (IsIntegral.pow (isIntegral_algebraMap (x := (m : ℤ))  |> fun h => by simpa using h) k).mul hl
  have e : (m : K) ^ (k + l) * (x + y) =
      (m : K) ^ l * ((m : K) ^ k * x) + (m : K) ^ k * ((m : K) ^ l * y) := by ring
  rw [e]
  exact h1.add h2

theorem Den.mono {m n : ℕ} (h : m ∣ n) {x : K} (hx : Den m x) : Den n x := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨c, rfl⟩ := h
  refine ⟨k, ?_⟩
  have hc : IsIntegral ℤ ((c : K) ^ k) :=
    IsIntegral.pow (isIntegral_algebraMap (x := (c : ℤ)) |> fun h => by simpa using h) k
  have e : ((m * c : ℕ) : K) ^ k * x = (c : K) ^ k * ((m : K) ^ k * x) := by push_cast; ring
  rw [e]
  exact hc.mul hk

/-- `𝓞 K [1/m]` as a `ℤ`-subalgebra. -/
def denAlg (m : ℕ) : Subalgebra ℤ K where
  carrier := {x | Den m x}
  mul_mem' := Den.mul
  add_mem' := Den.add
  algebraMap_mem' r := Den.of_isIntegral m (isIntegral_algebraMap)

theorem exists_den (x : K) : ∃ n : ℕ, 0 < n ∧ Den n x := by
  have hx : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨y, hy, h⟩ := hx.exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy, 1, ?_⟩
  rw [zsmul_eq_mul] at h
  rw [pow_one]
  rcases Int.natAbs_eq y with e | e
  · have : ((y.natAbs : ℕ) : K) = (y : K) := by
      conv_rhs => rw [e]
      simp
    rw [this]; exact h
  · have : ((y.natAbs : ℕ) : K) = -(y : K) := by
      conv_rhs => rw [e]
      simp
    rw [this, neg_mul]; exact h.neg

/-- A finitely generated `ℤ`-subalgebra of a number field lies in `𝓞 K [1/m]` for some `m ≥ 1`. -/
theorem exists_m (R : Subalgebra ℤ K) [Algebra.FiniteType ℤ R] :
    ∃ m : ℕ, 0 < m ∧ R ≤ denAlg m := by
  obtain ⟨s, hs⟩ := (Subalgebra.fg_iff_finiteType R).2 inferInstance
  classical
  have key : ∀ t : Finset K, ∃ m : ℕ, 0 < m ∧ ∀ x ∈ t, Den m x := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | @insert a t _ ih =>
      obtain ⟨m, hm, hmt⟩ := ih
      obtain ⟨n, hn, hna⟩ := exists_den a
      refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hna.mono (Dvd.intro_left _ rfl)
      · exact (hmt x hx).mono (Dvd.intro _ rfl)
  obtain ⟨m, hm, hmt⟩ := key s
  refine ⟨m, hm, ?_⟩
  rw [← hs]
  exact Algebra.adjoin_le fun x hx => hmt x hx

end KLOS.MordellWeil.Weak.SUnits
end
