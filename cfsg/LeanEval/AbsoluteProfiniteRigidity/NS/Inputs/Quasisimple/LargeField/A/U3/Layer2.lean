module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.U3.Layer1

/-!
# Unip3: solving the layer equations
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.A

open Matrix

variable {n : ℕ} {K : Type} [Field K]

theorem actv_one_surj (σ : K ≃+* K) (ε k : ℕ) (z : ℕ → K) (hz : ∀ a, ¬ a + k < n → z a = 0) :
    ∃ t : ℕ → K, actv (fun _ : Fin n => (1 : Kˣ)) σ ε k (trk n K k t) = z := by
  by_cases hε : ε = 0
  · refine ⟨fun a => σ.symm (z a), ?_⟩
    funext a
    by_cases h : a + k < n
    · simp [actv, Tpow, hε, mD, h, trk]
    · rw [actv_out _ σ ε k _ h, hz a h]
  · refine ⟨fun b => σ.symm (z (n - 1 - k - b)) / cT n K k (n - 1 - k - b), ?_⟩
    funext a
    by_cases h : a + k < n
    · have hp : n - 1 - k - a + k < n := by omega
      have hpp : n - 1 - k - (n - 1 - k - a) = a := by omega
      have hc : cT n K k a ≠ 0 := by
        rcases cT_pm (n := n) (K := K) k a h with h1 | h1 <;> rw [h1] <;> simp
      simp only [actv, Tpow, hε, if_false]
      rw [Tv_eq k _ a h]
      simp only [trk, hp, if_true, hpp, mD, h, dif_pos]
      simp [mul_div_cancel₀ _ hc, hc]
    · rw [actv_out _ σ ε k _ h, hz a h]


/-- Slot data: `η₀ = 1`, `η_{j+1} = diag(lu_j^{e_x})`. -/
@[expose] def etas (n : ℕ) {L : ℕ} (lu : Fin L → Kˣ) : Fin (L + 1) → Fin n → Kˣ :=
  Fin.cons (fun _ => 1) (fun j => etaF n (lu j))

theorem cT_mul_pm (k a : ℕ) (h : a + k < n) (h' : n - 1 - k - a + k < n) :
    cT n K k a * cT n K k (n - 1 - k - a) = 1 ∨ cT n K k a * cT n K k (n - 1 - k - a) = -1 := by
  rcases cT_pm (n := n) (K := K) k a h with h1 | h1 <;>
    rcases cT_pm (n := n) (K := K) k (n - 1 - k - a) h' with h2 | h2 <;> simp [h1, h2]

/-- The class of a coordinate. -/
@[expose] noncomputable def u3_cls (n : ℕ) (K : Type) [Field K] (k a : ℕ) : Bool × Bool := by
  classical
  exact (decide (epat n a - epat n (a + k) = 1), decide (cT n K k a * cT n K k (n - 1 - k - a) = 1))

theorem A2_class (lu : Kˣ) (σ : K ≃+* K) {ε : ℕ} (k : ℕ) (hk : 1 ≤ k) (hodd : k % 2 = 1)
    (v : ℕ → K) {a : ℕ} (h : a + k < n) :
    actv (etaF n lu) σ ε k (actv (etaF n lu) σ ε k v) a =
      (if ε = 0 then 1 else if (u3_cls n K k a).2 then 1 else -1) *
        (if (u3_cls n K k a).1 then (lu : K) * σ lu else ((lu : K) * σ lu)⁻¹) * σ (σ (v a)) := by
  rw [A2_formula lu σ k hodd v h]
  have hp : n - 1 - k - a + k < n := by omega
  have hd := epat_odd n a (a + k) (by omega) h (by omega)
  congr 2
  · by_cases hε : ε = 0
    · simp [hε]
    · simp only [hε, if_false, u3_cls]
      have hκ := cT_mul_pm (n := n) (K := K) k a h hp
      by_cases hk1 : cT n K k a * cT n K k (n - 1 - k - a) = 1
      · simp [hk1]
      · have h2 := hκ.resolve_left hk1
        simp only [decide_eq_true_eq, hk1, if_false]
        exact h2
  · rcases hd with hd | hd
    · simp [u3_cls, hd]
    · have : ¬ (epat n a - epat n (a + k) = 1) := by omega
      simp [u3_cls, hd, this, _root_.zpow_neg_one]

end NikolovSegal.Quasisimple.LargeField.A
