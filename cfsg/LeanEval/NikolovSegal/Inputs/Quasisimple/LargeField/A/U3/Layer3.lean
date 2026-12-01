module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.A.U3.Layer2

/-!
# Unip3: solving the layer system for the concrete slots
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.A

open Matrix

variable {n : ℕ} {K : Type} [Field K]

theorem hsolve_concrete {L : ℕ} (σ : Fin (L + 1) → (K ≃+* K)) (ε : Fin (L + 1) → ℕ)
    (lu : Fin L → Kˣ)
    (hsur : ∀ (b : Bool × Bool) (y : K), ∃ t : Fin L → K, y = ∑ j : Fin L,
      ((if ε j.succ = 0 then 1 else if b.2 then 1 else -1) *
        (if b.1 then (lu j : K) * σ j.succ (lu j) else ((lu j : K) * σ j.succ (lu j))⁻¹) *
        σ j.succ (σ j.succ (t j)) - t j))
    {k : ℕ} (hk : 3 ≤ k) (hodd : k % 2 = 1) (b1 b2 : ℕ → K)
    (hb1 : ∀ a, ¬ a + k < n → b1 a = 0) (hb2 : ∀ a, ¬ a + k + 1 < n → b2 a = 0) :
    ∃ t : Fin (L + 1) → ℕ → K,
      ∑ i, (actv (etas n lu i) (σ i) (ε i) k (trk n K k (t i)) - trk n K k (t i)) = b1 ∧
      ∑ i, (if i = 0 then Du n K k (actv (etas n lu i) (σ i) (ε i) k (trk n K k (t i))) else 0) =
          b2 := by
  classical
  set z : ℕ → K := fun a => if a + k < n then ∑ l ∈ Finset.range a, b2 l else 0 with hzdef
  have hz : ∀ a, ¬ a + k < n → z a = 0 := fun a h => by simp [hzdef, h]
  obtain ⟨t0, ht0⟩ := actv_one_surj (σ 0) (ε 0) k z hz
  have hη0 : etas n lu 0 = fun _ : Fin n => (1 : Kˣ) := by simp [etas]
  set r : ℕ → K := fun a => b1 a - z a + trk n K k t0 a with hrdef
  have hcoord : ∀ a, ∃ w : Fin L → K, r a = ∑ j : Fin L,
      ((if ε j.succ = 0 then 1 else if (u3_cls n K k a).2 then 1 else -1) *
        (if (u3_cls n K k a).1 then (lu j : K) * σ j.succ (lu j)
          else ((lu j : K) * σ j.succ (lu j))⁻¹) *
        σ j.succ (σ j.succ (w j)) - w j) := fun a => hsur (u3_cls n K k a) (r a)
  choose w hw using hcoord
  set s : Fin L → ℕ → K := fun j a => w a j with hsdef
  set t : Fin (L + 1) → ℕ → K :=
    Fin.cons t0 (fun j => actv (etaF n (lu j)) (σ j.succ) (ε j.succ) k (s j) + s j) with htdef
  have key : ∀ (j : Fin L) (a : ℕ), a + k < n →
      (actv (etas n lu j.succ) (σ j.succ) (ε j.succ) k (trk n K k (t j.succ)) -
        trk n K k (t j.succ)) a =
      (if ε j.succ = 0 then 1 else if (u3_cls n K k a).2 then 1 else -1) *
        (if (u3_cls n K k a).1 then (lu j : K) * σ j.succ (lu j)
          else ((lu j : K) * σ j.succ (lu j))⁻¹) *
        σ j.succ (σ j.succ (s j a)) - s j a := by
    intro j a ha
    have e1 : etas n lu j.succ = etaF n (lu j) := by simp [etas]
    have e2 : t j.succ = actv (etaF n (lu j)) (σ j.succ) (ε j.succ) k (s j) + s j := by
      simp [htdef]
    rw [e1, e2, Pi.sub_apply, actv_trk, actv_add]
    have e3 : trk n K k (actv (etaF n (lu j)) (σ j.succ) (ε j.succ) k (s j) + s j) a =
        actv (etaF n (lu j)) (σ j.succ) (ε j.succ) k (s j) a + s j a := by
      simp [trk, ha]
    rw [e3, Pi.add_apply, A2_class (lu j) (σ j.succ) k (by omega) hodd (s j) ha]
    ring
  refine ⟨t, ?_, ?_⟩
  · funext a
    rw [Finset.sum_apply, Fin.sum_univ_succ]
    by_cases ha : a + k < n
    · have h0 : (actv (etas n lu 0) (σ 0) (ε 0) k (trk n K k (t 0)) - trk n K k (t 0)) a =
          z a - trk n K k t0 a := by
        rw [hη0]
        simp only [htdef, Fin.cons_zero, Pi.sub_apply]
        rw [ht0]
      rw [h0]
      have : ∑ j : Fin L, (actv (etas n lu j.succ) (σ j.succ) (ε j.succ) k (trk n K k (t j.succ)) -
          trk n K k (t j.succ)) a = r a := by
        rw [hw a]
        exact Finset.sum_congr rfl fun j _ => key j a ha
      rw [this, hrdef]
      ring
    · have hT : ∀ i : Fin (L + 1), (actv (etas n lu i) (σ i) (ε i) k (trk n K k (t i)) -
          trk n K k (t i)) a = 0 := by
        intro i
        rw [Pi.sub_apply, actv_out _ _ _ _ _ ha]
        simp [trk, ha]
      simp only [hT, Finset.sum_const_zero, add_zero]
      exact (hb1 a ha).symm
  · funext a
    rw [Finset.sum_apply, Fin.sum_univ_succ]
    have hrest : ∀ j : Fin L, (if (j.succ : Fin (L + 1)) = 0 then
        Du n K k (actv (etas n lu j.succ) (σ j.succ) (ε j.succ) k (trk n K k (t j.succ))) else
            0) a = 0 := by
      intro j
      rw [if_neg (Fin.succ_ne_zero j)]; rfl
    simp only [hrest, Finset.sum_const_zero, add_zero]
    rw [if_pos trivial, hη0]
    simp only [htdef, Fin.cons_zero]
    rw [ht0]
    by_cases ha : a + k + 1 < n
    · simp only [Du, if_pos ha, hzdef]
      rw [if_pos (by omega), if_pos (by omega), Finset.sum_range_succ]
      ring
    · rw [hb2 a ha]
      simp [Du, ha]

end NikolovSegal.Quasisimple.LargeField.A
