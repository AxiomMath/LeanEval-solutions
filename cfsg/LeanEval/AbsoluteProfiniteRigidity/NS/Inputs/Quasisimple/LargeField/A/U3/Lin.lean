module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.U3.Mat
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.U3.Act
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.U3.Induct

/-!
# Unip3: from a solvable linear system on layer vectors to `hstep`
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.A

open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- Truncation to the range `a + k < n`. -/
@[expose] def trk (n : ℕ) (K : Type) [Field K] (k : ℕ) (t : ℕ → K) (a : ℕ) : K :=
  if a + k < n then t a else 0

theorem L2_Pel_zero {k : ℕ} (hk : 2 ≤ k) (t : ℕ → K) :
    L2 n K k (Pel k (by omega) t 0) = (trk n K k t, 0) := by
  have e : (((Pel k (by omega) t 0 : SL n K)) : Matrix (Fin n) (Fin n) K) - 1 = Bmat n K k t := by
    rw [Pel_val, Bmat_zero]; abel
  unfold L2
  rw [e]
  refine Prod.ext ?_ ?_
  · funext a
    dsimp only
    by_cases h : a + k < n
    · rw [lay_Bmat_self k t a h]; simp [trk, h]
    · simp [u3_lay, trk, h]
  · exact lay_Bmat_ne (by omega) t

theorem step_of_linear {r : ℕ} (β : Fin r → MulAut (SL n K))
    (hβ : ∀ i, ∀ m, ∀ x ∈ Ulay n K m, β i x ∈ Ulay n K m) {k : ℕ} (hk : 2 ≤ k)
    (Lin : Fin r → (ℕ → K) → (ℕ → K) × (ℕ → K))
    (hLin : ∀ i t, L2 n K k (β i (Pel k (by omega) t 0)) = Lin i (trk n K k t))
    (hsolve : ∀ b1 b2 : ℕ → K, (∀ a, ¬ a + k < n → b1 a = 0) → (∀ a, ¬ a + k + 1 < n → b2 a = 0) →
      ∃ t : Fin r → ℕ → K,
      ∑ i, ((Lin i (trk n K k (t i))).1 - trk n K k (t i)) = b1 ∧
      ∑ i, (Lin i (trk n K k (t i))).2 = b2) :
    ∀ b ∈ Ulay n K k, ∃ x' : Fin r → SL n K, (∀ i, x' i ∈ Ulay n K k) ∧
      Cong n K (k + 2) (prodFin fun i => twComm (β i) (x' i)) b := by
  intro b hb
  obtain ⟨t, h1, h2⟩ := hsolve (L2 n K k b).1 (L2 n K k b).2
    (fun a ha => lay_apply_of_ge k _ a ha) (fun a ha => lay_apply_of_ge (k + 1) _ a (by omega))
  refine ⟨fun i => Pel k (by omega) (t i) 0, fun i => Pel_mem_Ulay _ _ _, ?_⟩
  have hd : ∀ i, twComm (β i) (Pel k (by omega) (t i) 0) ∈ Ulay n K k :=
    fun i => twComm_mem_Ulay (β i) (hβ i) (Pel_mem_Ulay _ _ _)
  rw [cong_iff_L2 hk (prodFin_mem_Ulay hd) hb, L2_prod hk r _ hd]
  have hL : ∀ i, L2 n K k (twComm (β i) (Pel k (by omega) (t i) 0)) =
      ((Lin i (trk n K k (t i))).1 - trk n K k (t i), (Lin i (trk n K k (t i))).2) := by
    intro i
    have hx := Pel_mem_Ulay (n := n) (K := K) (k := k) (by omega) (t i) 0
    have hbx := hβ i k _ hx
    unfold twComm
    rw [L2_mul hk (inv_mem hx) hbx, L2_inv hk hx, hLin, L2_Pel_zero hk]
    ext a <;> simp [sub_eq_add_neg, add_comm]
  simp only [hL]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]; exact h1
  · rw [Prod.snd_sum]; exact h2

end NikolovSegal.Quasisimple.LargeField.A
