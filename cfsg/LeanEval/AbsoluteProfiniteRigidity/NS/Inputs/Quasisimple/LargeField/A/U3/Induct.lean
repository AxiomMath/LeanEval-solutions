module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.U3.Mat

/-!
# Unip3: the induction over odd layers (abstract in the automorphisms)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.A

open Matrix

variable {n : ℕ} {K : Type} [Field K]

theorem Ulay_eq_one {m : ℕ} (hm : n ≤ m) {g : SL n K} (hg : g ∈ Ulay n K m) : g = 1 := by
  rw [dist_one_sub] at hg
  apply Subtype.ext
  ext i j
  have := hg i j (by have := j.isLt; omega)
  rw [Matrix.sub_apply] at this
  exact sub_eq_zero.1 this

theorem twComm_mem_Ulay {m : ℕ} (β : MulAut (SL n K)) (hβ : ∀ m, ∀ x ∈ Ulay n K m, β x ∈ Ulay n K m)
    {x : SL n K} (hx : x ∈ Ulay n K m) : twComm β x ∈ Ulay n K m :=
  mul_mem (inv_mem hx) (hβ m x hx)

theorem twComm_mul_cong {m : ℕ} (β : MulAut (SL n K)) (hβ : ∀ m, ∀ x ∈ Ulay n K m, β x ∈ Ulay n K m)
    {x x' : SL n K} (hx : x ∈ Ulay n K 3) (hx' : x' ∈ Ulay n K m) (hm : 1 ≤ m) :
    Cong n K (m + 2) (twComm β (x * x')) (twComm β x * twComm β x') := by
  have h : twComm β (x * x') = (x'⁻¹ * twComm β x * x') * twComm β x' := by
    simp only [twComm, map_mul]; group
  rw [h]
  have hc : twComm β x ∈ Ulay n K 3 := twComm_mem_Ulay β hβ hx
  have h1 : Cong n K (m + 2) (twComm β x * x') (x' * twComm β x) :=
    cong_mono (by omega) (cong_comm (by omega) hm hc hx')
  have h2 : Cong n K (m + 2) (x'⁻¹ * (twComm β x * x')) (x'⁻¹ * (x' * twComm β x)) :=
    cong_mul_left _ h1
  rw [inv_mul_cancel_left, ← mul_assoc] at h2
  exact cong_mul_right h2 (uplus_of_ulay (twComm_mem_Ulay β hβ hx'))

theorem induct_layers {r : ℕ} (β : Fin r → MulAut (SL n K))
    (hβ : ∀ i, ∀ m, ∀ x ∈ Ulay n K m, β i x ∈ Ulay n K m)
    (hstep : ∀ k, 3 ≤ k → k % 2 = 1 → ∀ b ∈ Ulay n K k, ∃ x' : Fin r → SL n K,
      (∀ i, x' i ∈ Ulay n K k) ∧ Cong n K (k + 2) (prodFin fun i => twComm (β i) (x' i)) b) :
    ∀ b ∈ Ulay n K 3, ∃ x : Fin r → SL n K, (∀ i, x i ∈ Ulay n K 3) ∧
      b = prodFin fun i => twComm (β i) (x i) := by
  have P : ∀ j : ℕ, ∀ b ∈ Ulay n K 3, ∃ x : Fin r → SL n K, (∀ i, x i ∈ Ulay n K 3) ∧
      Cong n K (3 + 2 * j) (prodFin fun i => twComm (β i) (x i)) b := by
    intro j
    induction j with
    | zero =>
      intro b hb
      refine ⟨fun _ => 1, fun _ => one_mem _, ?_⟩
      simp only [twComm, inv_one, map_one, mul_one]
      have : prodFin (fun _ : Fin r => (1 : SL n K)) = 1 := by simp [prodFin]
      rw [this]
      unfold Cong; simpa using hb
    | succ j ih =>
      intro b hb
      obtain ⟨x, hx, hc⟩ := ih b hb
      set m := 3 + 2 * j with hm
      set Px := prodFin fun i => twComm (β i) (x i) with hPx
      have hPxm : Px ∈ Ulay n K 3 := prodFin_mem_Ulay fun i => twComm_mem_Ulay (β i) (hβ i) (hx i)
      have hb' : Px⁻¹ * b ∈ Ulay n K m := hc
      obtain ⟨x', hx', hc'⟩ := hstep m (by omega) (by omega) _ hb'
      refine ⟨fun i => x i * x' i, fun i => mul_mem (hx i) (Ulay_mono (by omega) (hx' i)), ?_⟩
      have f1 : Cong n K (m + 2) (prodFin fun i => twComm (β i) (x i * x' i))
          (prodFin fun i => twComm (β i) (x i) * twComm (β i) (x' i)) :=
        cong_prod_ofFn r _ _ (fun i => uplus_of_ulay (twComm_mem_Ulay (β i) (hβ i)
          (mul_mem (hx i) (Ulay_mono (by omega) (hx' i)))))
          (fun i => twComm_mul_cong (β i) (hβ i) (hx i) (hx' i) (by omega))
      have f2 := cong_prod_split (a := 3) (b := m) (m := m + 2) (by omega) (by omega) (by omega) r
        (fun i => twComm (β i) (x i)) (fun i => twComm (β i) (x' i))
        (fun i => twComm_mem_Ulay (β i) (hβ i) (hx i))
        (fun i => twComm_mem_Ulay (β i) (hβ i) (hx' i))
      have f3 : Cong n K (m + 2) (Px * prodFin fun i => twComm (β i) (x' i)) (Px * (Px⁻¹ * b)) :=
        cong_mul_left Px hc'
      rw [mul_inv_cancel_left] at f3
      have : 3 + 2 * (j + 1) = m + 2 := by omega
      rw [this]
      exact cong_trans f1 (cong_trans f2 f3)
  intro b hb
  obtain ⟨x, hx, hc⟩ := P n b hb
  refine ⟨x, hx, ?_⟩
  have := Ulay_eq_one (by omega) hc
  unfold Cong at this
  exact (inv_mul_eq_one.1 this).symm

end NikolovSegal.Quasisimple.LargeField.A
