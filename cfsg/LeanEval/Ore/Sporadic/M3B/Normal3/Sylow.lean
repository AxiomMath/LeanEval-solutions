module

public import LeanEval.Ore.Sporadic.M3B.Normal3.Check

/-!
# M-3B P10′: the explicit subgroup `P̄` has order `3^7`, and its centre is small
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M3B.N3

/-- Generators of `P̄`. -/
@[expose] noncomputable def pU (i : ℕ) : GLt := Wg (pw i)

/-- The explicit Sylow candidate. -/
@[expose] noncomputable def Pbar : Subgroup GLt := Subgroup.closure {pU 0, pU 1, pU 2}

theorem pU_mem (i : ℕ) (hi : i < 3) : pU i ∈ Pbar := by
  apply Subgroup.subset_closure
  interval_cases i <;> simp

theorem cMat_pU (i : ℕ) (hi : i < 3) : cMat ((pU i : GLt) : Mat) = pcLit i := by
  unfold pU
  rw [cMat_Wg _ (letters_ok i hi), pc_ok i hi]

theorem reach (n : ℕ) (hn : n < 2187) : ∃ A ∈ Pbar, cMat (A : Mat) = elt n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | h0
    · exact ⟨1, Pbar.one_mem, by rw [Units.val_one, cId_ok, tree_ok.1]⟩
    · obtain ⟨hl, hlab, hr⟩ := (tree_ok.2 n hn h0)
      obtain ⟨A, hA, hc⟩ := ih _ hl (by omega)
      refine ⟨A * pU (lab n), Pbar.mul_mem hA (pU_mem _ hlab), ?_⟩
      rw [Units.val_mul, cMat_mul, hc, cMat_pU _ hlab]
      exact hr.symm

theorem card_ge : 2187 ≤ Nat.card Pbar := by
  choose! A hA hc using reach
  have hmono : ∀ a b, a < b → b < 2187 → elt (perm a) < elt (perm b) := by
    intro a b hab hb
    induction b, hab using Nat.le_induction with
    | base => exact perm_ok.2 a (by omega)
    | succ b hab ih =>
      exact (ih (by omega)).trans (perm_ok.2 b (by omega))
  have hinj : Function.Injective (fun i : Fin 2187 => (⟨A (perm i), hA _ (perm_ok.1 i i.2)⟩ : Pbar)) := by
    intro a b hab
    have h1 : A (perm a) = A (perm b) := congrArg Subtype.val hab
    have h2 : elt (perm a) = elt (perm b) := by
      rw [← hc _ (perm_ok.1 a a.2), ← hc _ (perm_ok.1 b b.2), h1]
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h) : (a : ℕ) ≠ b) with h | h
    · exact absurd h2 (ne_of_lt (hmono a b h b.2))
    · exact absurd h2 (ne_of_gt (hmono b a h a.2))
  have := Nat.card_le_card_of_injective _ hinj
  simpa using this

theorem mem_elt_of_mem (x : GLt) (hx : x ∈ Pbar) : ∃ n < 2187, cMat (x : Mat) = elt n := by
  have key : ∀ y ∈ Pbar, ∀ x : GLt, (∃ n < 2187, cMat (x : Mat) = elt n) →
      ∃ n < 2187, cMat ((x * y : GLt) : Mat) = elt n := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem y hy =>
      rintro x ⟨n, hn, hxn⟩
      have hc : ∀ i < 3, ∃ m < 2187, cMat ((x * pU i : GLt) : Mat) = elt m := by
        intro i hi
        obtain ⟨hm, he⟩ := closed_ok n hn i hi
        exact ⟨idx n i, hm, by rw [Units.val_mul, cMat_mul, hxn, cMat_pU i hi, he]⟩
      rcases hy with rfl | rfl | rfl
      · exact hc 0 (by norm_num)
      · exact hc 1 (by norm_num)
      · exact hc 2 (by norm_num)
    | one => intro x hx; simpa using hx
    | mul a b _ _ ha hb =>
      intro x hx
      rw [← mul_assoc]; exact hb _ (ha x hx)
    | inv a _ ha =>
      intro x hx
      have hpow : ∀ k : ℕ, ∀ x : GLt, (∃ n < 2187, cMat (x : Mat) = elt n) →
          ∃ n < 2187, cMat ((x * a ^ k : GLt) : Mat) = elt n := by
        intro k
        induction k with
        | zero => intro x hx; simpa using hx
        | succ k ih => intro x hx; rw [pow_succ, ← mul_assoc]; exact ha _ (ih x hx)
      have hord : 0 < orderOf a := orderOf_pos a
      have : a⁻¹ = a ^ (orderOf a - 1) := by
        rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel hord, pow_orderOf_eq_one]
      rw [this]; exact hpow _ x hx
  have := key x hx 1 ⟨0, by norm_num, by rw [Units.val_one, cId_ok, tree_ok.1]⟩
  simpa using this

theorem card_Pbar : Nat.card Pbar = 2187 := by
  refine le_antisymm ?_ card_ge
  choose! f hf hfc using fun x : Pbar => mem_elt_of_mem x.1 x.2
  have hinj : Function.Injective (fun x : Pbar => (⟨f x, hf x⟩ : Fin 2187)) := by
    intro a b hab
    have h : f a = f b := congrArg Fin.val hab
    have : cMat (a.1 : Mat) = cMat (b.1 : Mat) := by rw [hfc a, hfc b, h]
    exact Subtype.ext (Units.ext (cMat_inj this))
  have := Nat.card_le_card_of_injective _ hinj
  simpa using this

/-- Elements of the centre of `P̄` have codes in `Zlit`. -/
theorem center_code (z : GLt) (hz : z ∈ Pbar) (hc : ∀ y ∈ Pbar, y * z = z * y) :
    cMat (z : Mat) ∈ Zlit := by
  obtain ⟨n, hn, hzn⟩ := mem_elt_of_mem z hz
  rw [hzn]
  refine center_ok n hn fun i hi => ?_
  have := hc (pU i) (pU_mem i hi)
  have h2 := congrArg (fun u : GLt => cMat (u : Mat)) this
  simp only [Units.val_mul, cMat_mul, cMat_pU i hi, hzn] at h2
  exact h2.symm

end CFSG.LeanEval.Ore.M3B.N3
