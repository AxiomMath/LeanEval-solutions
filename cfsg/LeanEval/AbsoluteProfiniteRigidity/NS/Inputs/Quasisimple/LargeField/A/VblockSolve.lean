module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.VblockAct

/-!
# Auxiliary: elementary algebra for the `V`-block covering
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.A

variable {n : ℕ} {K : Type} [Field K]

/-- diagonal with two non-trivial entries -/
@[expose] def aTwo (x y : Fin n) (u v : Kˣ) : Fin n → Kˣ :=
  fun i => if i = x then u else if i = y then v else 1

theorem aTwo_x (x y : Fin n) (u v : Kˣ) : aTwo x y u v x = u := by simp [aTwo]

theorem aTwo_y {x y : Fin n} (hxy : y ≠ x) (u v : Kˣ) : aTwo x y u v y = v := by simp [aTwo, hxy]

theorem aTwo_other {x y i : Fin n} (hx : i ≠ x) (hy : i ≠ y) (u v : Kˣ) : aTwo x y u v i = 1 := by
  simp [aTwo, hx, hy]

theorem aTwo_prod {x y : Fin n} (hxy : x ≠ y) (u v : Kˣ) (huv : u * v = 1) :
    ∏ i, ((aTwo x y u v i : Kˣ) : K) = 1 := by
  rw [Finset.prod_eq_mul x y hxy]
  · rw [aTwo_x, aTwo_y hxy.symm]
    have := congrArg (fun w : Kˣ => (w : K)) huv
    simpa using this
  · intro i _ hi
    rw [aTwo_other (by tauto) (by tauto)]; simp
  · simp
  · simp

theorem sum_extend {α β : Type} [Fintype α] [Fintype β] (ι : α ↪ β) (T : β → K)
    (hT : ∀ k, (¬ ∃ p, ι p = k) → T k = 0) : ∑ k, T k = ∑ p, T (ι p) := by
  classical
  have h1 : ∑ k, T k = ∑ k ∈ Finset.univ.image ι, T k :=
    (Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => hT k (by simpa using hk))).symm
  rw [h1, Finset.sum_image (fun x _ y _ h => ι.injective h)]

theorem pair_solve {ι : Type} [Fintype ι] [DecidableEq ι] (i0 : ι) (f1 f2 : ι → K)
    (σ : ι → (K ≃+* K))
    (hq : ∀ w : K, ∃ u : ι → K, w = ∑ i, (f2 i * σ i (f1 i) * σ i (σ i (u i)) - u i))
    (y1 y2 : K) : ∃ u v : ι → K, y1 = ∑ i, (f2 i * σ i (v i) - u i) ∧
      y2 = ∑ i, (f1 i * σ i (u i) - v i) := by
  obtain ⟨u, hu⟩ := hq (y1 + f2 i0 * σ i0 y2)
  refine ⟨u, fun i => f1 i * σ i (u i) - (if i = i0 then y2 else 0), ?_, ?_⟩
  · have : ∀ i, f2 i * σ i (f1 i * σ i (u i) - (if i = i0 then y2 else 0)) - u i =
        (f2 i * σ i (f1 i) * σ i (σ i (u i)) - u i) - (if i = i0 then f2 i0 * σ i0 y2 else 0) := by
      intro i
      by_cases h : i = i0
      · subst h; simp; ring
      · simp [h]; ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_sub_distrib] at hu
    linear_combination hu
  · have : ∀ i, f1 i * σ i (u i) - (f1 i * σ i (u i) - (if i = i0 then y2 else 0)) =
        (if i = i0 then y2 else 0) := fun i => by ring
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end NikolovSegal.Quasisimple.LargeField.A
