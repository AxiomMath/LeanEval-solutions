module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.Sur

/-!
# Node `lf-A-surcl`: `sur_a` with `B` classes of coordinates and signed exponents

Used by all layer arguments: a layer is a direct sum of coordinates which fall into `B` classes;
within a class, the `i`-th automorphism multiplies by `μ i b * lam i ^ cc i b` and applies `φ i`.
Index group `b` (the indices `b * L + j`) makes class `b` surjective
    by `sur_a`, and the other groups
take `t = 0`.  Negative exponents: replace `λ` by `λ⁻¹`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.A

theorem sur_classes (B c : ℕ) : ∃ K₀ L : ℕ, ∀ (F : Type) [Field F] [Finite F], K₀ < Nat.card F →
    ∀ (φ : Fin (B * L) → (F ≃+* F)) (μ : Fin (B * L) → Fin B → F), (∀ i b, μ i b ≠ 0) →
    ∀ (cc : Fin (B * L) → Fin B → ℤ), (∀ i b, cc i b ≠ 0 ∧ |cc i b| ≤ c) →
    ∃ lam : Fin (B * L) → F, (∀ i, lam i ≠ 0) ∧ ∀ (b : Fin B) (y : F), ∃ t : Fin (B * L) → F,
      y = ∑ i, (μ i b * lam i ^ cc i b * φ i (t i) - t i) := by
  refine ⟨c * (c + 1), c + 2, ?_⟩
  intro F _ _ hF φ μ hμ cc hcc
  -- per-class solution
  have key : ∀ b : Fin B, ∃ lam' : Fin (c + 2) → F, (∀ j, lam' j ≠ 0) ∧ ∀ y : F, ∃ t : Fin (c + 2) →
      F,
      y = ∑ j, (μ (finProdFinEquiv (b, j)) b * lam' j ^ (cc (finProdFinEquiv (b, j)) b).natAbs *
        φ (finProdFinEquiv (b, j)) (t j) - t j) := by
    intro b
    exact sur_a (F := F) (M := c + 2) (c := c) (by omega) hF (fun j => φ (finProdFinEquiv (b, j)))
      (fun j => μ (finProdFinEquiv (b, j)) b) (fun j => hμ _ _)
      (fun j => (cc (finProdFinEquiv (b, j)) b).natAbs) (fun j => by
        have h1 := hcc (finProdFinEquiv (b, j)) b
        refine ⟨Int.natAbs_pos.mpr h1.1, ?_⟩
        have := h1.2
        rw [Int.abs_eq_natAbs] at this
        exact_mod_cast this)
  choose lam' hlam' hsol using key
  let lam : Fin (B * (c + 2)) → F := fun i =>
    if 0 < cc i (finProdFinEquiv.symm i).1 then lam' (finProdFinEquiv.symm i).1
        (finProdFinEquiv.symm i).2
    else (lam' (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)⁻¹
  have hlamne : ∀ i, lam i ≠ 0 := by
    intro i; simp only [lam]; split_ifs
    · exact hlam' _ _
    · exact inv_ne_zero (hlam' _ _)
  have hpow : ∀ (b : Fin B) (j : Fin (c + 2)),
      lam (finProdFinEquiv (b, j)) ^ cc (finProdFinEquiv (b, j)) b =
        lam' b j ^ (cc (finProdFinEquiv (b, j)) b).natAbs := by
    intro b j
    simp only [lam, Equiv.symm_apply_apply]
    have hne := (hcc (finProdFinEquiv (b, j)) b).1
    set z := cc (finProdFinEquiv (b, j)) b with hz
    split_ifs with hpos
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hpos.le
      rw [hm]; simp
    · have hneg : z < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
      obtain ⟨m, hm⟩ : ∃ m : ℕ, z = -(m : ℤ) := ⟨z.natAbs, by omega⟩
      rw [hm]; simp [zpow_neg]
  refine ⟨lam, hlamne, fun b y => ?_⟩
  obtain ⟨t', ht'⟩ := hsol b y
  refine ⟨fun i => if (finProdFinEquiv.symm i).1 = b then t' (finProdFinEquiv.symm i).2 else 0, ?_⟩
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single b]
  · rw [ht']
    apply Finset.sum_congr rfl
    intro j _
    simp only [Equiv.symm_apply_apply, if_true]
    rw [hpow]
  · intro b' _ hb'
    apply Finset.sum_eq_zero
    intro j _
    simp [hb']
  · simp

theorem sur_classes_b (B c : ℕ) : ∃ K₀ L : ℕ, ∀ (F : Type) [Field F] [Finite F] (Fb : Subfield F),
    Module.finrank Fb F = 2 → K₀ < Nat.card Fb →
    ∀ (φ : Fin (B * L) → (F ≃+* F)) (μ : Fin (B * L) → Fin B → F), (∀ i b, μ i b ≠ 0) →
    ∀ (cc : Fin (B * L) → Fin B → ℤ), (∀ i b, cc i b ≠ 0 ∧ |cc i b| ≤ c) →
    ∃ lam : Fin (B * L) → F, (∀ i, lam i ∈ Fb ∧ lam i ≠ 0) ∧ ∀ (b : Fin B) (y : F),
      ∃ t : Fin (B * L) → F, y = ∑ i, (μ i b * lam i ^ cc i b * φ i (t i) - t i) := by
  refine ⟨c * (2 * c + 1), 4 * c + 3, ?_⟩
  intro F _ _ Fb hFb hF φ μ hμ cc hcc
  have key : ∀ b : Fin B, ∃ lam' : Fin (4 * c + 3) → F, (∀ j, lam' j ∈ Fb ∧ lam' j ≠ 0) ∧
      ∀ y : F, ∃ t : Fin (4 * c + 3) → F,
      y = ∑ j, (μ (finProdFinEquiv (b, j)) b * lam' j ^ (cc (finProdFinEquiv (b, j)) b).natAbs *
        φ (finProdFinEquiv (b, j)) (t j) - t j) := by
    intro b
    exact sur_b (F := F) Fb hFb (M := 4 * c + 3) (c := c) (by omega) hF
      (fun j => φ (finProdFinEquiv (b, j))) (fun j => μ (finProdFinEquiv (b, j)) b)
      (fun j => hμ _ _) (fun j => (cc (finProdFinEquiv (b, j)) b).natAbs) (fun j => by
        have h1 := hcc (finProdFinEquiv (b, j)) b
        refine ⟨Int.natAbs_pos.mpr h1.1, ?_⟩
        have := h1.2
        rw [Int.abs_eq_natAbs] at this
        exact_mod_cast this)
  choose lam' hlam' hsol using key
  let lam : Fin (B * (4 * c + 3)) → F := fun i =>
    if 0 < cc i (finProdFinEquiv.symm i).1 then lam' (finProdFinEquiv.symm i).1
        (finProdFinEquiv.symm i).2
    else (lam' (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)⁻¹
  have hlamne : ∀ i, lam i ∈ Fb ∧ lam i ≠ 0 := by
    intro i; simp only [lam]; split_ifs
    · exact hlam' _ _
    · exact ⟨Subfield.inv_mem _ (hlam' _ _).1, inv_ne_zero (hlam' _ _).2⟩
  have hpow : ∀ (b : Fin B) (j : Fin (4 * c + 3)),
      lam (finProdFinEquiv (b, j)) ^ cc (finProdFinEquiv (b, j)) b =
        lam' b j ^ (cc (finProdFinEquiv (b, j)) b).natAbs := by
    intro b j
    simp only [lam, Equiv.symm_apply_apply]
    have hne := (hcc (finProdFinEquiv (b, j)) b).1
    set z := cc (finProdFinEquiv (b, j)) b with hz
    split_ifs with hpos
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hpos.le
      rw [hm]; simp
    · have hneg : z < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
      obtain ⟨m, hm⟩ : ∃ m : ℕ, z = -(m : ℤ) := ⟨z.natAbs, by omega⟩
      rw [hm]; simp [zpow_neg]
  refine ⟨lam, hlamne, fun b y => ?_⟩
  obtain ⟨t', ht'⟩ := hsol b y
  refine ⟨fun i => if (finProdFinEquiv.symm i).1 = b then t' (finProdFinEquiv.symm i).2 else 0, ?_⟩
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single b]
  · rw [ht']
    apply Finset.sum_congr rfl
    intro j _
    simp only [Equiv.symm_apply_apply, if_true]
    rw [hpow]
  · intro b' _ hb'
    apply Finset.sum_eq_zero
    intro j _
    simp [hb']
  · simp

end NikolovSegal.Quasisimple.LargeField.A
