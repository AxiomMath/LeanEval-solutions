module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.SL.Block
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.SL.Singer
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.SL.ConjModel
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.IndexTwo

/-!
# Index-2 unipotents (node `pw-idx2`)

`u ∈ SL_n(K)`, `N = u - 1`, `N² = 0`, `r = rank N ≤ n/2`. In a basis `v_1..v_r, N v_1..N v_r, z_*`
(`Width/AdaptedBasis.lean`, `Width/IndexTwo.lean` already build it: `kapEquiv`, `model`), `u` is
`GL_n`-conjugate to `1 + X`, `X = Σ_{i<r} e_{a_i b_i}` with `{a_i}`, `{b_i}` disjoint. Split
`X = X₁ + X₂` (first `⌈r/2⌉` terms / rest); `X₁X₂ = X₂X₁ = 0` so `1 + X = (1+X₁)(1+X₂)`.
Each `1 + X_c` has rows `A_c`, columns `B_c`, `|A_c|, |B_c| ≤ ⌈n/4⌉ ≤ k`; choose `R ⊇ A_c`,
`|R| = k`, `R ∩ B_c = ∅` (possible as `n - ⌈n/4⌉ ≥ k`) and apply `isPowProd_two_block_upper` with
`exists_singer`. Conjugation by `GL_n` is an automorphism of `SL_n` (`IsPowProd.map`).
(The hypotheses on `n, k` may be adjusted if needed; tell the sub-lead.)
-/

public section

namespace NikolovSegal.PowerWidth

open NikolovSegal.Quasisimple.Width Matrix

section support

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {K : Type*} [Field K] [Fintype K]

private theorem exists_subset_block (A B : Finset κ) (k : ℕ) (hAB : Disjoint A B)
    (hA : A.card ≤ k) (hB : B.card + k ≤ Fintype.card κ) :
    ∃ R : Finset κ, A ⊆ R ∧ Disjoint R B ∧ R.card = k := by
  have hT : k - A.card ≤ ((A ∪ B)ᶜ).card := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint hAB]
    omega
  obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq hT
  have hSd : Disjoint A S := by
    rw [Finset.disjoint_left]
    intro a ha haS
    have := hS haS
    simp [ha] at this
  refine ⟨A ∪ S, Finset.subset_union_left, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro a ha haB
    rcases Finset.mem_union.1 ha with h | h
    · exact Finset.disjoint_left.1 hAB h haB
    · have := hS h
      simp [haB] at this
  · rw [Finset.card_union_of_disjoint hSd, hSc]; omega

theorem isPowProd_two_of_support {q k : ℕ} (hk : k.Prime)
    (hqk : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ q → ℓ < k) (g : Matrix.SpecialLinearGroup κ K) (A B : Finset κ)
    (hAB : Disjoint A B) (hA : A.card ≤ k) (hB : B.card + k ≤ Fintype.card κ)
    (hg : ∀ a b, (g : Matrix κ κ K) a b ≠ (1 : Matrix κ κ K) a b → a ∈ A ∧ b ∈ B) :
    IsPowProd q 2 g := by
  classical
  obtain ⟨t₁, ht, ht1⟩ := exists_singer (q := q) hk hqk K
  obtain ⟨R, hAR, hRB, hR⟩ := exists_subset_block A B k hAB hA hB
  refine isPowProd_two_block_upper R hR t₁ ht ht1 g fun i j hij => ?_
  obtain ⟨h1, h2⟩ := hg i j hij
  exact ⟨hAR h1, fun hj => Finset.disjoint_left.1 hRB hj h2⟩

end support

variable {K : Type*} [Field K] [Fintype K]

/-- The two halves of the model element. -/
private noncomputable def modelA (s ε z : ℕ) : Matrix.SpecialLinearGroup (Kap s ε z) K :=
  diag2 (diag2 (blockLower 1, 1), 1)

private noncomputable def modelB (s ε z : ℕ) : Matrix.SpecialLinearGroup (Kap s ε z) K :=
  diag2 (diag2 (1, blockLower 1), modelOdd ε z)

private theorem model_eq (s ε z : ℕ) : (model s ε z : Matrix.SpecialLinearGroup _ K) =
    modelA s ε z * modelB s ε z := by
  unfold model modelA modelB modelEven
  rw [← map_mul, Prod.mk_mul_mk, ← map_mul, Prod.mk_mul_mk]
  simp

private theorem modelA_support (s ε z : ℕ) (a b : Kap s ε z)
    (h : (modelA s ε z : Matrix.SpecialLinearGroup (Kap s ε z) K) a b ≠
      (1 : Matrix (Kap s ε z) (Kap s ε z) K) a b) :
    a ∈ (Finset.univ : Finset (Fin s)).image
        (fun x => (Sum.inl (Sum.inl (Sum.inr x)) : Kap s ε z)) ∧
      b ∈ (Finset.univ : Finset (Fin s)).image
        (fun x => (Sum.inl (Sum.inl (Sum.inl x)) : Kap s ε z)) := by
  rcases a with (((a | a) | (a | a)) | ((a | a) | a)) <;>
  rcases b with (((b | b) | (b | b)) | ((b | b) | b)) <;>
  simp_all [modelA, diag2_coe, blockLower_coe, Matrix.one_apply]

private theorem modelB_support (s ε z : ℕ) (a b : Kap s ε z)
    (h : (modelB s ε z : Matrix.SpecialLinearGroup (Kap s ε z) K) a b ≠
      (1 : Matrix (Kap s ε z) (Kap s ε z) K) a b) :
    a ∈ (Finset.univ : Finset (Fin s ⊕ Fin ε)).image
        (Sum.elim (fun x => (Sum.inl (Sum.inr (Sum.inr x)) : Kap s ε z))
          (fun e => (Sum.inr (Sum.inl (Sum.inr e)) : Kap s ε z))) ∧
      b ∈ (Finset.univ : Finset (Fin s ⊕ Fin ε)).image
        (Sum.elim (fun x => (Sum.inl (Sum.inr (Sum.inl x)) : Kap s ε z))
          (fun e => (Sum.inr (Sum.inl (Sum.inl e)) : Kap s ε z))) := by
  rcases a with (((a | a) | (a | a)) | ((a | a) | a)) <;>
  rcases b with (((b | b) | (b | b)) | ((b | b) | b)) <;>
  simp_all [modelB, modelOdd, diag2_coe, blockLower_coe, Matrix.one_apply]

theorem isPowProd_four_of_indexTwo {q k n : ℕ} (hk : k.Prime)
    (hqk : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ q → ℓ < k) (h1 : n ≤ 4 * k) (h2 : 2 * k ≤ n)
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] (g : Matrix.SpecialLinearGroup (Fin n) K)
    (hg : IndexTwo (g : Matrix (Fin n) (Fin n) K)) : IsPowProd q 4 g := by
  classical
  obtain ⟨s, ε, z, hε, e, Q, hQ⟩ := exists_conj_model g hg
  have hcard : Fintype.card (Kap s ε z) = n := by
    simpa using Fintype.card_congr e
  have hcard' : 4 * s + 2 * ε + z = n := by
    rw [← hcard]; simp [Kap, Fintype.card_sum]; ring
  have hA : IsPowProd q 2 (modelA s ε z : Matrix.SpecialLinearGroup (Kap s ε z) K) := by
    refine isPowProd_two_of_support hk hqk _ _ _ ?_ ?_ ?_ (modelA_support s ε z)
    · rw [Finset.disjoint_left]; simp
    · exact Finset.card_image_le.trans (by simp; omega)
    · rw [hcard]
      refine (Nat.add_le_add_right Finset.card_image_le k).trans ?_
      simp; omega
  have hB : IsPowProd q 2 (modelB s ε z : Matrix.SpecialLinearGroup (Kap s ε z) K) := by
    refine isPowProd_two_of_support hk hqk _ _ _ ?_ ?_ ?_ (modelB_support s ε z)
    · rw [Finset.disjoint_left]; simp
    · exact Finset.card_image_le.trans (by simp; omega)
    · rw [hcard]
      refine (Nat.add_le_add_right Finset.card_image_le k).trans ?_
      simp; omega
  have hM : IsPowProd q 4 (model s ε z : Matrix.SpecialLinearGroup (Kap s ε z) K) := by
    rw [model_eq]; exact hA.mul hB
  rw [hQ]
  exact (hM.map (slReindex e).toMonoidHom).map (slConj Q)

end NikolovSegal.PowerWidth
