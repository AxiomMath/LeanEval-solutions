module

public import LeanEval.Ore.Lie.ExcResidue.WeylFlip

/-!
# Reality element in characteristic 2 with scalar coefficients (E8(4))

`WeylFlip` for words in transvections `tv i k 1`; here the coefficients `c ∈ K` are arbitrary
(`K` of characteristic 2, e.g. `K = 𝔽₄`).  `ṅ_w · π (tv i k c) · ṅ_w⁻¹ = π (tv (rev k) (rev i) c)`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall Matrix

variable {τ : Tag} {K : Type} [Field K] {m : ℕ} {node : Fin m → Fin τ.rank}

/-- `transvection i k c`, or `1` when `i = k`. -/
@[expose] def tvc (K : Type) [Field K] (m : ℕ) (i k : Fin (m + 1)) (c : K) :
    Matrix.SpecialLinearGroup (Fin (m + 1)) K :=
  if h : i = k then 1 else Matrix.SpecialLinearGroup.transvection h c

/-- Product of a word in transvections with coefficients. -/
@[expose] def twProdC (K : Type) [Field K] (m : ℕ) (l : List (Fin (m + 1) × Fin (m + 1) × K)) :
    Matrix.SpecialLinearGroup (Fin (m + 1)) K :=
  (l.map fun p => tvc K m p.1 p.2.1 p.2.2).prod

/-- The path flip on words: `(i,k,c) ↦ (rev k, rev i, c)`. -/
@[expose] def twFlipC {m : ℕ} {K : Type} (l : List (Fin (m + 1) × Fin (m + 1) × K)) :
    List (Fin (m + 1) × Fin (m + 1) × K) :=
  l.map fun p => (Fin.rev p.2.1, Fin.rev p.1, p.2.2)

theorem flip_tvc [CharP K 2] {ε : Fin (m + 1) → Fin (m + 1) → ℤ}
    {π : Matrix.SpecialLinearGroup (Fin (m + 1)) K →* ModGL τ K}
    (hπ : PathHomSpec node ε π) (hp : IsPath τ m node) (w : List (Fin τ.rank))
    (hw : ∀ i k : Fin (m + 1), i ≠ k →
      wordImage τ w (pathRoot node i k) = pathRoot node (Fin.rev k) (Fin.rev i))
    (i k : Fin (m + 1)) (c : K) :
    nWord τ K w * π (tvc K m i k c) * (nWord τ K w)⁻¹ = π (tvc K m (Fin.rev k) (Fin.rev i) c) := by
  by_cases h : i = k
  · subst h
    simp [tvc]
  · have h' : Fin.rev k ≠ Fin.rev i := fun e => h (Fin.rev_injective e).symm
    simp only [tvc, h, h', dif_neg, not_false_eq_true]
    rw [hπ.2 i k h c, hπ.2 (Fin.rev k) (Fin.rev i) h' c,
      nWord_conj_pinnedX w (pathRoot_isRoot hp h), hw i k h,
      cast_eq_one_of_sign (hπ.1 i k), cast_eq_one_of_sign (hπ.1 (Fin.rev k) (Fin.rev i))]

theorem flip_twProdC [CharP K 2] {ε : Fin (m + 1) → Fin (m + 1) → ℤ}
    {π : Matrix.SpecialLinearGroup (Fin (m + 1)) K →* ModGL τ K}
    (hπ : PathHomSpec node ε π) (hp : IsPath τ m node) (w : List (Fin τ.rank))
    (hw : ∀ i k : Fin (m + 1), i ≠ k →
      wordImage τ w (pathRoot node i k) = pathRoot node (Fin.rev k) (Fin.rev i))
    (l : List (Fin (m + 1) × Fin (m + 1) × K)) :
    nWord τ K w * π (twProdC K m l) * (nWord τ K w)⁻¹ = π (twProdC K m (twFlipC l)) := by
  induction l with
  | nil => simp [twProdC, twFlipC]
  | cons a l ih =>
    have e1 : twProdC K m (a :: l) = tvc K m a.1 a.2.1 a.2.2 * twProdC K m l := by simp [twProdC]
    have e2 : twProdC K m (twFlipC (a :: l)) =
        tvc K m (Fin.rev a.2.1) (Fin.rev a.1) a.2.2 * twProdC K m (twFlipC l) := by
      simp [twProdC, twFlipC]
    rw [e1, e2, map_mul, map_mul, ← flip_tvc hπ hp w hw, ← ih]
    group

theorem twProdC_mem [CharP K 2] {ε : Fin (m + 1) → Fin (m + 1) → ℤ}
    {π : Matrix.SpecialLinearGroup (Fin (m + 1)) K →* ModGL τ K}
    (hπ : PathHomSpec node ε π) (l : List (Fin (m + 1) × Fin (m + 1) × K)) :
    π (twProdC K m l) ∈ adjointGroup τ K := by
  induction l with
  | nil => simpa [twProdC] using one_mem _
  | cons a l ih =>
    have e1 : twProdC K m (a :: l) = tvc K m a.1 a.2.1 a.2.2 * twProdC K m l := by simp [twProdC]
    rw [e1, map_mul]
    refine mul_mem ?_ ih
    by_cases h : a.1 = a.2.1
    · simpa [tvc, h] using one_mem _
    · simp only [tvc, h, dif_neg, not_false_eq_true]
      rw [hπ.2 a.1 a.2.1 h a.2.2]
      exact pinnedX_mem_adjointGroup _ _

end CFSG.LeanEval.Ore.ExcResidue
