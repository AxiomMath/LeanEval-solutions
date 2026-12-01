module

public import LeanEval.Ore.Lie.ExcResidue.F4Four.Layers
public import LeanEval.Ore.Lie.ExcResidue.WeylFlip
public import LeanEval.Ore.Lie.ExcResidue.Q2Bit.RealF4

/-!
# F4(4) piece (d), radical swap: `ω U ω⁻¹ = U⁻` for `ω = ℓ · ṅ_w`, `ℓ ∈ Levi`, `w` negating the `α₃`-coordinate

* `conj_radical_le_opp` / `conj_opp_le_radical`: generic (any type, characteristic 2).
* `swap_F4_radical`, `swap_F4_opp`: for a word `w` with `(wordImage w β) α₃ = -(β α₃)` for all roots.
* `wF4` (= `w₀`, from `RealF4`) satisfies it.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.F4Four

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall
  CFSG.LeanEval.Ore.ExcResidue.Q2Bit CFSG.LeanEval.Ore.ExcResidue

section generic

variable {τ : Tag} {K : Type} [Field K] [CharP K 2]

theorem conj_radical_le_opp (J : Set (Fin τ.rank)) (w : List (Fin τ.rank))
    (h1 : ∀ β ∈ parabolicRadicalRoots τ J, IsRoot τ (wordImage τ w β) ∧
      -(wordImage τ w β) ∈ parabolicRadicalRoots τ J) :
    ∀ y ∈ parabolicRadical τ K J, nWord τ K w * y * (nWord τ K w)⁻¹ ∈ oppRadical τ K J := by
  have hle : parabolicRadical τ K J ≤
      (oppRadical τ K J).comap (MulAut.conj (nWord τ K w)).toMonoidHom := by
    unfold parabolicRadical rootSpan
    refine iSup₂_le fun α hα => ?_
    unfold rootSubgroup
    rw [Subgroup.closure_le]
    rintro _ ⟨c, rfl⟩
    simp only [Subgroup.coe_comap, Set.mem_preimage, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      SetLike.mem_coe]
    rw [nWord_conj_pinnedX w hα.1.1 c]
    exact (le_iSup₂ (f := fun γ (_ : γ ∈ {γ | IsRoot τ γ ∧ -γ ∈ parabolicRadicalRoots τ J}) =>
      rootSubgroup τ K γ) (wordImage τ w α) (h1 α hα))
      (Subgroup.subset_closure ⟨c, rfl⟩)
  intro y hy
  exact hle hy

theorem conj_opp_le_radical (J : Set (Fin τ.rank)) (w : List (Fin τ.rank))
    (h2 : ∀ α, IsRoot τ α → -α ∈ parabolicRadicalRoots τ J →
      wordImage τ w α ∈ parabolicRadicalRoots τ J) :
    ∀ y ∈ oppRadical τ K J, nWord τ K w * y * (nWord τ K w)⁻¹ ∈ parabolicRadical τ K J := by
  have hle : oppRadical τ K J ≤
      (parabolicRadical τ K J).comap (MulAut.conj (nWord τ K w)).toMonoidHom := by
    unfold oppRadical rootSpan
    refine iSup₂_le fun α hα => ?_
    unfold rootSubgroup
    rw [Subgroup.closure_le]
    rintro _ ⟨c, rfl⟩
    simp only [Subgroup.coe_comap, Set.mem_preimage, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      SetLike.mem_coe]
    rw [nWord_conj_pinnedX w hα.1 c]
    exact (le_iSup₂ (f := fun γ (_ : γ ∈ parabolicRadicalRoots τ J) => rootSubgroup τ K γ)
      (wordImage τ w α) (h2 α hα.1 hα.2)) (Subgroup.subset_closure ⟨c, rfl⟩)
  intro y hy
  exact hle hy

/-- A Levi element times such an `ṅ_w` swaps the radicals as well. -/
theorem conj_radical_le_opp_levi (J : Set (Fin τ.rank)) (w : List (Fin τ.rank))
    (h1 : ∀ β ∈ parabolicRadicalRoots τ J, IsRoot τ (wordImage τ w β) ∧
      -(wordImage τ w β) ∈ parabolicRadicalRoots τ J)
    {ℓ : ModGL τ K} (hℓ : ℓ ∈ parabolicLevi τ K J) :
    ∀ y ∈ parabolicRadical τ K J, (ℓ * nWord τ K w) * y * (ℓ * nWord τ K w)⁻¹ ∈ oppRadical τ K J := by
  intro y hy
  have hy' := conj_radical_le_opp (K := K) J w h1 y hy
  have hN := parabolicLevi_le_normalizer_oppRadical (τ := τ) (K := K) J hℓ
  have := (Subgroup.mem_normalizer_iff.1 hN _).1 hy'
  simpa [mul_assoc] using this

end generic

section F4

variable {K : Type} [Field K] [CharP K 2]

theorem F4_sign_pos : ∀ γ ∈ rootFinset Tag.F4, 1 ≤ γ nd4 → 0 < height γ := by
  intro γ hγ
  rw [rootFinset, List.mem_toFinset, List.mem_map] at hγ
  obtain ⟨k, hk, rfl⟩ := hγ
  rw [List.mem_range] at hk
  revert k
  decide +kernel

theorem F4_sign_neg : ∀ γ ∈ rootFinset Tag.F4, γ nd4 ≤ -1 → height γ < 0 := by
  intro γ hγ
  rw [rootFinset, List.mem_toFinset, List.mem_map] at hγ
  obtain ⟨k, hk, rfl⟩ := hγ
  rw [List.mem_range] at hk
  revert k
  decide +kernel

theorem mem_radRoots_F4 {β : Fin Tag.F4.rank → ℤ} :
    β ∈ parabolicRadicalRoots Tag.F4 J4 ↔ IsRoot Tag.F4 β ∧ 1 ≤ β nd4 := by
  constructor
  · intro h
    refine ⟨h.1.1, ?_⟩
    have := one_le_parabolicDegree_of_mem h
    rwa [pdeg4] at this
  · rintro ⟨hr, h1⟩
    refine ⟨⟨hr, F4_sign_pos β (mem_rootFinset.2 hr) h1⟩, fun hp => ?_⟩
    have := hp.1.2 nd4 ((J4_iff nd4).not.2 (by simp))
    omega

/-- a word negating the `α₃`-coordinate of every root swaps the radicals -/
theorem swap_F4_radical (w : List (Fin Tag.F4.rank))
    (hw : ∀ β, IsRoot Tag.F4 β → (wordImage Tag.F4 w β) nd4 = -(β nd4)) :
    ∀ y ∈ parabolicRadical Tag.F4 K J4, nWord Tag.F4 K w * y * (nWord Tag.F4 K w)⁻¹ ∈
      oppRadical Tag.F4 K J4 := by
  refine conj_radical_le_opp J4 w fun β hβ => ?_
  rw [mem_radRoots_F4] at hβ
  refine ⟨isRoot_wordImage w hβ.1, ?_⟩
  rw [mem_radRoots_F4]
  refine ⟨IsRoot.neg (isRoot_wordImage w hβ.1), ?_⟩
  simp only [Pi.neg_apply, hw β hβ.1]
  omega

theorem swap_F4_opp (w : List (Fin Tag.F4.rank))
    (hw : ∀ β, IsRoot Tag.F4 β → (wordImage Tag.F4 w β) nd4 = -(β nd4)) :
    ∀ y ∈ oppRadical Tag.F4 K J4, nWord Tag.F4 K w * y * (nWord Tag.F4 K w)⁻¹ ∈
      parabolicRadical Tag.F4 K J4 := by
  refine conj_opp_le_radical J4 w fun α hα hα' => ?_
  rw [mem_radRoots_F4] at hα' ⊢
  refine ⟨isRoot_wordImage w hα, ?_⟩
  simp only [Pi.neg_apply] at hα'
  rw [hw α hα]
  omega

/-- levi version, for `ω = ℓ * ṅ_w` -/
theorem swap_F4_radical_levi (w : List (Fin Tag.F4.rank))
    (hw : ∀ β, IsRoot Tag.F4 β → (wordImage Tag.F4 w β) nd4 = -(β nd4))
    {ℓ : ModGL Tag.F4 K} (hℓ : ℓ ∈ parabolicLevi Tag.F4 K J4) :
    ∀ y ∈ parabolicRadical Tag.F4 K J4, (ℓ * nWord Tag.F4 K w) * y * (ℓ * nWord Tag.F4 K w)⁻¹ ∈
      oppRadical Tag.F4 K J4 := by
  refine conj_radical_le_opp_levi J4 w (fun β hβ => ?_) hℓ
  rw [mem_radRoots_F4] at hβ
  refine ⟨isRoot_wordImage w hβ.1, ?_⟩
  rw [mem_radRoots_F4]
  refine ⟨IsRoot.neg (isRoot_wordImage w hβ.1), ?_⟩
  simp only [Pi.neg_apply, hw β hβ.1]
  omega

/-- `w₀ = -1` negates every root, in particular the `α₃`-coordinate. -/
theorem wF4_nd : ∀ β, IsRoot Tag.F4 β → (wordImage Tag.F4 wF4 β) nd4 = -(β nd4) := by
  intro β hβ
  have : ∀ γ ∈ rootFinset Tag.F4, (wordImage Tag.F4 wF4 γ) nd4 = -(γ nd4) := by decide +kernel
  exact this β (mem_rootFinset.2 hβ)

theorem swap_wF4_radical :
    ∀ y ∈ parabolicRadical Tag.F4 K J4, nWord Tag.F4 K wF4 * y * (nWord Tag.F4 K wF4)⁻¹ ∈
      oppRadical Tag.F4 K J4 := swap_F4_radical wF4 wF4_nd

end F4

end CFSG.LeanEval.Ore.ExcResidue.F4Four
