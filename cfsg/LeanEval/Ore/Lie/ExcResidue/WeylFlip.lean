module

public import LeanEval.Ore.Lie.ExcSmall.LeviPath
public import CFSG.HardMathSupport.Cooperstein.Coordinator.CurtisExc.WeylConj

/-!
# Reality element in characteristic 2 (T-ω)

In characteristic 2 the signs in `n_i · pinnedX α c · n_i⁻¹ = pinnedX (s_i α) (± c)` vanish
(`CurtisExc.nC_conj_pinnedX`).  Hence for a word `w` in the simple reflections the element
`ṅ_w = ∏ n_i` conjugates `pinnedX α c` to `pinnedX (wordImage w α) c`, and, if `w` flips the path
(`w (pathRoot i k) = pathRoot (rev k) (rev i)`), it conjugates `π (transvection i k)` to
`π (transvection (rev k) (rev i))`.  So `ṅ_w π(A) ṅ_w⁻¹ = π(θ A)` for words `A` in transvections.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall
  CFSG.HardMathSupport.Cooperstein.Coordinator.CurtisExc Matrix

/-- Image of a root under the word `w = [i₁, …, i_k]`, i.e. `s_{i₁} ⋯ s_{i_k} v`. -/
@[expose] def wordImage (τ : Tag) (w : List (Fin τ.rank)) (v : Fin τ.rank → ℤ) :
    Fin τ.rank → ℤ := w.foldr (reflect τ) v

/-- The corresponding product of the elements `n_i`. -/
@[expose] def nWord (τ : Tag) (K : Type) [Field K] (w : List (Fin τ.rank)) : ModGL τ K :=
  (w.map fun i => weylElt τ K i 1).prod

variable {τ : Tag} {K : Type} [Field K]

theorem isRoot_wordImage (w : List (Fin τ.rank)) {α : Fin τ.rank → ℤ} (hα : IsRoot τ α) :
    IsRoot τ (wordImage τ w α) := by
  induction w with
  | nil => exact hα
  | cons i w ih => exact IsRoot.reflect i ih

theorem nWord_mem (w : List (Fin τ.rank)) : nWord τ K w ∈ adjointGroup τ K := by
  induction w with
  | nil => exact one_mem _
  | cons i w ih =>
    simp only [nWord, List.map_cons, List.prod_cons] at ih ⊢
    exact mul_mem (weylElt_mem_adjointGroup i 1) ih

theorem nWord_conj_pinnedX [CharP K 2] (w : List (Fin τ.rank)) {α : Fin τ.rank → ℤ}
    (hα : IsRoot τ α) (c : K) :
    nWord τ K w * pinnedX τ K α c * (nWord τ K w)⁻¹ = pinnedX τ K (wordImage τ w α) c := by
  induction w with
  | nil => simp [nWord, wordImage]
  | cons i w ih =>
    have h1 : nWord τ K (i :: w) = weylElt τ K i 1 * nWord τ K w := by
      simp [nWord]
    rw [h1, _root_.mul_inv_rev]
    calc weylElt τ K i 1 * nWord τ K w * pinnedX τ K α c *
          ((nWord τ K w)⁻¹ * (weylElt τ K i 1)⁻¹)
        = weylElt τ K i 1 * (nWord τ K w * pinnedX τ K α c * (nWord τ K w)⁻¹) *
            (weylElt τ K i 1)⁻¹ := by group
      _ = _ := by
        rw [ih]
        exact CFSG.HardMathSupport.Cooperstein.Coordinator.CurtisExc.nC_conj_pinnedX i (isRoot_wordImage w hα) c


section Path

variable {m : ℕ} {node : Fin m → Fin τ.rank}

/-- `transvection i k 1`, or `1` when `i = k`. -/
@[expose] def tv (K : Type) [Field K] (m : ℕ) (i k : Fin (m + 1)) :
    Matrix.SpecialLinearGroup (Fin (m + 1)) K :=
  if h : i = k then 1 else Matrix.SpecialLinearGroup.transvection h 1

/-- Product of a word in transvections `[(i₁,k₁), …]`. -/
@[expose] def twProd (K : Type) [Field K] (m : ℕ) (l : List (Fin (m + 1) × Fin (m + 1))) :
    Matrix.SpecialLinearGroup (Fin (m + 1)) K :=
  (l.map fun p => tv K m p.1 p.2).prod

/-- The path flip on words: `(i,k) ↦ (rev k, rev i)`. -/
@[expose] def twFlip {m : ℕ} (l : List (Fin (m + 1) × Fin (m + 1))) :
    List (Fin (m + 1) × Fin (m + 1)) :=
  l.map fun p => (Fin.rev p.2, Fin.rev p.1)

theorem cast_eq_one_of_sign [CharP K 2] {e : ℤ} (h : e = 1 ∨ e = -1) : (e : K) = 1 := by
  rcases h with rfl | rfl
  · simp
  · simp [CharTwo.neg_eq]

theorem flip_tv [CharP K 2] {ε : Fin (m + 1) → Fin (m + 1) → ℤ}
    {π : Matrix.SpecialLinearGroup (Fin (m + 1)) K →* ModGL τ K}
    (hπ : PathHomSpec node ε π) (hp : IsPath τ m node) (w : List (Fin τ.rank))
    (hw : ∀ i k : Fin (m + 1), i ≠ k →
      wordImage τ w (pathRoot node i k) = pathRoot node (Fin.rev k) (Fin.rev i))
    (i k : Fin (m + 1)) :
    nWord τ K w * π (tv K m i k) * (nWord τ K w)⁻¹ = π (tv K m (Fin.rev k) (Fin.rev i)) := by
  by_cases h : i = k
  · subst h
    simp [tv]
  · have h' : Fin.rev k ≠ Fin.rev i := fun e => h (Fin.rev_injective e).symm
    simp only [tv, h, h', dif_neg, not_false_eq_true]
    rw [hπ.2 i k h 1, hπ.2 (Fin.rev k) (Fin.rev i) h' 1,
      nWord_conj_pinnedX w (pathRoot_isRoot hp h), hw i k h,
      cast_eq_one_of_sign (hπ.1 i k), cast_eq_one_of_sign (hπ.1 (Fin.rev k) (Fin.rev i))]

theorem flip_twProd [CharP K 2] {ε : Fin (m + 1) → Fin (m + 1) → ℤ}
    {π : Matrix.SpecialLinearGroup (Fin (m + 1)) K →* ModGL τ K}
    (hπ : PathHomSpec node ε π) (hp : IsPath τ m node) (w : List (Fin τ.rank))
    (hw : ∀ i k : Fin (m + 1), i ≠ k →
      wordImage τ w (pathRoot node i k) = pathRoot node (Fin.rev k) (Fin.rev i))
    (l : List (Fin (m + 1) × Fin (m + 1))) :
    nWord τ K w * π (twProd K m l) * (nWord τ K w)⁻¹ = π (twProd K m (twFlip l)) := by
  induction l with
  | nil => simp [twProd, twFlip]
  | cons a l ih =>
    have e1 : twProd K m (a :: l) = tv K m a.1 a.2 * twProd K m l := by simp [twProd]
    have e2 : twProd K m (twFlip (a :: l)) =
        tv K m (Fin.rev a.2) (Fin.rev a.1) * twProd K m (twFlip l) := by
      simp [twProd, twFlip]
    rw [e1, e2, map_mul, map_mul, ← flip_tv hπ hp w hw, ← ih]
    group

theorem twProd_mem [CharP K 2] {ε : Fin (m + 1) → Fin (m + 1) → ℤ}
    {π : Matrix.SpecialLinearGroup (Fin (m + 1)) K →* ModGL τ K}
    (hπ : PathHomSpec node ε π) (l : List (Fin (m + 1) × Fin (m + 1))) :
    π (twProd K m l) ∈ adjointGroup τ K := by
  induction l with
  | nil => simpa [twProd] using one_mem _
  | cons a l ih =>
    have e1 : twProd K m (a :: l) = tv K m a.1 a.2 * twProd K m l := by simp [twProd]
    rw [e1, map_mul]
    refine mul_mem ?_ ih
    by_cases h : a.1 = a.2
    · simpa [tv, h] using one_mem _
    · simp only [tv, h, dif_neg, not_false_eq_true]
      rw [hπ.2 a.1 a.2 h 1]
      exact pinnedX_mem_adjointGroup _ _

/-- **Reality element.** If `S R F = R` where `S`, `R` are transvection words and `F` is the flip of
`S`, there is `ω ∈ adjointGroup` inverting `π S`. -/
theorem exists_inverting [CharP K 2] {ε : Fin (m + 1) → Fin (m + 1) → ℤ}
    {π : Matrix.SpecialLinearGroup (Fin (m + 1)) K →* ModGL τ K}
    (hπ : PathHomSpec node ε π) (hp : IsPath τ m node) (w : List (Fin τ.rank))
    (hw : ∀ i k : Fin (m + 1), i ≠ k →
      wordImage τ w (pathRoot node i k) = pathRoot node (Fin.rev k) (Fin.rev i))
    (lS lR : List (Fin (m + 1) × Fin (m + 1)))
    (h : twProd K m lS * twProd K m lR * twProd K m (twFlip lS) = twProd K m lR) :
    ∃ ω : adjointGroup τ K,
      (ω : ModGL τ K) * (π (twProd K m lS))⁻¹ * (ω : ModGL τ K)⁻¹ = π (twProd K m lS) := by
  have hmem : π (twProd K m lR) * nWord τ K w ∈ adjointGroup τ K :=
    mul_mem (twProd_mem hπ lR) (nWord_mem w)
  refine ⟨⟨_, hmem⟩, ?_⟩
  have hF := flip_twProd hπ hp w hw lS
  set S := twProd K m lS
  set R := twProd K m lR
  set F := twProd K m (twFlip lS)
  set n := nWord τ K w
  have hS : S = R * F⁻¹ * R⁻¹ := by
    have := congrArg (fun x => x * R⁻¹ * 1) h
    calc S = S * R * F * F⁻¹ * R⁻¹ := by group
      _ = R * F⁻¹ * R⁻¹ := by rw [h]
  have hn : n * (π S)⁻¹ * n⁻¹ = (π F)⁻¹ := by
    rw [← hF]; group
  show π R * n * (π S)⁻¹ * (π R * n)⁻¹ = π S
  calc π R * n * (π S)⁻¹ * (π R * n)⁻¹ = π R * (n * (π S)⁻¹ * n⁻¹) * (π R)⁻¹ := by group
    _ = π (R * F⁻¹ * R⁻¹) := by rw [hn]; simp [map_mul, map_inv]
    _ = π S := by rw [← hS]

end Path

end CFSG.LeanEval.Ore.ExcResidue
