module

public import LeanEval.Ore.Lie.ExcResidue.WeylFlip
public import LeanEval.Ore.Lie.ExcResidue.PathHomNorm
public import CFSG.LieType.Chevalley.AllRootWeylConjugation

/-!
# Reality element in odd characteristic (T-ω, signed version)

For words in the *adjacent* transvections `t_{i,i+1}(1)`, `t_{i+1,i}(1)` the Weyl word `w` that flips the
path conjugates `π (word)` to `π (flipped word)`, with no sign correction, as soon as it conjugates the
simple root elements `xUnit (node i) c ↦ xUnit (node (rev i)) c` and likewise for `yUnit`.
This is checked on the sign table by `decide`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall
  Matrix

variable {τ : Tag}

/-- Product of the signs `allRootWeylSign` along the chain `s_{i₁} ⋯ s_{i_k} α`. -/
@[expose] def wordSign (τ : Tag) : List (Fin τ.rank) → (Fin τ.rank → ℤ) → ℤ
  | [], _ => 1
  | i :: w, α => allRootWeylSign τ i (wordImage τ w α) * wordSign τ w α

theorem nWord_conj_pinnedX_signed {K : Type} [Field K] (w : List (Fin τ.rank))
    {α : Fin τ.rank → ℤ} (hα : IsRoot τ α) (c : K) :
    nWord τ K w * pinnedX τ K α c * (nWord τ K w)⁻¹ =
      pinnedX τ K (wordImage τ w α) ((wordSign τ w α : K) * c) := by
  induction w with
  | nil => simp [nWord, wordImage, wordSign]
  | cons i w ih =>
    have h1 : nWord τ K (i :: w) = weylElt τ K i 1 * nWord τ K w := by
      simp [nWord]
    rw [h1, _root_.mul_inv_rev]
    calc weylElt τ K i 1 * nWord τ K w * pinnedX τ K α c *
          ((nWord τ K w)⁻¹ * (weylElt τ K i 1)⁻¹)
        = weylElt τ K i 1 * (nWord τ K w * pinnedX τ K α c * (nWord τ K w)⁻¹) *
            (weylElt τ K i 1)⁻¹ := by group
      _ = _ := by
        rw [ih, weylElt_one_mul_pinnedX_mul_inv K i (isRoot_wordImage w hα)]
        simp only [wordImage, wordSign, List.foldr_cons, Int.cast_mul, mul_assoc]

section Words

variable {K : Type} [Field K] {m : ℕ}

/-- `t_{i,i+1}(1)` -/
@[expose] def tU (K : Type) [Field K] (m : ℕ) (i : Fin m) : Matrix.SpecialLinearGroup (Fin (m + 1)) K :=
  Matrix.SpecialLinearGroup.transvection (show i.castSucc ≠ i.succ from Fin.castSucc_lt_succ.ne) 1

/-- `t_{i+1,i}(1)` -/
@[expose] def tD (K : Type) [Field K] (m : ℕ) (i : Fin m) : Matrix.SpecialLinearGroup (Fin (m + 1)) K :=
  Matrix.SpecialLinearGroup.transvection (show i.succ ≠ i.castSucc from Fin.castSucc_lt_succ.ne') 1

/-- Product of a word in adjacent letters: `(i, true)` is `t_{i,i+1}(1)`, `(i, false)` is `t_{i+1,i}(1)`. -/
@[expose] def lw (K : Type) [Field K] (m : ℕ) (l : List (Fin m × Bool)) :
    Matrix.SpecialLinearGroup (Fin (m + 1)) K :=
  (l.map fun p => if p.2 then tU K m p.1 else tD K m p.1).prod

/-- The path flip on adjacent words. -/
@[expose] def lflip {m : ℕ} (l : List (Fin m × Bool)) : List (Fin m × Bool) :=
  l.map fun p => (Fin.rev p.1, p.2)

theorem flip_lw {node : Fin m → Fin τ.rank}
    {π : Matrix.SpecialLinearGroup (Fin (m + 1)) K →* ModGL τ K}
    (hx : ∀ i : Fin m, π (tU K m i) = xUnit τ K (node i) 1)
    (hy : ∀ i : Fin m, π (tD K m i) = yUnit τ K (node i) 1) (w : List (Fin τ.rank))
    (hwx : ∀ i : Fin m, nWord τ K w * xUnit τ K (node i) 1 * (nWord τ K w)⁻¹ =
      xUnit τ K (node (Fin.rev i)) 1)
    (hwy : ∀ i : Fin m, nWord τ K w * yUnit τ K (node i) 1 * (nWord τ K w)⁻¹ =
      yUnit τ K (node (Fin.rev i)) 1) (l : List (Fin m × Bool)) :
    nWord τ K w * π (lw K m l) * (nWord τ K w)⁻¹ = π (lw K m (lflip l)) := by
  induction l with
  | nil => simp [lw, lflip]
  | cons a l ih =>
    have e1 : lw K m (a :: l) = (if a.2 then tU K m a.1 else tD K m a.1) * lw K m l := by
      simp [lw]
    have e2 : lw K m (lflip (a :: l)) =
        (if a.2 then tU K m (Fin.rev a.1) else tD K m (Fin.rev a.1)) * lw K m (lflip l) := by
      simp [lw, lflip]
    rw [e1, e2, map_mul, map_mul, ← ih]
    have hl : nWord τ K w * π (if a.2 then tU K m a.1 else tD K m a.1) * (nWord τ K w)⁻¹ =
        π (if a.2 then tU K m (Fin.rev a.1) else tD K m (Fin.rev a.1)) := by
      by_cases h : a.2 = true
      · rw [if_pos h, if_pos h, hx, hwx, hx]
      · rw [if_neg h, if_neg h, hy, hwy, hy]
    calc nWord τ K w * (π (if a.2 then tU K m a.1 else tD K m a.1) * π (lw K m l)) *
          (nWord τ K w)⁻¹
        = (nWord τ K w * π (if a.2 then tU K m a.1 else tD K m a.1) * (nWord τ K w)⁻¹) *
            (nWord τ K w * π (lw K m l) * (nWord τ K w)⁻¹) := by group
      _ = _ := by rw [hl]

theorem lw_mem {node : Fin m → Fin τ.rank}
    {π : Matrix.SpecialLinearGroup (Fin (m + 1)) K →* ModGL τ K}
    (hx : ∀ i : Fin m, π (tU K m i) = xUnit τ K (node i) 1)
    (hy : ∀ i : Fin m, π (tD K m i) = yUnit τ K (node i) 1) (l : List (Fin m × Bool)) :
    π (lw K m l) ∈ adjointGroup τ K := by
  induction l with
  | nil => simpa [lw] using one_mem _
  | cons a l ih =>
    have e1 : lw K m (a :: l) = (if a.2 then tU K m a.1 else tD K m a.1) * lw K m l := by
      simp [lw]
    rw [e1, map_mul]
    refine mul_mem ?_ ih
    by_cases h : a.2 = true
    · rw [if_pos h, hx]; exact xUnit_mem_adjointGroup (τ := τ) (K := K) _ _
    · rw [if_neg h, hy]; exact yUnit_mem_adjointGroup (τ := τ) (K := K) _ _

/-- **Reality element (odd characteristic).** -/
theorem exists_inverting_odd {node : Fin m → Fin τ.rank}
    {π : Matrix.SpecialLinearGroup (Fin (m + 1)) K →* ModGL τ K}
    (hx : ∀ i : Fin m, π (tU K m i) = xUnit τ K (node i) 1)
    (hy : ∀ i : Fin m, π (tD K m i) = yUnit τ K (node i) 1)
    (hmem : ∀ A : Matrix.SpecialLinearGroup (Fin (m + 1)) K, π A ∈ adjointGroup τ K)
    (w : List (Fin τ.rank))
    (hwx : ∀ i : Fin m, nWord τ K w * xUnit τ K (node i) 1 * (nWord τ K w)⁻¹ =
      xUnit τ K (node (Fin.rev i)) 1)
    (hwy : ∀ i : Fin m, nWord τ K w * yUnit τ K (node i) 1 * (nWord τ K w)⁻¹ =
      yUnit τ K (node (Fin.rev i)) 1)
    (lS : List (Fin m × Bool)) (R : Matrix.SpecialLinearGroup (Fin (m + 1)) K)
    (h : lw K m lS * R * lw K m (lflip lS) = R) :
    ∃ ω : adjointGroup τ K,
      (ω : ModGL τ K) * (π (lw K m lS))⁻¹ * (ω : ModGL τ K)⁻¹ = π (lw K m lS) := by
  have hmem' : π R * nWord τ K w ∈ adjointGroup τ K := mul_mem (hmem R) (nWord_mem w)
  refine ⟨⟨_, hmem'⟩, ?_⟩
  have hF := flip_lw hx hy w hwx hwy lS
  set S := lw K m lS
  set F := lw K m (lflip lS)
  set n := nWord τ K w
  have hS : S = R * F⁻¹ * R⁻¹ := by
    calc S = S * R * F * F⁻¹ * R⁻¹ := by group
      _ = R * F⁻¹ * R⁻¹ := by rw [h]
  have hn : n * (π S)⁻¹ * n⁻¹ = (π F)⁻¹ := by
    rw [← hF]; group
  show π R * n * (π S)⁻¹ * (π R * n)⁻¹ = π S
  calc π R * n * (π S)⁻¹ * (π R * n)⁻¹ = π R * (n * (π S)⁻¹ * n⁻¹) * (π R)⁻¹ := by group
    _ = π (R * F⁻¹ * R⁻¹) := by rw [hn]; simp [map_mul, map_inv]
    _ = π S := by rw [← hS]

end Words

end CFSG.LeanEval.Ore.ExcResidue
