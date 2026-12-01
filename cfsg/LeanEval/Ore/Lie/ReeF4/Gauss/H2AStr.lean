module

public import LeanEval.Ore.Lie.ReeF4.Gauss.H2Prop
public import LeanEval.Ore.Lie.ReeF4.Gauss.SzCoord

/-!
# `ree4_h2`: the A-string of `q · X_S` (`q ∈ radS`)

For `xq` with `xq 1 = xq 2 = 0` and `g = (single 1 a + single 2 b)`:
`mulCoord xq g` has coordinates `3, 5, 9` equal to
`xq 3`, `xq 5 + xq 3 · σ a`, `xq 9 + xq 3 · b + xq 5 · a`   (kernel-checked from `mulZ`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LeanEval.Ore.Ree4 CFSG.SectionRank.LargeRee CFSG.LieType.Ree.ReeTag CFSG.LieType.Ree.LargeReeInvolution

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

theorem ree4_c9_mul (x y : Fin 12 → K) :
    mulCoord m x y 9 = x 1 * x 1 * largeReeSigma m (x 1) * y 0 + x 1 * x 2 * y 0 +
      x 1 * largeReeSigma m (x 1) * y 0 * y 1 + x 1 * y 0 * y 2 + x 2 * y 0 * y 1 + x 3 * y 2 +
      x 5 * y 1 + x 9 + largeReeSigma m (x 2) * y 0 + y 9 := by
  have h : mulZ.getD 9 [] = [[1, 1, 13, 24], [1, 2, 24], [1, 13, 24, 25], [1, 24, 26],
      [2, 24, 25], [3, 26], [5, 25], [9], [14, 24], [33]] := by decide +kernel
  unfold mulCoord
  change polyEval (xiOf m x y) (mulZ.getD 9 []) = _
  rw [h]
  simp [polyEval_cons, polyEval_nil, monoEval, xiOf]
  ring

theorem ree4_AStr_mul_XS_proof (hK : Nat.card K = 2 ^ (2 * m + 1)) {q X : reeFixed ReeTag.F4 K m}
    (hX : X ∈ blockX (K := K) m 1) {xq xu : Fin 12 → K}
    (h1 : xq 1 = 0) (h2 : xq 2 = 0) (hq' : q = ucElt hK xq) (hu : q * X = ucElt hK xu) :
    (xu 3 ≠ 0 ∨ xu 5 ≠ 0 ∨ xu 9 ≠ 0) ↔ (xq 3 ≠ 0 ∨ xq 5 ≠ 0 ∨ xq 9 ≠ 0) := by
  obtain ⟨a, b, rfl⟩ := (mem_blockX_one_iff_coord hK X).1 hX
  have hxu : xu = mulCoord m xq (Pi.single 1 a + Pi.single 2 b) := by
    apply ucElt_injective hK
    rw [← hu, hq', ucElt_mul hK]
  have e3 : xu 3 = xq 3 := by
    rw [hxu, ree4_c3_mul]; simp [h1, Pi.single_apply]
  have e5 : xu 5 = xq 5 + xq 3 * largeReeSigma m a := by
    rw [hxu, ree4_c5_mul]; simp [h1, h2, Pi.single_apply, sigma_zero']; ring
  have e9 : xu 9 = xq 9 + xq 3 * b + xq 5 * a := by
    rw [hxu, ree4_c9_mul]; simp [h1, h2, Pi.single_apply, sigma_zero']; ring
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨c3, c5, c9⟩ := hc
    rcases h with h | h | h
    · exact h (by rw [e3, c3])
    · exact h (by rw [e5, c5, c3]; ring)
    · exact h (by rw [e9, c9, c3, c5]; ring)
  · intro h
    by_cases c3 : xq 3 = 0
    · by_cases c5 : xq 5 = 0
      · refine Or.inr (Or.inr ?_)
        rw [e9, c3, c5]
        have : xq 9 ≠ 0 := by
          rcases h with h | h | h
          · exact absurd c3 h
          · exact absurd c5 h
          · exact h
        simpa using this
      · refine Or.inr (Or.inl ?_)
        rw [e5, c3]; simpa using c5
    · exact Or.inl (by rw [e3]; exact c3)

end CFSG.LeanEval.Ore
