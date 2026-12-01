module

public import LeanEval.Ore.Lie.POmegaMinus.SmallField.BigCell
public import LeanEval.Ore.Lie.POmegaMinus.SmallField.EscapeLev
public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.EichTwo

/-!
# Escape from transvection Levi blocks at `q = 2`

For `|K| = 2` and `m ≥ 3`, `GLF.weak_factor` is false when the Levi part `P` is a transvection
(glcore).  `frame_escape` upgrades a good frame to one whose `E`-block is not a transvection.

Numerics (`numerics/omminus-q2/`): for non-scalar `g ∈ Ω⁻_{2m+2}(2)`, `m = 3, 4`, every sampled pivot-1
frame whose `E`-block is a transvection (248 of 300 samples at `m = 3`) is escaped by conjugating with
one Eichler element `E(e₀,x)` or `E(f₀,x)`, `x ⟂ ⟨e₀,f₀⟩` (247 of 248; the exception needs two moves).

Proof strategy (derived, not yet formalised).  Write the cell form `H = um · Lev(R) · up` (`frame_to_cell`).
For `c ∈ Q⁺` (`c = blk3 1 B C 0 1 Y 0 0 1`, isometry forces `B` and the symmetric part of `C` in terms of `Y`;
free parameters: `Y : 2×m` and an alternating `S`), `c H c⁻¹ = (c·um) · Lev(R) · (up c⁻¹)` and `c·um ∈ Q⁺Q⁻`
has Bruhat form `um' · diag(T, N, T^{-T}) · up'` with `T = 1 + B D + C F`, `N = 1 + Y G - (D + Y F) T⁻¹ (B + C G)`
where `um = blk3 1 0 0 D 1 0 F G 1` (`G = Gm b c D`).  So `c H c⁻¹` is a pivot-1 cell element iff `N = 1`, and its
Levi part is `T R`.  The escape needs `(Y, S)` with `T` invertible, `N = 1`, `T R` good.
E.g. `Y = 0`: `N = 1 - D (1+SF)⁻¹ S G`, which is `1` automatically when `D = 0` (then `F` is alternating).
Numerics (`numerics/omminus-q2/esc3-5.py`, m = 3, 122-162 transvection frames): random `c ∈ Q⁺` with `Y = 0`
(only the alternating part `S` of `C`) escapes 114/122; random `c ∈ Q⁻` 114/122; `Q⁺ ∪ Q⁻` (single move): 122/122.
Elementary moves only (`S = e_a e_bᵀ + e_b e_aᵀ`, or `Y = α e_aᵀ`) do NOT suffice (≈13% of frames need a
non-elementary choice), so the existence of `(Y, S)` needs a real case analysis on `(R, D, F)` (or the
`um = 1`/`up = 1` split: if `um ≠ 1` use `Q⁺`, if `up ≠ 1` use `Q⁻`, if both are trivial `H = Lev(R)`).
Structure: for `H = zlow(w₁)·emb(G)·zup(w₂)` one has `R = [[1,-vᵀ],[u, R_G - u vᵀ]]` (`tEE_entry`), with
`u` the `E`-part of `w₁` and `v` the `F`-part of `w₂`; `u ≠ 0 ∧ v ≠ 0` gives `rank(R-1) ≥ 2`.  A transvection
`R` forces `u = 0 ∨ v = 0`.  Under `c ∈ Q⁺` one has `R' = R + B D + C F` (blocks of `H`).
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix CFSG.Open

variable {m : ℕ} {K : Type} [Field K]

/-- **(escape, q = 2, m ≥ 5)**.  For `|K| ≠ 2` it is trivial; for `|K| = 2` only `m ≥ 5` is needed since
`m ∈ {3,4}` is certified directly (`ore_omegaMinus_two_cert`). -/
theorem frame_escape [Finite K] (b c : K) (hbc : ∀ t : K, t ^ 2 + b * t + c ≠ 0) (hm : 3 ≤ m)
    (h5 : Nat.card K = 2 → 5 ≤ m)
    (g : GL (Idx m) K) (hg : g ∈ OmegaM m K b c) (hgZ : g ∉ StatedScalars (Idx m) K)
    (k : GL (Idx m) K) (hk : k ∈ Iso m K b c) (hF : FrameCond b c g k) (hP : FramePGood g k) :
    ∃ k' ∈ Iso m K b c, FrameCond b c g k' ∧ FramePGood2 g k' := by
  by_cases h2 : Nat.card K = 2
  · have hm5 := h5 h2
    -- over `𝔽₂` the anisotropic plane is `x² + xy + y²`
    have hb1 : b = 1 ∧ c = 1 := by
      have h0 := hbc 0
      have h1 := hbc 1
      have hc1 : c = 1 := by
        rcases eq_zero_or_one_of_card_two h2 c with h | h
        · exact absurd (by simpa using h0) (by simp [h] at h0)
        · exact h
      refine ⟨?_, hc1⟩
      rcases eq_zero_or_one_of_card_two h2 b with h | h
      · exfalso; apply h1; rw [h, hc1]; linear_combination char_two_of_card_two h2
      · exact h
    obtain ⟨rfl, rfl⟩ := hb1
    have hgI : g ∈ Iso m K 1 1 := omega_le_iso _ 1 1 hg
    set H : GL (Idx m) K := k⁻¹ * g * k with hH
    have hHI : H ∈ Iso m K 1 1 :=
      Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hk) hgI) hk
    have hC : CellB (H : Matrix (Idx m) (Idx m) K) := cellB_of_frameCond 1 1 g k hk hF
    by_cases hr : (tEE (H : Matrix (Idx m) (Idx m) K) - 1).rank = 1
    · obtain ⟨c', hc', hCc, hrc⟩ := block_escape h2 hm5 H hHI hC hr
      have hk' : k * c' ∈ Iso m K 1 1 := Subgroup.mul_mem _ hk hc'
      have hconj : (k * c')⁻¹ * g * (k * c') = c'⁻¹ * H * c' := by rw [hH]; group
      refine ⟨k * c', hk', ?_, ?_⟩
      · apply frameCond_of_cellB 1 1 g _ hk'
        rw [hconj]; exact hCc
      · have hdet : (tEE ((c'⁻¹ * H * c' : GL (Idx m) K) : Matrix (Idx m) (Idx m) K)).det ≠ 0 :=
          isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 hCc.1)
        unfold FramePGood2 FramePGood
        rw [hconj]
        refine ⟨⟨?_, ?_⟩, fun _ => hrc⟩
        · rcases eq_zero_or_one_of_card_two h2 _ with h | h
          · exact absurd h hdet
          · exact h
        · by_cases h1 : tEE ((c'⁻¹ * H * c' : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) = 1
          · exact Or.inl h1
          · right
            intro a ha
            rcases eq_zero_or_one_of_card_two h2 a with rfl | rfl
            · apply hdet
              rw [ha, zero_smul]
              haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
              exact Matrix.det_zero
            · exact h1 (by simpa using ha)
    · exact ⟨k, hk, hF, hP, fun _ => hr⟩
  · exact ⟨k, hk, hF, hP, fun h => absurd h h2⟩

end CFSG.LeanEval.Ore.OmegaMinus
