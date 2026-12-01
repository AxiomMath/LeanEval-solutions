module

public import CFSG.Open.StatedDefs
public import CFSG.LocalAnalysis.ComponentClassification.RankTwoClassicalAS76aProofSpSetup
public import Mathlib.Tactic.ReduceModChar
public import CFSG.ClassicalGroups.Symplectic.ShortRootLineElt
public import CFSG.RankThree.PartOne.KC.SymplecticFullRankTwo
public import CFSG.LocalAnalysis.GLTheoremA.CatA.T171ShapeSpBlockComm

/-!
# `Sp_{2n}(K)`, `char K = 2`, `n ≥ 3`: every symplectic transvection is a commutator
(for `q = 2` this is the case excluded from the Siegel big cell).  Witnesses found by computer
(`numerics/psp-bigcell/transv_comm_q2.py`, `words.py`): `[t_{a₁}t_{a₂}t_{a₃}, y] = t_{f₀}` with
`y = t_{b₁}t_{b₂}t_{b₃}t_{b₄}`.
-/

public section

namespace CFSG.LeanEval.Ore.PSpTransv

open Matrix CFSG.Open CFSG.RankThree.PartOne.KCSpFull CFSG.RankThree.Classical

variable {n : ℕ} {K : Type} [Field K]

/-- `vv x₀ x₁ x₂ y₀ y₁ y₂ = Σ xᵢ eᵢ + Σ yᵢ fᵢ` (first three hyperbolic pairs). -/
@[expose] def vv (hn : 3 ≤ n) (x0 x1 x2 y0 y1 y2 : K) : Fin n ⊕ Fin n → K :=
  Pi.single (Sum.inl ⟨0, by omega⟩) x0 + Pi.single (Sum.inl ⟨1, by omega⟩) x1 +
    Pi.single (Sum.inl ⟨2, by omega⟩) x2 + Pi.single (Sum.inr ⟨0, by omega⟩) y0 +
    Pi.single (Sum.inr ⟨1, by omega⟩) y1 + Pi.single (Sum.inr ⟨2, by omega⟩) y2

variable [CharP K 2]

theorem spForm_single_inl' (z : Fin n ⊕ Fin n → K) (i : Fin n) (c : K) :
    spForm n K z (Pi.single (Sum.inl i) c) = z (Sum.inr i) * c := by
  rw [spForm_apply]
  simp [CFSG.ClassicalInvolution.Models.SymplecticPairs.gram, dotProduct, Matrix.mulVec,
    Fintype.sum_sum_type, Pi.single_apply, Matrix.fromBlocks, Matrix.one_apply, CharTwo.neg_eq]

theorem spForm_single_inr' (z : Fin n ⊕ Fin n → K) (i : Fin n) (c : K) :
    spForm n K z (Pi.single (Sum.inr i) c) = z (Sum.inl i) * c := by
  rw [spForm_apply]
  simp [CFSG.ClassicalInvolution.Models.SymplecticPairs.gram, dotProduct, Matrix.mulVec,
    Fintype.sum_sum_type, Pi.single_apply, Matrix.fromBlocks, Matrix.one_apply, CharTwo.neg_eq]

theorem spForm_vv (hn : 3 ≤ n) (z : Fin n ⊕ Fin n → K) (x0 x1 x2 y0 y1 y2 : K) :
    spForm n K z (vv hn x0 x1 x2 y0 y1 y2) =
      z (Sum.inr ⟨0, by omega⟩) * x0 + z (Sum.inr ⟨1, by omega⟩) * x1 + z (Sum.inr ⟨2, by omega⟩) * x2 +
      z (Sum.inl ⟨0, by omega⟩) * y0 + z (Sum.inl ⟨1, by omega⟩) * y1 + z (Sum.inl ⟨2, by omega⟩) * y2 := by
  unfold vv
  simp only [map_add, spForm_single_inl', spForm_single_inr']

theorem spEnd_tv (u z : Fin n ⊕ Fin n → K) :
    spEnd (spTransvection u (1 : K)) z = z + spForm n K z u • u := by
  rw [spEnd_spTransvection, one_mul]

theorem vv_apply_inl (hn : 3 ≤ n) (x0 x1 x2 y0 y1 y2 : K) (i : Fin n) :
    vv hn x0 x1 x2 y0 y1 y2 (Sum.inl i) =
      (if i.val = 0 then x0 else 0) + (if i.val = 1 then x1 else 0) + (if i.val = 2 then x2 else 0) := by
  simp [vv, Pi.single_apply, Fin.ext_iff]

theorem vv_apply_inr (hn : 3 ≤ n) (x0 x1 x2 y0 y1 y2 : K) (i : Fin n) :
    vv hn x0 x1 x2 y0 y1 y2 (Sum.inr i) =
      (if i.val = 0 then y0 else 0) + (if i.val = 1 then y1 else 0) + (if i.val = 2 then y2 else 0) := by
  simp [vv, Pi.single_apply, Fin.ext_iff]


/- Close a coordinatewise identity `z + (poly in coordinates of z) = z + ...` in characteristic 2. -/
set_option hygiene false in
macro "coord_close" : tactic => `(tactic| (
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have e2 : (2 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2 2).2 (by norm_num)
  have e4 : (4 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2 4).2 (by norm_num)
  have e6 : (6 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2 6).2 (by norm_num)
  have e8 : (8 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2 8).2 (by norm_num)
  have e10 : (10 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2 10).2 (by norm_num)
  have e12 : (12 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2 12).2 (by norm_num)
  have e14 : (14 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2 14).2 (by norm_num)
  have e16 : (16 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2 16).2 (by norm_num)
  have e18 : (18 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2 18).2 (by norm_num)
  have e20 : (20 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2 20).2 (by norm_num)
  have e22 : (22 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2 22).2 (by norm_num)
  have e24 : (24 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2 24).2 (by norm_num)
  have e26 : (26 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2 26).2 (by norm_num)
  have e28 : (28 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2 28).2 (by norm_num)
  have e30 : (30 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2 30).2 (by norm_num)
  have e32 : (32 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2 32).2 (by norm_num)
  have e34 : (34 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2 34).2 (by norm_num)
  have e36 : (36 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2 36).2 (by norm_num)
  have e38 : (38 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2 38).2 (by norm_num)
  have e40 : (40 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2 40).2 (by norm_num)
  have e42 : (42 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2 42).2 (by norm_num)
  have e44 : (44 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2 44).2 (by norm_num)
  have e46 : (46 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2 46).2 (by norm_num)
  have e48 : (48 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2 48).2 (by norm_num)
  have e50 : (50 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2 50).2 (by norm_num)
  have e52 : (52 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2 52).2 (by norm_num)
  have e54 : (54 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2 54).2 (by norm_num)
  have e56 : (56 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2 56).2 (by norm_num)
  have e58 : (58 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2 58).2 (by norm_num)
  have e60 : (60 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2 60).2 (by norm_num)
  have e62 : (62 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2 62).2 (by norm_num)
  have e3 : (3 : K) = 1 := by rw [show (3 : K) = 2 + 1 by norm_num, e2, zero_add]
  have e5 : (5 : K) = 1 := by rw [show (5 : K) = 4 + 1 by norm_num, e4, zero_add]
  have e7 : (7 : K) = 1 := by rw [show (7 : K) = 6 + 1 by norm_num, e6, zero_add]
  have e9 : (9 : K) = 1 := by rw [show (9 : K) = 8 + 1 by norm_num, e8, zero_add]
  have e11 : (11 : K) = 1 := by rw [show (11 : K) = 10 + 1 by norm_num, e10, zero_add]
  have e13 : (13 : K) = 1 := by rw [show (13 : K) = 12 + 1 by norm_num, e12, zero_add]
  have e15 : (15 : K) = 1 := by rw [show (15 : K) = 14 + 1 by norm_num, e14, zero_add]
  have e17 : (17 : K) = 1 := by rw [show (17 : K) = 16 + 1 by norm_num, e16, zero_add]
  have e19 : (19 : K) = 1 := by rw [show (19 : K) = 18 + 1 by norm_num, e18, zero_add]
  have e21 : (21 : K) = 1 := by rw [show (21 : K) = 20 + 1 by norm_num, e20, zero_add]
  have e23 : (23 : K) = 1 := by rw [show (23 : K) = 22 + 1 by norm_num, e22, zero_add]
  have e25 : (25 : K) = 1 := by rw [show (25 : K) = 24 + 1 by norm_num, e24, zero_add]
  have e27 : (27 : K) = 1 := by rw [show (27 : K) = 26 + 1 by norm_num, e26, zero_add]
  have e29 : (29 : K) = 1 := by rw [show (29 : K) = 28 + 1 by norm_num, e28, zero_add]
  have e31 : (31 : K) = 1 := by rw [show (31 : K) = 30 + 1 by norm_num, e30, zero_add]
  have e33 : (33 : K) = 1 := by rw [show (33 : K) = 32 + 1 by norm_num, e32, zero_add]
  have e35 : (35 : K) = 1 := by rw [show (35 : K) = 34 + 1 by norm_num, e34, zero_add]
  have e37 : (37 : K) = 1 := by rw [show (37 : K) = 36 + 1 by norm_num, e36, zero_add]
  have e39 : (39 : K) = 1 := by rw [show (39 : K) = 38 + 1 by norm_num, e38, zero_add]
  have e41 : (41 : K) = 1 := by rw [show (41 : K) = 40 + 1 by norm_num, e40, zero_add]
  have e43 : (43 : K) = 1 := by rw [show (43 : K) = 42 + 1 by norm_num, e42, zero_add]
  have e45 : (45 : K) = 1 := by rw [show (45 : K) = 44 + 1 by norm_num, e44, zero_add]
  have e47 : (47 : K) = 1 := by rw [show (47 : K) = 46 + 1 by norm_num, e46, zero_add]
  have e49 : (49 : K) = 1 := by rw [show (49 : K) = 48 + 1 by norm_num, e48, zero_add]
  have e51 : (51 : K) = 1 := by rw [show (51 : K) = 50 + 1 by norm_num, e50, zero_add]
  have e53 : (53 : K) = 1 := by rw [show (53 : K) = 52 + 1 by norm_num, e52, zero_add]
  have e55 : (55 : K) = 1 := by rw [show (55 : K) = 54 + 1 by norm_num, e54, zero_add]
  have e57 : (57 : K) = 1 := by rw [show (57 : K) = 56 + 1 by norm_num, e56, zero_add]
  have e59 : (59 : K) = 1 := by rw [show (59 : K) = 58 + 1 by norm_num, e58, zero_add]
  have e61 : (61 : K) = 1 := by rw [show (61 : K) = 60 + 1 by norm_num, e60, zero_add]
  have e63 : (63 : K) = 1 := by rw [show (63 : K) = 62 + 1 by norm_num, e62, zero_add]
  funext i
  rcases i with i | i <;>
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vv_apply_inl, vv_apply_inr] <;>
  (by_cases h0 : i.val = 0 <;> by_cases h1 : i.val = 1 <;> by_cases h2' : i.val = 2 <;>
    simp [h0, h1, h2', one_add_one_eq_two] <;> ring_nf <;> simp [e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57, e58, e59, e60, e61, e62, e63] <;> (try ring_nf))))

theorem six_word (hn : 3 ≤ n) (z : Fin n ⊕ Fin n → K) :
    spEnd (spTransvection (vv hn 0 0 1 1 0 1 : Fin n ⊕ Fin n → K) (1 : K) *
      spTransvection (vv hn 0 0 1 0 0 1) 1 * spTransvection (vv hn 0 1 0 0 0 0) 1 *
      spTransvection (vv hn 0 1 0 1 0 0) 1 * spTransvection (vv hn 0 1 1 1 0 1) 1 *
      spTransvection (vv hn 0 1 1 0 0 1) 1) z =
    spEnd (spTransvection (vv hn 0 0 0 1 0 0 : Fin n ⊕ Fin n → K) (1 : K)) z := by
  simp only [spEnd_mul, Module.End.mul_apply, spEnd_tv, spForm_vv, map_add, LinearMap.add_apply,
    map_smul, LinearMap.smul_apply, smul_eq_mul]
  coord_close

/-- the word `y` -/
noncomputable def yw (hn : 3 ≤ n) : StatedSp n K :=
  spTransvection (vv hn 0 0 0 1 1 1 : Fin n ⊕ Fin n → K) 1 *
    spTransvection (vv hn 0 1 0 1 0 1) 1 * spTransvection (vv hn 0 1 0 1 1 0) 1 *
    spTransvection (vv hn 0 0 0 0 0 1) 1

theorem yw_a1 (hn : 3 ≤ n) : spEnd (yw hn) (vv hn 0 0 1 1 0 1 : Fin n ⊕ Fin n → K) = vv hn 0 1 1 0 0 1 := by
  simp only [yw, spEnd_mul, Module.End.mul_apply, spEnd_tv, spForm_vv, map_add, LinearMap.add_apply,
    map_smul, LinearMap.smul_apply, smul_eq_mul]
  coord_close

theorem yw_a2 (hn : 3 ≤ n) : spEnd (yw hn) (vv hn 0 0 1 0 0 1 : Fin n ⊕ Fin n → K) = vv hn 0 1 1 1 0 1 := by
  simp only [yw, spEnd_mul, Module.End.mul_apply, spEnd_tv, spForm_vv, map_add, LinearMap.add_apply,
    map_smul, LinearMap.smul_apply, smul_eq_mul]
  coord_close

theorem yw_a3 (hn : 3 ≤ n) : spEnd (yw hn) (vv hn 0 1 0 0 0 0 : Fin n ⊕ Fin n → K) = vv hn 0 1 0 1 0 0 := by
  simp only [yw, spEnd_mul, Module.End.mul_apply, spEnd_tv, spForm_vv, map_add, LinearMap.add_apply,
    map_smul, LinearMap.smul_apply, smul_eq_mul]
  coord_close

theorem tv_inv (u : Fin n ⊕ Fin n → K) :
    (spTransvection u (1 : K))⁻¹ = spTransvection u 1 := by
  rw [spTransvection_inv, CharTwo.neg_eq]

theorem comm_tf0 (hn : 3 ≤ n) :
    ∃ x y : StatedSp n K, x * y * x⁻¹ * y⁻¹ = spTransvection (vv hn 0 0 0 1 0 0 : Fin n ⊕ Fin n → K) 1 := by
  set a1 : Fin n ⊕ Fin n → K := vv hn 0 0 1 1 0 1
  set a2 : Fin n ⊕ Fin n → K := vv hn 0 0 1 0 0 1
  set a3 : Fin n ⊕ Fin n → K := vv hn 0 1 0 0 0 0
  refine ⟨spTransvection a1 1 * spTransvection a2 1 * spTransvection a3 1, yw hn, ?_⟩
  have e1 : ∀ u : Fin n ⊕ Fin n → K, yw hn * spTransvection u (1 : K) * (yw hn)⁻¹ =
      spTransvection (spEnd (yw hn) u) 1 := fun u => spTransvection_conj _ _ _
  have h1 : yw hn * spTransvection a1 (1 : K) * (yw hn)⁻¹ = spTransvection (vv hn 0 1 1 0 0 1) 1 := by
    rw [e1, yw_a1]
  have h2 : yw hn * spTransvection a2 (1 : K) * (yw hn)⁻¹ = spTransvection (vv hn 0 1 1 1 0 1) 1 := by
    rw [e1, yw_a2]
  have h3 : yw hn * spTransvection a3 (1 : K) * (yw hn)⁻¹ = spTransvection (vv hn 0 1 0 1 0 0) 1 := by
    rw [e1, yw_a3]
  have key : (spTransvection a1 (1 : K) * spTransvection a2 1 * spTransvection a3 1) * yw hn *
        (spTransvection a1 (1 : K) * spTransvection a2 1 * spTransvection a3 1)⁻¹ * (yw hn)⁻¹ =
      spTransvection a1 1 * spTransvection a2 1 * spTransvection a3 1 *
        (spTransvection (vv hn 0 1 0 1 0 0) 1 * spTransvection (vv hn 0 1 1 1 0 1) 1 *
          spTransvection (vv hn 0 1 1 0 0 1) 1) := by
    rw [← h1, ← h2, ← h3]
    simp only [_root_.mul_inv_rev, tv_inv]
    group
  rw [key]
  apply CFSG.LocalAnalysis.GLTheoremA.T171Sh.spEnd_injective (r := n) (K := K)
  apply LinearMap.ext
  intro z
  have := six_word hn z
  simp only [spEnd_mul, Module.End.mul_apply] at this ⊢
  exact this

open CFSG.LieType.Universal.Symplectic.SpExtras (mat) in
/-- A symplectic transvection (rank of `g - 1` equal to `1`) in `Sp_{2n}(K)`, `char K = 2`, `n ≥ 3`,
`K` finite, is a commutator of two elements of `Sp_{2n}(K)`. -/
theorem sp_transvection_comm_even (hn : 3 ≤ n) [Finite K] (g : StatedSp n K)
    (hr : (mat n K g - 1).rank = 1) :
    ∃ x y : StatedSp n K, x * y * x⁻¹ * y⁻¹ = g := by
  obtain ⟨u, c, hu, hc, huc⟩ :=
    CFSG.ComponentClassification.RankTwoClassical.exists_transvection_form g hr
  obtain ⟨d, hd⟩ := isSquare_of_charTwo' (R := K) c
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hc (by simpa using hd)
  -- g = spTransvection (d • u) 1
  have hg : g = spTransvection (d • u) (1 : K) := by
    apply CFSG.LocalAnalysis.GLTheoremA.T171Sh.spEnd_injective (r := n) (K := K)
    apply LinearMap.ext
    intro v
    rw [spEnd_tv]
    have h1 : mat n K g *ᵥ v = v + (c * CFSG.ClassicalInvolution.Models.SymplecticPairs.form u v) • u := by
      have := huc v
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add'] at this
      exact this
    have hform : CFSG.ClassicalInvolution.Models.SymplecticPairs.form u v = spForm n K v u := by
      have h := CFSG.ClassicalInvolution.Models.SymplecticPairs.form_antisymm (K := K) (n := n) u v
      rw [CharTwo.neg_eq] at h
      rw [spForm_apply, ← h]; rfl
    rw [spEnd_apply]
    show mat n K g *ᵥ v = _
    rw [h1, hform, map_smul, smul_eq_mul, smul_smul, hd]
    congr 2
    ring
  obtain ⟨s0, hs0⟩ := exists_spEnd_eq (K := K) (r := n) (u := (vv hn 0 0 0 1 0 0 : Fin n ⊕ Fin n → K))
    (v := d • u) (by
      intro h
      have := congrFun h (Sum.inr ⟨0, by omega⟩)
      simp [vv, Pi.single_apply] at this)
    (smul_ne_zero hd0 hu)
  obtain ⟨x, y, hxy⟩ := comm_tf0 (K := K) hn
  refine ⟨s0 * x * s0⁻¹, s0 * y * s0⁻¹, ?_⟩
  have : s0 * (x * y * x⁻¹ * y⁻¹) * s0⁻¹ = g := by
    rw [hxy, spTransvection_conj, hs0, hg]
  rw [← this]
  group

end CFSG.LeanEval.Ore.PSpTransv
