module

public import CFSG.Open.StatedDefs
public import CFSG.LocalAnalysis.ComponentClassification.RankTwoClassicalAS76aProofSpSetup
public import Mathlib.Tactic.ReduceModChar
public import CFSG.RankThree.PartOne.KC.SymplecticFullRankTwo
public import CFSG.LocalAnalysis.GLTheoremA.CatA.T171ShapeSpBlockComm

/-!
# `Sp_{2n}(K)`, `|K| = 3`, `n ≥ 2`: a symplectic transvection is a commutator
Witness found by computer (`numerics/psp-transv3/`): with `x = t_{a₁,1} t_{a₂,-1}`,
`y = t_{b₁,-1} t_{b₂,1}`, `[x, y] = t_{f₁,-1}` (all vectors in the first two hyperbolic pairs).
-/

public section

namespace CFSG.LeanEval.Ore.PSpTransv3

open Matrix CFSG.Open CFSG.RankThree.PartOne.KCSpFull CFSG.RankThree.Classical

variable {n : ℕ} {K : Type} [Field K]

/-- `vv x₀ x₁ y₀ y₁ = x₀ e₀ + x₁ e₁ + y₀ f₀ + y₁ f₁`. -/
@[expose] def vv (hn : 2 ≤ n) (x0 x1 y0 y1 : K) : Fin n ⊕ Fin n → K :=
  Pi.single (Sum.inl ⟨0, by omega⟩) x0 + Pi.single (Sum.inl ⟨1, by omega⟩) x1 +
    Pi.single (Sum.inr ⟨0, by omega⟩) y0 + Pi.single (Sum.inr ⟨1, by omega⟩) y1

theorem spForm_single_inl' (z : Fin n ⊕ Fin n → K) (i : Fin n) (c : K) :
    spForm n K z (Pi.single (Sum.inl i) c) = -(z (Sum.inr i) * c) := by
  rw [spForm_apply]
  simp [CFSG.ClassicalInvolution.Models.SymplecticPairs.gram, dotProduct, Matrix.mulVec,
    Fintype.sum_sum_type, Pi.single_apply, Matrix.fromBlocks, Matrix.one_apply]

theorem spForm_single_inr' (z : Fin n ⊕ Fin n → K) (i : Fin n) (c : K) :
    spForm n K z (Pi.single (Sum.inr i) c) = z (Sum.inl i) * c := by
  rw [spForm_apply]
  simp [CFSG.ClassicalInvolution.Models.SymplecticPairs.gram, dotProduct, Matrix.mulVec,
    Fintype.sum_sum_type, Pi.single_apply, Matrix.fromBlocks, Matrix.one_apply]

theorem spForm_vv (hn : 2 ≤ n) (z : Fin n ⊕ Fin n → K) (x0 x1 y0 y1 : K) :
    spForm n K z (vv hn x0 x1 y0 y1) =
      -(z (Sum.inr ⟨0, by omega⟩) * x0) - z (Sum.inr ⟨1, by omega⟩) * x1 +
      z (Sum.inl ⟨0, by omega⟩) * y0 + z (Sum.inl ⟨1, by omega⟩) * y1 := by
  unfold vv
  simp only [map_add, spForm_single_inl', spForm_single_inr']
  ring

theorem vv_apply_inl (hn : 2 ≤ n) (x0 x1 y0 y1 : K) (i : Fin n) :
    vv hn x0 x1 y0 y1 (Sum.inl i) = (if i.val = 0 then x0 else 0) + (if i.val = 1 then x1 else 0) := by
  simp [vv, Pi.single_apply, Fin.ext_iff]

theorem vv_apply_inr (hn : 2 ≤ n) (x0 x1 y0 y1 : K) (i : Fin n) :
    vv hn x0 x1 y0 y1 (Sum.inr i) = (if i.val = 0 then y0 else 0) + (if i.val = 1 then y1 else 0) := by
  simp [vv, Pi.single_apply, Fin.ext_iff]

theorem spEnd_tv (u z : Fin n ⊕ Fin n → K) (c : K) :
    spEnd (spTransvection u c) z = z + (c * spForm n K z u) • u := spEnd_spTransvection u c z

variable [CharP K 3]

set_option hygiene false in
macro "coord_close3" : tactic => `(tactic| (
  have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  have e2 : (2 : K) = (-1) := by linear_combination (1 : K) * h3
  have e3 : (3 : K) = 0 := by linear_combination (1 : K) * h3
  have e4 : (4 : K) = 1 := by linear_combination (1 : K) * h3
  have e5 : (5 : K) = (-1) := by linear_combination (2 : K) * h3
  have e6 : (6 : K) = 0 := by linear_combination (2 : K) * h3
  have e7 : (7 : K) = 1 := by linear_combination (2 : K) * h3
  have e8 : (8 : K) = (-1) := by linear_combination (3 : K) * h3
  have e9 : (9 : K) = 0 := by linear_combination (3 : K) * h3
  have e10 : (10 : K) = 1 := by linear_combination (3 : K) * h3
  have e11 : (11 : K) = (-1) := by linear_combination (4 : K) * h3
  have e12 : (12 : K) = 0 := by linear_combination (4 : K) * h3
  have e13 : (13 : K) = 1 := by linear_combination (4 : K) * h3
  have e14 : (14 : K) = (-1) := by linear_combination (5 : K) * h3
  have e15 : (15 : K) = 0 := by linear_combination (5 : K) * h3
  have e16 : (16 : K) = 1 := by linear_combination (5 : K) * h3
  have e17 : (17 : K) = (-1) := by linear_combination (6 : K) * h3
  have e18 : (18 : K) = 0 := by linear_combination (6 : K) * h3
  have e19 : (19 : K) = 1 := by linear_combination (6 : K) * h3
  have e20 : (20 : K) = (-1) := by linear_combination (7 : K) * h3
  have e21 : (21 : K) = 0 := by linear_combination (7 : K) * h3
  have e22 : (22 : K) = 1 := by linear_combination (7 : K) * h3
  have e23 : (23 : K) = (-1) := by linear_combination (8 : K) * h3
  have e24 : (24 : K) = 0 := by linear_combination (8 : K) * h3
  have e25 : (25 : K) = 1 := by linear_combination (8 : K) * h3
  have e26 : (26 : K) = (-1) := by linear_combination (9 : K) * h3
  have e27 : (27 : K) = 0 := by linear_combination (9 : K) * h3
  have e28 : (28 : K) = 1 := by linear_combination (9 : K) * h3
  have e29 : (29 : K) = (-1) := by linear_combination (10 : K) * h3
  have e30 : (30 : K) = 0 := by linear_combination (10 : K) * h3
  have e31 : (31 : K) = 1 := by linear_combination (10 : K) * h3
  have e32 : (32 : K) = (-1) := by linear_combination (11 : K) * h3
  have e33 : (33 : K) = 0 := by linear_combination (11 : K) * h3
  have e34 : (34 : K) = 1 := by linear_combination (11 : K) * h3
  have e35 : (35 : K) = (-1) := by linear_combination (12 : K) * h3
  have e36 : (36 : K) = 0 := by linear_combination (12 : K) * h3
  have e37 : (37 : K) = 1 := by linear_combination (12 : K) * h3
  have e38 : (38 : K) = (-1) := by linear_combination (13 : K) * h3
  have e39 : (39 : K) = 0 := by linear_combination (13 : K) * h3
  have e40 : (40 : K) = 1 := by linear_combination (13 : K) * h3
  have e41 : (41 : K) = (-1) := by linear_combination (14 : K) * h3
  have e42 : (42 : K) = 0 := by linear_combination (14 : K) * h3
  have e43 : (43 : K) = 1 := by linear_combination (14 : K) * h3
  have e44 : (44 : K) = (-1) := by linear_combination (15 : K) * h3
  have e45 : (45 : K) = 0 := by linear_combination (15 : K) * h3
  have e46 : (46 : K) = 1 := by linear_combination (15 : K) * h3
  have e47 : (47 : K) = (-1) := by linear_combination (16 : K) * h3
  have e48 : (48 : K) = 0 := by linear_combination (16 : K) * h3
  funext i
  rcases i with i | i <;>
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vv_apply_inl, vv_apply_inr] <;>
  (by_cases h0 : i.val = 0 <;> by_cases h1 : i.val = 1 <;>
    simp [h0, h1] <;> ring_nf <;> simp [e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48] <;> (try ring_nf))))

theorem four_word (hn : 2 ≤ n) (z : Fin n ⊕ Fin n → K) :
    spEnd (spTransvection (vv hn 1 0 1 0 : Fin n ⊕ Fin n → K) (1 : K) *
      spTransvection (vv hn 1 0 1 1) (-1) * spTransvection (vv hn 1 0 1 (-1)) 1 *
      spTransvection (vv hn 1 0 1 1) (-1)) z =
    spEnd (spTransvection (vv hn 0 0 0 1 : Fin n ⊕ Fin n → K) (-1)) z := by
  simp only [spEnd_mul, Module.End.mul_apply, spEnd_tv, spForm_vv, map_add, LinearMap.add_apply,
    map_smul, LinearMap.smul_apply, smul_eq_mul]
  coord_close3

/-- the word `y` -/
noncomputable def yw (hn : 2 ≤ n) : StatedSp n K :=
  spTransvection (vv hn 0 0 (-1) 1 : Fin n ⊕ Fin n → K) (-1) *
    spTransvection (vv hn 0 0 1 0) 1

theorem yw_a1 (hn : 2 ≤ n) :
    spEnd (yw hn) (vv hn 1 0 1 0 : Fin n ⊕ Fin n → K) = vv hn 1 0 1 1 := by
  simp only [yw, spEnd_mul, Module.End.mul_apply, spEnd_tv, spForm_vv, map_add, LinearMap.add_apply,
    map_smul, LinearMap.smul_apply, smul_eq_mul]
  coord_close3

theorem yw_a2 (hn : 2 ≤ n) :
    spEnd (yw hn) (vv hn 1 0 1 1 : Fin n ⊕ Fin n → K) = vv hn 1 0 1 (-1) := by
  simp only [yw, spEnd_mul, Module.End.mul_apply, spEnd_tv, spForm_vv, map_add, LinearMap.add_apply,
    map_smul, LinearMap.smul_apply, smul_eq_mul]
  coord_close3

theorem comm_tf (hn : 2 ≤ n) :
    ∃ x y : StatedSp n K, x * y * x⁻¹ * y⁻¹ =
      spTransvection (vv hn 0 0 0 1 : Fin n ⊕ Fin n → K) (-1) := by
  set a1 : Fin n ⊕ Fin n → K := vv hn 1 0 1 0
  set a2 : Fin n ⊕ Fin n → K := vv hn 1 0 1 1
  set a3 : Fin n ⊕ Fin n → K := vv hn 1 0 1 (-1)
  refine ⟨spTransvection a1 1 * spTransvection a2 (-1), yw hn, ?_⟩
  have e1 : ∀ (u : Fin n ⊕ Fin n → K) (c : K), yw hn * spTransvection u c * (yw hn)⁻¹ =
      spTransvection (spEnd (yw hn) u) c := fun u c => spTransvection_conj _ _ _
  have h1 : yw hn * spTransvection a1 (1 : K) * (yw hn)⁻¹ = spTransvection a2 1 := by
    rw [e1, yw_a1]
  have h2 : yw hn * spTransvection a2 (-1 : K) * (yw hn)⁻¹ = spTransvection a3 (-1) := by
    rw [e1, yw_a2]
  have key : (spTransvection a1 (1 : K) * spTransvection a2 (-1)) * yw hn *
        (spTransvection a1 (1 : K) * spTransvection a2 (-1))⁻¹ * (yw hn)⁻¹ =
      spTransvection a1 1 * spTransvection a2 (-1) *
        (spTransvection a2 (1 : K) * spTransvection a3 (-1))⁻¹ := by
    rw [← h1, ← h2]
    group
  rw [key]
  simp only [_root_.mul_inv_rev, spTransvection_inv, neg_neg]
  apply CFSG.LocalAnalysis.GLTheoremA.T171Sh.spEnd_injective (r := n) (K := K)
  apply LinearMap.ext
  intro z
  have := four_word hn z
  simp only [spEnd_mul, Module.End.mul_apply] at this ⊢
  exact this

theorem comm_tf_one (hn : 2 ≤ n) :
    ∃ x y : StatedSp n K, x * y * x⁻¹ * y⁻¹ =
      spTransvection (vv hn 0 0 0 1 : Fin n ⊕ Fin n → K) 1 := by
  obtain ⟨x, y, h⟩ := comm_tf (K := K) hn
  refine ⟨y, x, ?_⟩
  have := congrArg (·⁻¹) h
  simp only [_root_.mul_inv_rev, inv_inv, spTransvection_inv, neg_neg] at this
  rw [← this]
  group

omit [CharP K 3] in
theorem eq_zero_or_one_or_neg_one [Finite K] (hK : Nat.card K = 3) (c : K) :
    c = 0 ∨ c = 1 ∨ c = -1 := by
  classical
  haveI := Fintype.ofFinite K
  have hcard : Fintype.card K = 3 := by rw [← Nat.card_eq_fintype_card]; exact hK
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : CharP K 3 := charP_of_card_eq_prime hcard
  by_contra hc
  push Not at hc
  obtain ⟨h0, h1, h2⟩ := hc
  have hne : (1 : K) ≠ -1 := by
    intro h
    have : (2 : K) = 0 := by linear_combination h
    have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
    apply one_ne_zero (α := K)
    linear_combination h3 - this
  have : ({0, 1, -1, c} : Finset K).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
    · simp
    · simp [Ne.symm h2]
    · simp [Ne.symm h1, hne]
    · simp [Ne.symm h0]
  have := Finset.card_le_univ ({0, 1, -1, c} : Finset K)
  omega

omit [CharP K 3] in
open CFSG.LieType.Universal.Symplectic.SpExtras (mat) in
/-- A symplectic transvection (rank of `g - 1` equal to `1`) in `Sp_{2n}(K)`, `|K| = 3`, `n ≥ 2`,
is a commutator of two elements of `Sp_{2n}(K)`. -/
theorem sp_transvection_comm_three (hn : 2 ≤ n) [Finite K] (hK : Nat.card K = 3)
    (g : StatedSp n K) (hr : (mat n K g - 1).rank = 1) :
    ∃ x y : StatedSp n K, x * y * x⁻¹ * y⁻¹ = g := by
  obtain ⟨u, c, hu, hc, huc⟩ :=
    CFSG.ComponentClassification.RankTwoClassical.exists_transvection_form g hr
  have hg : g = spTransvection u (-c) := by
    apply CFSG.LocalAnalysis.GLTheoremA.T171Sh.spEnd_injective (r := n) (K := K)
    apply LinearMap.ext
    intro v
    rw [spEnd_tv]
    have h1 : mat n K g *ᵥ v = v + (c * CFSG.ClassicalInvolution.Models.SymplecticPairs.form u v) • u := by
      have := huc v
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add'] at this
      exact this
    have hform : CFSG.ClassicalInvolution.Models.SymplecticPairs.form u v = -spForm n K v u := by
      have h := CFSG.ClassicalInvolution.Models.SymplecticPairs.form_antisymm (K := K) (n := n) v u
      rw [spForm_apply]
      rw [h]
      rfl
    rw [spEnd_apply]
    show mat n K g *ᵥ v = _
    rw [h1, hform]
    congr 2
    ring
  obtain ⟨s0, hs0⟩ := exists_spEnd_eq (K := K) (r := n) (u := (vv hn 0 0 0 1 : Fin n ⊕ Fin n → K))
    (v := u) (by
      intro h
      have := congrFun h (Sum.inr ⟨1, by omega⟩)
      simp [vv, Pi.single_apply] at this)
    hu
  have hc' : -c = 1 ∨ -c = -1 := by
    rcases eq_zero_or_one_or_neg_one hK (-c) with h | h | h
    · exact absurd (neg_eq_zero.1 h) hc
    · exact Or.inl h
    · exact Or.inr h
  haveI := Fintype.ofFinite K
  have hcard : Fintype.card K = 3 := by rw [← Nat.card_eq_fintype_card]; exact hK
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : CharP K 3 := charP_of_card_eq_prime hcard
  obtain ⟨x, y, hxy⟩ := comm_tf_one (K := K) hn
  obtain ⟨x', y', hxy'⟩ := comm_tf (K := K) hn
  rcases hc' with h | h
  · refine ⟨s0 * x * s0⁻¹, s0 * y * s0⁻¹, ?_⟩
    have : s0 * (x * y * x⁻¹ * y⁻¹) * s0⁻¹ = g := by
      rw [hxy, spTransvection_conj, hs0, hg, h]
    rw [← this]
    group
  · refine ⟨s0 * x' * s0⁻¹, s0 * y' * s0⁻¹, ?_⟩
    have : s0 * (x' * y' * x'⁻¹ * y'⁻¹) * s0⁻¹ = g := by
      rw [hxy', spTransvection_conj, hs0, hg, h]
    rw [← this]
    group

end CFSG.LeanEval.Ore.PSpTransv3
