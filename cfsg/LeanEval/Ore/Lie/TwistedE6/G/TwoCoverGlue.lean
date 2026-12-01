module

public import LeanEval.Ore.Lie.TwistedE6.G.TwoGen2
public import LeanEval.Ore.Sporadic.E6Two.GenCodes
public import LeanEval.Ore.Sporadic.E6Two.MatGrp

/-!
# ²E₆(2): the packed `F₄` codes of the 24 generators represent their matrices (`gens_pr`)

`eB j` is the packed bit matrix of the root operator `E_j` over `F₂` (`E_j` sends the basis vector `b`
to `± e_t`, `t = dig(op j, b)/2 - 1`; signs vanish in characteristic 2); `idB` the identity.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.LeanEval.Ore.E6Two

/-- the identity as a packed bit matrix -/
@[expose] def idB : ℕ := (List.range 27).foldl (fun acc a => acc ||| (1 <<< (28 * a))) 0

/-- the packed bit matrix of the root operator `E_j` -/
@[expose] def eB (j : ℕ) : ℕ :=
  (List.range 27).foldl (fun acc b =>
    let c := dig (e6Data.op j) b
    if 2 ≤ c ∧ c / 2 - 1 < 27 then acc ||| (1 <<< (27 * (c / 2 - 1) + b)) else acc) 0

theorem idB_bit : ∀ a < 27, ∀ b < 27, idB.testBit (27 * a + b) = decide (a = b) := by
  decide +kernel

theorem eB_bit : ∀ j < 72, ∀ a < 27, ∀ b < 27, (eB j).testBit (27 * a + b) =
    decide (2 ≤ dig (e6Data.op j) b ∧ dig (e6Data.op j) b / 2 - 1 = a) := by
  decide +kernel

variable {k : Type} [Field k]

/-- `E_j` as an endomorphism of `Fin 27 →₀ k` -/
@[expose] def E27 (k : Type) [Field k] (j : ℕ) : Module.End k (Fin 27 →₀ k) := e6Data.E k j

theorem neg_one_pow_char2 (h2 : (2 : k) = 0) (n : ℕ) : (-1 : k) ^ n = 1 := by
  have : (-1 : k) = 1 := by
    have : (1 : k) + 1 = 0 := by rw [one_add_one_eq_two, h2]
    exact neg_eq_of_add_eq_zero_right this
  rw [this, one_pow]

/-- entries of the root operator `E_j` in characteristic 2 -/
theorem entry_E (h2 : (2 : k) = 0) (j : ℕ) (a b : Fin 27) :
    entry (E27 k j) a b =
      bk (decide (2 ≤ dig (e6Data.op j) b ∧ dig (e6Data.op j) b / 2 - 1 = a.val)) := by
  unfold entry E27 MinData.E
  change (toEnd k 27 (e6Data.op j)) (Finsupp.single b 1) a = _
  rw [toEnd_single]
  unfold digVec
  by_cases hc : 2 ≤ dig (e6Data.op j) b ∧ dig (e6Data.op j) b / 2 - 1 < 27
  · rw [dif_pos hc]
    rw [Finsupp.smul_apply, Finsupp.single_apply, neg_one_pow_char2 h2]
    by_cases ha : dig (e6Data.op j) b / 2 - 1 = a.val
    · have : (⟨dig (e6Data.op j) b / 2 - 1, hc.2⟩ : Fin 27) = a := Fin.ext ha
      simp [bk, this, hc.1, ha]
    · have : (⟨dig (e6Data.op j) b / 2 - 1, hc.2⟩ : Fin 27) ≠ a := fun h => ha (by simpa using congrArg Fin.val h)
      simp [bk, this, ha]
  · rw [dif_neg hc]
    have : ¬ (2 ≤ dig (e6Data.op j) b ∧ dig (e6Data.op j) b / 2 - 1 = a.val) := fun h =>
      hc ⟨h.1, by rw [h.2]; exact a.2⟩
    simp [bk, this]

theorem entry_id (a b : Fin 27) : entry (1 : Module.End k (Fin 27 →₀ k)) a b = bk (idB.testBit (27 * a.val + b.val)) := by
  rw [entry_one, idB_bit a.val a.2 b.val b.2]
  by_cases h : a = b
  · simp [h, bk]
  · have : ¬ a.val = b.val := fun h' => h (Fin.ext h')
    simp [h, bk, this]

theorem entry_xu (c : k) (j : ℕ) (a b : Fin 27) :
    entry (1 + c • E27 k j) a b = entry (1 : Module.End k (Fin 27 →₀ k)) a b +
      c * entry (E27 k j) a b := by
  unfold entry
  simp [LinearMap.add_apply, LinearMap.smul_apply, Finsupp.add_apply, Finsupp.smul_apply]

theorem eB_entry (h2 : (2 : k) = 0) {j : ℕ} (hj : j < 72) (a b : Fin 27) :
    entry (E27 k j) a b = bk ((eB j).testBit (27 * a.val + b.val)) := by
  rw [entry_E h2, eB_bit j hj a.val a.2 b.val b.2]

variable {ω : k}

theorem PRM_xu1 (h2 : (2 : k) = 0) {j : ℕ} (hj : j < 72) :
    PRM ω (idB ^^^ eB j, 0) (1 + (1 : k) • E27 k j) := by
  intro a b
  rw [entry_xu, entry_id, eB_entry h2 hj]
  unfold val
  simp only [Nat.testBit_xor, bk_xor h2, Nat.zero_testBit, one_mul]
  simp [bk]

theorem PRM_xuw (h2 : (2 : k) = 0) {j : ℕ} (hj : j < 72) :
    PRM ω (idB, eB j) (1 + ω • E27 k j) := by
  intro a b
  rw [entry_xu, entry_id, eB_entry h2 hj]
  unfold val
  ring

theorem PRM_xuw2 (h2 : (2 : k) = 0) {j : ℕ} (hj : j < 72) :
    PRM ω (idB ^^^ eB j, eB j) (1 + (ω + 1) • E27 k j) := by
  intro a b
  rw [entry_xu, entry_id, eB_entry h2 hj]
  unfold val
  simp only [Nat.testBit_xor, bk_xor h2]
  ring

theorem genCode_fix : ∀ i : Fin 12,
    genCode.getD i.val (0, 0) = (idB ^^^ eB (fixIdx i), 0) := by
  decide +kernel

theorem genCode_pair : ∀ j : Fin 12, genCode.getD (12 + j.val) (0, 0) =
    (if j.val % 2 = 0 then
      mulC (idB ^^^ eB (pairIdx ⟨j.val / 2, by omega⟩).1, 0)
        (idB ^^^ eB (pairIdx ⟨j.val / 2, by omega⟩).2, 0)
    else
      mulC (idB, eB (pairIdx ⟨j.val / 2, by omega⟩).1)
        (idB ^^^ eB (pairIdx ⟨j.val / 2, by omega⟩).2, eB (pairIdx ⟨j.val / 2, by omega⟩).2)) := by
  decide +kernel

theorem rootOp_E27 {j : ℕ} (hj : j < 72) : e6Data.rootOp k ((Tag.rootCertificate .E6).root j) = E27 k j :=
  MinData.rootOp_root (by rw [roots_length]; exact hj)

section Main

variable [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

include hθ in
/-- **`gens_pr`**: the packed `F₄` code `genCode[i]` represents the matrix of the `i`-th generator. -/
theorem gens_pr (hFr : ∀ c, θ c = c ^ 2) (ω : k) (hω : ω ^ 2 + ω + 1 = 0) (i : Fin 24) :
    PRM ω (genCode.getD i.1 (0, 0))
      ((((gens hθ ω i : fixedGroup k θ) : e6Data_valid.minGroup k) :
        (Module.End k (Fin e6Data.d →₀ k))ˣ) : Module.End k (Fin e6Data.d →₀ k)) := by
  have h2 := char_two_of_frob hFr
  have hωω : ω * ω = ω + 1 := by linear_combination hω - (ω + 1) * h2
  refine Fin.addCases (m := 12) (n := 12) (fun i => ?_) (fun j => ?_) (show Fin (12 + 12) from i)
  · have hj : fixIdx i < 72 := by
      have := fixL_lt _ (fixIdx_mem i); rwa [roots_length] at this
    have e := gens_fix_val hθ ω i
    have hc : genCode.getD (Fin.castAdd 12 i).val (0, 0) = (idB ^^^ eB (fixIdx i), 0) :=
      genCode_fix i
    rw [hc, e]
    have e2 : e6Data.rootOp k (rv (fixIdx i)) = e6Data.E k (fixIdx i) := rootOp_E27 hj
    rw [e2]
    exact PRM_xu1 h2 hj
  · have hi6 : j.val / 2 < 6 := by omega
    set pi : Fin 6 := ⟨j.val / 2, hi6⟩ with hpi
    have hpm := pairIdx_mem pi
    have hj1 : (pairIdx pi).1 < 72 := by
      have := (pairL_lt _ hpm).1; rwa [roots_length] at this
    have hj2 : (pairIdx pi).2 < 72 := by
      have := (pairL_lt _ hpm).2; rwa [roots_length] at this
    have hcode : genCode.getD (Fin.natAdd 12 j).val (0, 0) = genCode.getD (12 + j.val) (0, 0) := rfl
    rw [hcode, genCode_pair j, gens_natAdd]
    have hv := gPair_val hθ pi
    have hs : ((twistSign (rv (pairIdx pi).1) : ℤ) : k) = 1 := twistSign_cast_one h2 _
    have eE1 : e6Data.rootOp k (rv (pairIdx pi).1) = e6Data.E k (pairIdx pi).1 := rootOp_E27 hj1
    have eE2 : e6Data.rootOp k (rv (pairIdx pi).2) = e6Data.E k (pairIdx pi).2 := rootOp_E27 hj2
    by_cases hpar : j.val % 2 = 0
    · rw [if_pos hpar]
      simp only [hpar, if_true]
      rw [hv, hs, eE1, eE2, map_one, one_mul]
      exact PRM_mul h2 hωω (PRM_xu1 h2 hj1) (PRM_xu1 h2 hj2)
    · rw [if_neg hpar]
      simp only [hpar, if_false]
      have hθω : θ ω = ω + 1 := by rw [hFr ω, sq]; exact hωω
      rw [hv, hs, eE1, eE2, hθω, one_mul]
      exact PRM_mul h2 hωω (PRM_xuw h2 hj1) (PRM_xuw2 h2 hj2)

end Main

end CFSG.LeanEval.Ore.TwistedE6Core
