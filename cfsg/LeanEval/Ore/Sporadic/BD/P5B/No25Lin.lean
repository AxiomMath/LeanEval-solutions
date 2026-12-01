module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import LeanEval.Ore.Sporadic.MLoc.C5B.J.Mod7Lin

/-!
# Linear algebra over `𝔽₅` for `gamma_no_V4_avoiding_neg`

* `rank_le_three_of_idem`: a nilpotent `6 × 6` matrix commuting with a family of `4` orthogonal idempotents,
  at least `3` of them nonzero, has rank `≤ 3` (it kills a nonzero vector in each nonzero summand).
* `four_le_rank_of_indep`: four independent columns give rank `≥ 4`.
* `rank_conj`: the rank is invariant under conjugation.
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

/-- `6 × 6` matrices over `𝔽₅` -/
abbrev M6 : Type := Matrix (Fin 6) (Fin 6) (ZMod 5)

/-- a nonzero idempotent commuting with a nilpotent `N` has a nonzero vector in its image killed by `N` -/
theorem exists_ker_vec {N E : M6} {m : ℕ} (hN : N ^ m = 0) (hc : N * E = E * N) (hE : E * E = E)
    (hne : E ≠ 0) : ∃ v : Fin 6 → ZMod 5, v ≠ 0 ∧ N.mulVec v = 0 ∧ E.mulVec v = v := by
  have hu : ∃ u, E.mulVec u ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    ext i j
    have := congrFun (h (Pi.single j 1)) i
    simpa [Matrix.mulVec_single_one] using this
  obtain ⟨u, hu⟩ := hu
  set w := E.mulVec u with hw
  have hEw : E.mulVec w = w := by
    rw [hw, Matrix.mulVec_mulVec, hE]
  have hex : ∃ k, (N ^ k).mulVec w = 0 := ⟨m, by rw [hN]; simp⟩
  classical
  let k := Nat.find hex
  have hk : (N ^ k).mulVec w = 0 := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0] at hk
    simp at hk
    exact hu hk
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hjn : (N ^ j).mulVec w ≠ 0 := by
    have := Nat.find_min hex (show j < k by omega)
    exact this
  refine ⟨(N ^ j).mulVec w, hjn, ?_, ?_⟩
  · rw [Matrix.mulVec_mulVec, ← pow_succ']
    have : j + 1 = k := hj.symm
    rw [this]; exact hk
  · have hcj : (N ^ j) * E = E * (N ^ j) := (Commute.pow_left (show Commute N E from hc) j).eq
    rw [Matrix.mulVec_mulVec, ← hcj, ← Matrix.mulVec_mulVec, hEw]

theorem rank_le_three_of_idem {N : M6} {m : ℕ} (hN : N ^ m = 0) (E : Fin 4 → M6)
    (hc : ∀ a, N * E a = E a * N) (hid : ∀ a b, E a * E b = if a = b then E a else 0)
    (hnz : 3 ≤ (Finset.univ.filter fun a => E a ≠ 0).card) : N.rank ≤ 3 := by
  classical
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  set S : Finset (Fin 4) := Finset.univ.filter fun a => E a ≠ 0 with hS
  have hv : ∀ a : S, ∃ v : Fin 6 → ZMod 5, v ≠ 0 ∧ N.mulVec v = 0 ∧ (E a.1).mulVec v = v := by
    intro a
    have ha : E a.1 ≠ 0 := (Finset.mem_filter.1 a.2).2
    exact exists_ker_vec hN (hc a.1) (by simpa using hid a.1 a.1) ha
  choose v hv0 hvN hvE using hv
  have hind : LinearIndependent (ZMod 5) v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg b
    have h1 := congrArg (fun x => (E b.1).mulVec x) hg
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_zero] at h1
    have h2 : ∀ a : S, g a • (E b.1).mulVec (v a) = if a = b then g b • v b else 0 := by
      intro a
      have : (E b.1).mulVec (v a) = if a = b then v b else 0 := by
        have e : (E b.1).mulVec (v a) = (E b.1).mulVec ((E a.1).mulVec (v a)) := by rw [hvE a]
        rw [e, Matrix.mulVec_mulVec, hid b.1 a.1]
        by_cases hab : a = b
        · subst hab; simp [hvE]
        · have : ¬ b.1 = a.1 := fun h => hab (Subtype.ext h.symm)
          simp [this, hab]
      by_cases hab : a = b
      · subst hab; rw [this]; simp
      · rw [this]; simp [hab]
    simp only [h2] at h1
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
    rcases smul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd h (hv0 b)
  have hspan : Submodule.span (ZMod 5) (Set.range v) ≤ LinearMap.ker N.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact hvN a
  have h1 : S.card ≤ Module.finrank (ZMod 5) (LinearMap.ker N.mulVecLin) := by
    have := Submodule.finrank_mono hspan
    rw [finrank_span_eq_card hind] at this
    simpa using this
  have h2 := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
  simp only [Module.finrank_fin_fun] at h2
  unfold Matrix.rank
  omega

/-- four independent columns give rank `≥ 4` -/
theorem four_le_rank_of_indep (N : M6) (c : Fin 4 → Fin 6)
    (h : ∀ g : Fin 4 → ZMod 5, (∑ k, g k • N.col (c k)) = 0 → ∀ k, g k = 0) : 4 ≤ N.rank := by
  classical
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hind : LinearIndependent (ZMod 5) (fun k => N.col (c k)) := by
    rw [Fintype.linearIndependent_iff]
    exact h
  have hspan : Submodule.span (ZMod 5) (Set.range fun k => N.col (c k)) ≤ LinearMap.range N.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine ⟨Pi.single (c k) 1, ?_⟩
    simp [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  have := Submodule.finrank_mono hspan
  rw [finrank_span_eq_card hind] at this
  unfold Matrix.rank
  simpa using this

theorem rank_conj (N U U' : M6) (h : U' * U = 1) : (U' * N * U).rank = N.rank := by
  have h' : U * U' = 1 := mul_eq_one_comm.1 h
  have hU : IsUnit U.det := by
    have := congrArg Matrix.det h'
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact IsUnit.of_mul_eq_one _ this
  have hU' : IsUnit U'.det := by
    have := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact IsUnit.of_mul_eq_one _ this
  rw [Matrix.rank_mul_eq_left_of_isUnit_det U _ hU, Matrix.rank_mul_eq_right_of_isUnit_det U' _ hU']

end CFSG.LeanEval.Ore.M.C5B
