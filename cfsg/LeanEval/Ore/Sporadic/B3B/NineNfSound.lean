module

public import LeanEval.Ore.Sporadic.B3B.NineNfDg

/-!
# 9-layer: soundness of a normal-form record
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix

theorem getD_zero_of_all {row : List Nat} (h : ∀ a ∈ row, a = 0) (j : Nat) : row.getD j 0 = 0 := by
  by_cases hj : j < row.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact h _ (List.getElem_mem hj)
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : row.length ≤ j)]

theorem nfOk_sound {s B : S} {sD BD : Dg} (hs : RepS sD s) (hB : RepS BD B) {c : NFB}
    (h : nfOk sD BD c = true) :
    ∀ u : V, act B u = u → u + act s u + act s (act s u) = 0 →
      ∃ x : V, act B x = x ∧ GoodP Wset ⟨u + x - act s x, s⟩ ⟨u + x - act s x, s * B⟩ := by
  intro u hBu hNu
  unfold nfOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hL1, hL2⟩, hPD⟩, hFD⟩, hd8⟩, hcomp⟩, hzero⟩, hkeys⟩, hents⟩, hreps⟩ := h
  -- the matrices
  have hB1 := dgAdd_sound hB.1 WF_idD2
  have hss := mulD_sound hs.1 hs.1
  have hN1 := dgAdd_sound (RepS_one.1) hs.1
  have hN2 := dgAdd_sound hN1.1 hss.1
  have hm1 := mulD_sound hL1 hB1.1
  have hm2 := mulD_sound hL2 hN2.1
  have hm3 := mulD_sound hPD hFD
  have hs1 := dgAdd_sound hm1.1 hm2.1
  have hs2 := dgAdd_sound hs1.1 hm3.1
  have hmat : toMat c.L1 * toMat (dgAdd BD idD2) + toMat c.L2 * toMat (dgAdd (dgAdd idD sD) (mulD sD (packRows sD))) +
      toMat c.PD * toMat c.FD = 1 := by
    have := congrArg toMat hcomp
    rw [hs2.2, hs1.2, hm1.2, hm2.2, hm3.2] at this
    rw [this]; exact toMat_idD
  -- the vector identities
  have hBm : toMat (dgAdd BD idD2) *ᵥ u = 0 := by
    rw [hB1.2, toMat_idD2, hB.2, Matrix.add_mulVec]
    have : ((B : GL (Fin 8) (ZMod 3)) : Mat8) *ᵥ u = u := hBu
    rw [this, Matrix.neg_mulVec, Matrix.one_mulVec, add_neg_cancel]
  have hNm : toMat (dgAdd (dgAdd idD sD) (mulD sD (packRows sD))) *ᵥ u = 0 := by
    rw [hN2.2, hN1.2, hss.2, toMat_idD, hs.2, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec]
    have : u + act s u + act s (act s u) = 0 := hNu
    simpa [act] using this
  have hu : toMat c.PD *ᵥ (toMat c.FD *ᵥ u) = u := by
    have := congrArg (fun M => M *ᵥ u) hmat
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hBm, hNm, Matrix.mulVec_zero,
      zero_add] at this
    exact this
  -- the free coordinates
  set w : V := toMat c.FD *ᵥ u with hw
  have hwk : ∀ k : Fin 8, c.d ≤ (k : ℕ) → w k = 0 := by
    intro k hk
    have hrow : ∀ a ∈ (c.FD.getD k []), a = 0 := by
      have hmem : c.FD.getD k [] ∈ c.FD.drop c.d := by
        have hk8 : (k : ℕ) < c.FD.length := by simp [hFD.1]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk8, Option.getD_some]
        exact List.mem_iff_getElem.2 ⟨(k : ℕ) - c.d, by simp; omega, by simp [List.getElem_drop]; congr 1; omega⟩
      have := hzero _ hmem
      intro a ha
      simpa using this a ha
    rw [hw]
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro j _
    have : toMat c.FD k j = 0 := by
      simp only [toMat, Matrix.of_apply]
      rw [getD_zero_of_all hrow]; rfl
    rw [this, zero_mul]
  set wl : Vl := vecOfV w with hwl
  have hwlWF : WFv wl := WFv_vecOfV w
  have hwlk : ∀ k, c.d ≤ k → wl.getD k 0 = 0 := by
    intro k hk
    by_cases hk8 : k < 8
    · have h0 := hwk ⟨k, hk8⟩ hk
      have : wl.getD k 0 = (w ⟨k, hk8⟩).val := by
        rw [hwl, vecOfV]; exact vecF_getD _ ⟨k, hk8⟩
      rw [this, h0]; simp
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hwlWF.1]; omega : wl.length ≤ k)]
  set π : List Nat := wl.take c.d with hπ
  have hπlen : π.length = c.d := by simp [hπ, hwlWF.1]; omega
  have hπdig : ∀ a ∈ π, a < 3 := fun a ha => hwlWF.2 a (List.mem_of_mem_take ha)
  have hwlpad : wl = π ++ List.replicate (8 - c.d) 0 := by
    apply List.ext_getElem
    · simp [hπlen, hwlWF.1]; omega
    · intro i h1 h2
      by_cases hi : i < c.d
      · rw [List.getElem_append_left (by omega)]
        simp [hπ, List.getElem_take]
      · rw [List.getElem_append_right (by omega)]
        simp only [List.getElem_replicate]
        have := hwlk i (by omega)
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] using this
  have hπmem : π ∈ allDigits c.d := by
    have := mem_allDigits π hπdig
    rwa [hπlen] at this
  rw [← hkeys] at hπmem
  obtain ⟨e, he, hπe⟩ := List.mem_map.1 hπmem
  have hent := hents e he
  obtain ⟨⟨hx, hBx⟩, hrep⟩ := hent
  cases hr : c.reps[e.2.2]? with
  | none => simp [hr] at hrep
  | some rr =>
    simp only [hr, beq_iff_eq] at hrep
    have hrrmem : rr ∈ c.reps := List.mem_of_getElem? hr
    have hrr := hreps rr hrrmem
    have hgood := goodC_sound hs hB hrr.1 hrr.2
    -- identify the vector
    have hpadWF : WFv (e.1 ++ List.replicate (8 - c.d) 0) := by
      rw [hπe, ← hwlpad]; exact hwlWF
    have hU := mv_sound hPD hpadWF
    have hUeq : toVec (mv c.PD (e.1 ++ List.replicate (8 - c.d) 0)) = u := by
      rw [hU.2, hπe, ← hwlpad, hwl, toVec_vecOfV]; exact hu
    have hsx := mv_sound hs.1 hx
    have hadd := vadd_sound hU.1 hx
    have hsub := vsub_sound hadd.1 hsx.1
    refine ⟨toVec e.2.1, ?_, ?_⟩
    · rw [act_toVec hB hx, hBx]
    · have hvec : toVec rr.1 = u + toVec e.2.1 - act s (toVec e.2.1) := by
        rw [← hrep, hsub.2, hadd.2, hUeq, act_toVec hs hx]
      have := hgood
      unfold modOf at this
      rw [hvec] at this
      exact this

end CFSG.LeanEval.Ore.B3B
