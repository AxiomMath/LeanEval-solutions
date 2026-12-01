module

public import LeanEval.Ore.Sporadic.M3B.PQ0
public import LeanEval.Ore.Sporadic.M3B.PBasis
public import LeanEval.Ore.Sporadic.M3B.IdQg.Main

/-!
# M3B P13: the Gram matrix of the coordinates `vv k` is `omegaMat` (from the 276 kd commutator identities)
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

-- kernel-checked certificate check by `decide`/`simp` over large literal matrix data; default budget too small.
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M3B

open CFSG.Monster CFSG.Monster.Generated CFSG.Monster.Visible CFSG.Blueprint CFSG.Monster.Existence
  CFSG.Monster.Spin CFSG.Monster.SpinLattice CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Monster.AxisCount
  CFSG.Monster.Existence.Co1Bridge CFSG.LeanEval.Ore.M CFSG.YGroups.Y443
  CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.Applications.LeanEval.Ore.Sporadic.M3B

theorem gramIdx_mem (i j : ℕ) (hi : i < 24) (hj : j < 24) (hij : i < j) : (i, j) ∈ gramIdx := by
  simp only [gramIdx, List.mem_flatMap, List.mem_filterMap, List.mem_range]
  exact ⟨i, hi, j, hj, by simp [hij]⟩

theorem gram_words (i j : ℕ) (hi : i < 24) (hj : j < 24) (hij : i < j) :
    wordLin (gramPair i j).1 = wordLin (gramPair i j).2 := by
  have hm := gramIdx_mem i j hi hj hij
  obtain ⟨t, ht, hget⟩ := List.getElem_of_mem hm
  have hlen : gramIdx.length = 276 := by decide +kernel
  have ht' : t < 276 := hlen ▸ ht
  have h1 := IdQg.conjQg_all t ht'
  have e : gramPairs.getD t ([], []) = gramPair i j := by
    have : gramPairs.getD t ([], []) = gramPair (gramIdx.getD t (0, 0)).1 (gramIdx.getD t (0, 0)).2 := by
      simp only [gramPairs, List.getD_eq_getElem?_getD, List.getElem?_map]
      rw [List.getElem?_eq_getElem ht]
      simp [List.getElem?_eq_getElem ht]
    rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, hget]
    rfl
  rwa [e] at h1

theorem zbE_central (c : Bool) (e : QmatG) : zbE c * e = e * zbE c := by
  cases c
  · simp [zbE]
  · apply Subtype.ext
    exact xGmat_comm e.2

theorem zbE_inj {c c' : Bool} (h : zbE c' = zbE c) : c' = c := by
  cases c <;> cases c'
  · rfl
  · exfalso
    have : (⟨xGmat, xGmat_mem⟩ : QmatG) = 1 := h
    exact xGmat_ne_one (congrArg Subtype.val this)
  · exfalso
    have : (1 : QmatG) = ⟨xGmat, xGmat_mem⟩ := h
    exact xGmat_ne_one (congrArg Subtype.val this).symm
  · rfl

theorem zbE_sq (c : Bool) : zbE c * zbE c = 1 := by
  cases c
  · simp [zbE]
  · apply Subtype.ext
    exact xGmat_mul_self

theorem gram_lt (i j : Fin 24) (hij : i < j) :
    QuadraticMap.polarBilin qL (vv i) (vv j) = omegaMat i j := by
  have hw := gram_words i j i.2 j.2 hij
  -- the group relation
  have hrel : rE j * rE i = zbE (omegaB i j) * (rE i * rE j) := by
    apply Subtype.ext
    have h' : gw ((gramPair i j).1) = gw ((gramPair i j).2) := Subtype.ext hw
    simp only [gramPair] at h'
    show gw (rLet j) * gw (rLet i) = ((zbE (omegaB i j) : QmatG) : Gmat) * (gw (rLet i) * gw (rLet j))
    rw [gw_append, gw_append, gw_append] at h'
    rw [coe_zbE]
    unfold zb
    split_ifs with hx
    · rw [hx] at h'; simp only [if_true] at h'
      have hxN : gw xN = xGmat := gw_xN
      rw [h', hxN]
    · have hf : omegaB i j = false := by simpa using hx
      rw [hf] at h'; simp only [Bool.false_eq_true, if_false] at h'
      rw [h', gw_nil]
  -- the polar value
  obtain ⟨b, hb⟩ : ∃ b, b = QuadraticMap.polarBilin qL (vv i) (vv j) := ⟨_, rfl⟩
  have hb2 : b = 0 ∨ b = 1 := by
    have key : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    exact key b
  obtain ⟨c', hc'⟩ : ∃ c' : Bool, b = if c' then 1 else 0 := by
    rcases hb2 with h | h
    · exact ⟨false, by simp [h]⟩
    · exact ⟨true, by simp [h]⟩
  have hcomm := comm_QmatG (rE i) (rE j) c' (by
    rw [vv, vv, toAdd_psiM, toAdd_psiM] at hb
    rw [← hb]; exact hc')
  have e1 : rE i * rE j = zbE (omegaB i j) * (rE i * rE j) * zbE c' := by
    calc rE i * rE j = (rE j * rE i) * zbE c' := hcomm
      _ = _ := by rw [hrel]
  have e2 : zbE (omegaB i j) * zbE c' = 1 := by
    have : rE i * rE j = (zbE (omegaB i j) * zbE c') * (rE i * rE j) := by
      calc rE i * rE j = zbE (omegaB i j) * (rE i * rE j) * zbE c' := e1
        _ = zbE (omegaB i j) * (zbE c' * (rE i * rE j)) := by rw [mul_assoc, ← zbE_central]
        _ = _ := by rw [mul_assoc]
    exact (mul_eq_right.1 this.symm)
  have e3 : zbE c' = zbE (omegaB i j) := by
    have := congrArg (fun y => zbE (omegaB i j) * y) e2
    simp only [mul_one] at this
    calc zbE c' = (zbE (omegaB i j) * zbE (omegaB i j)) * zbE c' := by rw [zbE_sq, one_mul]
      _ = zbE (omegaB i j) * (zbE (omegaB i j) * zbE c') := by rw [mul_assoc]
      _ = zbE (omegaB i j) := by rw [e2, mul_one]
  have e4 := zbE_inj e3
  rw [← hb, hc', e4]
  unfold omegaMat
  split_ifs <;> rfl

end CFSG.LeanEval.Ore.M3B
