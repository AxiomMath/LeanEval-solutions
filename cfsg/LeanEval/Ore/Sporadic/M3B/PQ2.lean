module

public import LeanEval.Ore.Sporadic.M3B.PQ0
public import LeanEval.Ore.Sporadic.M3B.PTheta
public import LeanEval.Ore.Sporadic.M3B.PFix

/-!
# M3B P13: the action of an element `h ∈ Hmat` on the coordinates `vv k` from kd identities

If `h r_j h⁻¹ = (∏_{k ∈ ks M j} r_k) x^ε` for all `j < 24`, then `U_h (vv j) = ∑_k M_kj vv k`.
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

/-- indices `k` with `r_k` in the image of `r_j` -/
@[expose] def ksOf (M : List (List Bool)) (j : ℕ) : List ℕ :=
  (List.range 24).filter fun k => (M.getD j []).getD k false

theorem sum_filter_range (pb : ℕ → Bool) (f : ℕ → L2) (n : ℕ) :
    (((List.range n).filter pb).map f).sum = ∑ i ∈ Finset.range n, if pb i = true then f i else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    by_cases h : pb n = true <;> simp [h]

theorem sum_ksOf (M : List (List Bool)) (j : Fin 24) :
    ((ksOf M j).map vv).sum = ∑ k : Fin 24, Mmat M k j • vv k := by
  unfold ksOf
  rw [sum_filter_range (fun k => (M.getD j []).getD k false) vv 24]
  rw [← Fin.sum_univ_eq_sum_range (fun k => if (M.getD j []).getD k false = true then vv k else 0) 24]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold Mmat
  split_ifs <;> simp_all

theorem actWord_mem (M : List (List Bool)) (eps : List Bool) (j : ℕ) :
    gw (actWord M eps j) ∈ QmatG := by
  unfold actWord
  rw [gw_append]
  refine QmatG.mul_mem ?_ (gw_flatMap_mem _)
  split_ifs
  · exact gw_xN_mem
  · rw [gw_nil]; exact QmatG.one_mem

theorem psiM_actWord (M : List (List Bool)) (eps : List Bool) (j : Fin 24) :
    Multiplicative.toAdd (psiM ⟨gw (actWord M eps j), actWord_mem M eps j⟩) =
      ∑ k : Fin 24, Mmat M k j • vv k := by
  rw [← sum_ksOf, ← psiM_lE]
  by_cases h : eps.getD j false = true
  · have e : (⟨gw (actWord M eps j), actWord_mem M eps j⟩ : QmatG) =
        ⟨gw xN, gw_xN_mem⟩ * lE (ksOf M j) := by
      apply Subtype.ext
      show gw (actWord M eps j) = gw xN * gw ((ksOf M j).flatMap rLet)
      unfold actWord
      rw [gw_append, if_pos h]
      rfl
    rw [e, map_mul, toAdd_mul, psiM_xN]
    simp
  · have e : (⟨gw (actWord M eps j), actWord_mem M eps j⟩ : QmatG) = lE (ksOf M j) := by
      apply Subtype.ext
      show gw (actWord M eps j) = gw ((ksOf M j).flatMap rLet)
      unfold actWord
      rw [gw_append, if_neg h, gw_nil, one_mul]
      rfl
    rw [e]

/-- **action of `h`** on the coordinates of the letters -/
theorem Uh_vv (M : List (List Bool)) (eps : List Bool) (h : HmatG)
    (hk : ∀ j < 24, (h : Gmat) * gw (rLet j) = gw (actWord M eps j) * (h : Gmat)) (j : Fin 24) :
    Uh h (vv j) = ∑ k : Fin 24, Mmat M k j • vv k := by
  have hj := hk j j.2
  have he : (h : Gmat) * (rE j : Gmat) * (h : Gmat)⁻¹ ∈ QmatG := by
    have : (h : Gmat) * (rE j : Gmat) * (h : Gmat)⁻¹ = gw (actWord M eps j) := by
      show (h : Gmat) * gw (rLet j) * (h : Gmat)⁻¹ = _
      rw [hj, mul_assoc, mul_inv_cancel, mul_one]
    rw [this]; exact actWord_mem M eps j
  rw [vv, ← Uh_action h (rE j) he, ← psiM_actWord M eps j]
  congr 2
  apply Subtype.ext
  show (h : Gmat) * gw (rLet j) * (h : Gmat)⁻¹ = gw (actWord M eps j)
  rw [hj, mul_assoc, mul_inv_cancel, mul_one]

end CFSG.LeanEval.Ore.M3B
