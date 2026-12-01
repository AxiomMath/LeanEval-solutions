module

public import LeanEval.Ore.Sporadic.M3B.PLetters
public import LeanEval.Ore.Sporadic.M3B.Conj
public import LeanEval.Ore.Sporadic.MHmat.MEval

/-!
# M3B P13: the letters `r_k` as elements of `QmatG` and their `L2`-coordinates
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

theorem gw_rho_mem (q : Bool × ℕ × ℕ) : gw [Native.Gen.rho q] ∈ QmatG := by
  refine Subgroup.mem_subgroupOf.2 ?_
  show wordLin [Native.Gen.rho q] ∈ Qmat
  rw [wordLin_cons, wordLin_nil, one_mul, Native.Gen.toLin_rho]
  exact mem_rhoQ.2 ⟨_, rfl⟩

theorem rLet_eq (k : ℕ) : ∃ q, rLet k = [Native.Gen.rho q] := by
  unfold rLet
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem gw_rLet_mem (k : ℕ) : gw (rLet k) ∈ QmatG := by
  obtain ⟨q, hq⟩ := rLet_eq k
  exact (congrArg (fun l => gw l ∈ QmatG) hq).mpr (gw_rho_mem q)

/-- the letter `r_k` as an element of `QmatG` -/
@[expose] noncomputable def rE (k : ℕ) : QmatG := ⟨gw (rLet k), gw_rLet_mem k⟩

/-- its coordinates in `L2` -/
@[expose] noncomputable def vv (k : ℕ) : L2 := Multiplicative.toAdd (psiM (rE k))

theorem gw_xN_mem : gw xN ∈ QmatG := by
  rw [xN, gw_xN]; exact xGmat_mem

theorem gw_flatMap_mem (ks : List ℕ) : gw (ks.flatMap rLet) ∈ QmatG := by
  induction ks with
  | nil => simpa [gw_nil] using QmatG.one_mem
  | cons k ks ih =>
    rw [List.flatMap_cons, gw_append]
    exact QmatG.mul_mem ih (gw_rLet_mem k)

/-- the product of letters `r_{k₁} r_{k₂} …` (in word order) -/
@[expose] noncomputable def lE (ks : List ℕ) : QmatG := ⟨gw (ks.flatMap rLet), gw_flatMap_mem ks⟩

theorem lE_nil : lE [] = 1 := Subtype.ext (by simp [lE, gw_nil])

theorem lE_cons (k : ℕ) (ks : List ℕ) : lE (k :: ks) = lE ks * rE k :=
  Subtype.ext (by
    show gw ((k :: ks).flatMap rLet) = gw (ks.flatMap rLet) * gw (rLet k)
    rw [List.flatMap_cons, gw_append])

theorem psiM_lE (ks : List ℕ) : Multiplicative.toAdd (psiM (lE ks)) = (ks.map vv).sum := by
  induction ks with
  | nil => rw [lE_nil, map_one]; rfl
  | cons k ks ih =>
    rw [lE_cons, map_mul, toAdd_mul, ih, List.map_cons, List.sum_cons, add_comm]
    rfl

theorem psiM_xN : psiM ⟨gw xN, gw_xN_mem⟩ = 1 := by
  rw [psiM_eq_one]
  right
  show gw xN = xGmat
  rw [xN, gw_xN]

end CFSG.LeanEval.Ore.M3B
