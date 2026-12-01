module

public import LeanEval.Ore.Sporadic.ThD.Assemble
public import LeanEval.Ore.Sporadic.ThD.Comm20
public import LeanEval.Ore.Sporadic.ThM.Inv12
public import LeanEval.Ore.Sporadic.Th.Comm28a
public import LeanEval.Ore.Sporadic.ThD.CommCls
public import LeanEval.Ore.Sporadic.ThD.NonConj
public import LeanEval.Ore.Sporadic.ThD.Conc

/-!
# Th, Ore: commutator witnesses for the representatives (SORRIED inputs)

`comm_<class> : reps i ∈ commutatorSet ThG`.  The classes of odd order with a unique `(order, |C|)`
signature need no witness: see `comm_odd_unique` in `Cover.lean`; `2a`, `10a`, `14a` are squares of the real classes `4a`, `20a`, `28a`, see `comm_sq_real`; `31a`, `31b` by `comm_31`, `39a`, `39b` by `comm_order39` (they are not listed here).  The others need
explicit witnesses `[x, y]` for concrete representatives, or one of the criteria of `Criteria.lean`
(`mem_commutatorSet_of_conj_zpow`, `sq_mem_commutatorSet_of_conj_inv`) with explicit conjugators.
-/

public section

namespace CFSG.LeanEval.Ore.ThD

open CFSG.Sporadic.Th
open scoped commutatorElement
/-! ### inputs for the inverse pairs
`reps b` is a power of `reps a` in these pairs (the assembly may define it so: `reps 19 := (reps 18)⁻¹`,
`reps 37 := (reps 36)⁻¹`, `reps 25 := (reps 24)^11`, `reps 40 := (reps 39)^11`; as for `31b`); then these are trivial. -/

theorem inv_12 : IsConj (reps 19) (reps 18)⁻¹ := by
  rw [reps_eq_reps0 19 (by decide) (by decide), reps_eq_reps0 18 (by decide) (by decide),
    reps0_of_concEl (r := CFSG.LeanEval.Ore.ThM.r_c12b) rfl,
    reps0_of_concEl (r := CFSG.LeanEval.Ore.ThM.r_c12a) rfl, CFSG.LeanEval.Ore.ThM.r_c12b_eq_inv]

open CFSG.Blueprint.NativeSporadic CFSG.Sporadic.Th in
theorem inv_27 : IsConj (reps 37) (reps 36)⁻¹ := by
  have h36 : reps 36 = thEquivJ.symm Th3B.rep27b := by
    rw [reps_eq_reps0 36 (by decide) (by decide)]; exact reps0_of_concEl rfl
  have h37 : reps 37 = (thEquivJ.symm Th3B.rep27b)⁻¹ := by
    rw [reps_eq_reps0 37 (by decide) (by decide)]; exact reps0_of_concEl rfl
  rw [h36, h37]

theorem pow11_15 : IsConj (reps 25) (reps 24 ^ 11) := by
  rw [reps_eq_reps0 24 (by decide) (by decide), reps_eq_reps0 25 (by decide) (by decide),
    reps0_of_concEl (i := 24) (r := CFSG.Sporadic.Th.thEquivJ.symm r15J) rfl, reps0_of_concEl (i := 25) (r := CFSG.Sporadic.Th.thEquivJ.symm s15J) rfl,
    s15_thG] <;> exact IsConj.refl _

theorem pow11_30 : IsConj (reps 40) (reps 39 ^ 11) := by
  rw [reps_eq_reps0 39 (by decide) (by decide), reps_eq_reps0 40 (by decide) (by decide),
    reps0_of_concEl (i := 39) (r := CFSG.Sporadic.Th.thEquivJ.symm r30J) rfl, reps0_of_concEl (i := 40) (r := CFSG.Sporadic.Th.thEquivJ.symm s30J) rfl,
    s30_thG] <;> exact IsConj.refl _

theorem nr_12 : NonReal 18 ∧ NonReal 19 := nonreal_pair_inv inv_12 nc_12a_12b
theorem nr_27 : NonReal 36 ∧ NonReal 37 := nonreal_pair_inv inv_27 nc_27b_27c
theorem nr_15 : NonReal 24 ∧ NonReal 25 := nonreal_pair_15 pow11_15 nc_15a_15b
theorem nr_30 : NonReal 39 ∧ NonReal 40 := nonreal_pair_30 pow11_30 nc_30a_30b

/-- class `4a` -/
theorem comm_4a : reps 5 ∈ commutatorSet ThG := commw_4a

open CFSG.Blueprint.NativeSporadic CFSG.Sporadic.Th CFSG.Sporadic.Th.Kernel in
/-- a commutator witness in `J` for the transported element gives one for the concrete rep -/
theorem comm_of_conc {i : Fin 48} (h1 : i ≠ 42) (h2 : i ≠ 47) {r : ThG} (hr : concEl i = some r)
    {g A B : J} (hg : r = thEquivJ.symm g) (h : A * B * A⁻¹ * B⁻¹ = g) :
    reps i ∈ commutatorSet ThG := by
  rw [reps_eq_reps0 i h1 h2, reps0_of_concEl hr, hg]
  exact ⟨thEquivJ.symm A, thEquivJ.symm B, by
    rw [← map_commutatorElement]
    exact congrArg thEquivJ.symm h⟩

/-- class `4b` -/
theorem comm_4b : reps 6 ∈ commutatorSet ThG := by
  obtain ⟨A, B, -, -, h⟩ := CFSG.LeanEval.Ore.ThM.comm_c4b
  exact comm_of_conc (by decide) (by decide) (r := CFSG.LeanEval.Ore.ThM.r_c4b) rfl rfl h

/-- class `6a` -/
theorem comm_6a : reps 8 ∈ commutatorSet ThG := by
  obtain ⟨A, B, -, -, h⟩ := CFSG.LeanEval.Ore.ThM.comm_c6aK
  exact comm_of_conc (by decide) (by decide) (r := CFSG.LeanEval.Ore.ThM.r_c6aK) rfl rfl h

/-- class `6b` -/
theorem comm_6b : reps 9 ∈ commutatorSet ThG := by
  obtain ⟨A, B, -, -, h⟩ := CFSG.LeanEval.Ore.ThM.comm_c6b
  exact comm_of_conc (by decide) (by decide) (r := CFSG.LeanEval.Ore.ThM.r_c6b) rfl rfl h

/-- class `6c` -/
theorem comm_6c : reps 10 ∈ commutatorSet ThG := by
  obtain ⟨A, B, -, -, h⟩ := CFSG.LeanEval.Ore.ThM.comm_c6c
  exact comm_of_conc (by decide) (by decide) (r := CFSG.LeanEval.Ore.ThM.r_c6c) rfl rfl h

/-- class `8a` -/
theorem comm_8a : reps 12 ∈ commutatorSet ThG := by
  exact commw_8a

/-- class `8b` -/
theorem comm_8b : reps 13 ∈ commutatorSet ThG := by
  exact commw_8b

/-- class `12a` -/
theorem comm_12a : reps 18 ∈ commutatorSet ThG := by
  exact commw_12a nr_12.1 nr_12.2

/-- class `12b` -/
theorem comm_12b : reps 19 ∈ commutatorSet ThG := by
  exact commw_12b nr_12.1 nr_12.2

/-- class `12c` -/
theorem comm_12c : reps 20 ∈ commutatorSet ThG := by
  exact commw_12c

/-- class `12d` -/
theorem comm_12d : reps 21 ∈ commutatorSet ThG := by
  exact commw_12d

/-- class `15a` -/
theorem comm_15a : reps 24 ∈ commutatorSet ThG := by
  exact commw_15a nr_15.1 nr_15.2

/-- class `15b` -/
theorem comm_15b : reps 25 ∈ commutatorSet ThG := by
  exact commw_15b nr_15.1 nr_15.2

/-- class `18a` -/
theorem comm_18a : reps 26 ∈ commutatorSet ThG := by
  rw [reps_eq_reps0 26 (by decide) (by decide), reps0_of_concEl rfl]
  exact comm_c18a_G

/-- class `18b` -/
theorem comm_18b : reps 27 ∈ commutatorSet ThG := by
  rw [reps_eq_reps0 27 (by decide) (by decide), reps0_of_concEl rfl]
  exact comm_c18b_G

/-- class `20a` -/
theorem comm_20a : reps 29 ∈ commutatorSet ThG := comm_20a_aux

/-- class `24a` -/
theorem comm_24a : reps 31 ∈ commutatorSet ThG := by
  rw [reps_eq_reps0 31 (by decide) (by decide), reps0_of_concEl (r := CFSG.LeanEval.Ore.ThM.r_r24a) rfl]
  exact CFSG.LeanEval.Ore.ThM.commG_24a

/-- class `24b` -/
theorem comm_24b : reps 32 ∈ commutatorSet ThG := by
  rw [reps_eq_reps0 32 (by decide) (by decide), reps0_of_concEl (r := CFSG.LeanEval.Ore.ThM.r_r24b) rfl]
  exact CFSG.LeanEval.Ore.ThM.commG_24b

/-- class `24c` -/
theorem comm_24c : reps 33 ∈ commutatorSet ThG := by
  rw [reps_eq_reps0 33 (by decide) (by decide), reps0_of_concEl (r := CFSG.LeanEval.Ore.ThM.r_r24c) rfl]
  exact CFSG.LeanEval.Ore.ThM.commG_24c

/-- class `24d` -/
theorem comm_24d : reps 34 ∈ commutatorSet ThG := by
  rw [reps_eq_reps0 34 (by decide) (by decide), reps0_of_concEl (r := CFSG.LeanEval.Ore.ThM.r_r24d) rfl]
  exact CFSG.LeanEval.Ore.ThM.commG_24d

/-- class `27a` -/
theorem comm_27a : reps 35 ∈ commutatorSet ThG := by
  exact commw_27a nr_27.1 nr_27.2

/-- class `27b` -/
theorem comm_27b : reps 36 ∈ commutatorSet ThG := by
  exact commw_27b nr_27.1 nr_27.2

/-- class `27c` -/
theorem comm_27c : reps 37 ∈ commutatorSet ThG := by
  exact commw_27c nr_27.1 nr_27.2

/-- class `28a` -/
theorem comm_28a : reps 38 ∈ commutatorSet ThG := by
  have hc : concEl 38 = some (thEquivJ.symm (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThList.el7 645)) :=
    rfl
  have h0 : reps 38 = reps0 38 := reps_of_ne (by decide) (by decide)
  rw [h0, reps0_of_concEl hc]
  refine ⟨thEquivJ.symm CFSG.LeanEval.Ore.Th7.uJ,
    thEquivJ.symm (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThList.el7 3), ?_⟩
  rw [← map_commutatorElement, CFSG.LeanEval.Ore.Th7.comm_el7_645]

/-- class `30a` -/
theorem comm_30a : reps 39 ∈ commutatorSet ThG := by
  exact commw_30a nr_30.1 nr_30.2

/-- class `30b` -/
theorem comm_30b : reps 40 ∈ commutatorSet ThG := by
  exact commw_30b nr_30.1 nr_30.2

/-- class `36a` -/
theorem comm_36a : reps 43 ∈ commutatorSet ThG := by
  rw [reps_eq_reps0 43 (by decide) (by decide), reps0_of_concEl rfl]
  exact comm_c36a_G

/-- class `36b` -/
theorem comm_36b : reps 44 ∈ commutatorSet ThG := by
  rw [reps_eq_reps0 44 (by decide) (by decide), reps0_of_concEl rfl]
  exact comm_c36b_G

/-- class `36c` -/
theorem comm_36c : reps 45 ∈ commutatorSet ThG := by
  rw [reps_eq_reps0 45 (by decide) (by decide), reps0_of_concEl rfl]
  exact comm_c36c_G

end CFSG.LeanEval.Ore.ThD
