module

public import LeanEval.Ore.Sporadic.ThD.C5Main
public import LeanEval.Ore.Sporadic.ThD.C15Alg
public import LeanEval.Ore.Sporadic.ThD.C30Alg
public import LeanEval.Ore.Sporadic.ThD.Bridge

/-!
# Th: representatives of `15a/15b` and `30a/30b`

`r15 = c5·u0`, `s15 = c5·u0⁻¹`, `r30 = c5·(u0·t)`, `s30 = c5·(u0·t)⁻¹` with `u0 = el5 1`, `t = el5 2996`
(see `C5Grp.lean`): orders 15, 15, 30, 30; centralisers of order `≤ 30`; `r` and `s` not conjugate;
`s = r ^ 11`.
-/

public section

namespace CFSG.LeanEval.Ore.ThD

open CertificateChecks.KernelThList CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThList
  CFSG.Sporadic.Th

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000

noncomputable def r15J : J := c5 * u0
noncomputable def s15J : J := c5 * u0⁻¹
noncomputable def r30J : J := c5 * (u0 * tI)
noncomputable def s30J : J := c5 * (u0 * tI)⁻¹

theorem u0_cube' : u0 ^ 3 = 1 := u0_cube

theorem r15_f : orderOf r15J = 15 ∧ r15J ^ 6 = c5 ∧ r15J ^ 10 = u0 :=
  r15_facts (c := c5) (u := u0) comm_c5_u0 c5_pow5 u0_cube c5_ne_one u0_ne_one

theorem s15_f : orderOf s15J = 15 ∧ s15J ^ 6 = c5 ∧ s15J ^ 10 = u0⁻¹ :=
  s15_facts (c := c5) (u := u0) comm_c5_u0 c5_pow5 u0_cube c5_ne_one u0_ne_one

theorem r30_f : orderOf r30J = 30 ∧ r30J ^ 6 = c5 ∧ r30J ^ 100 = u0 :=
  r30_facts (c := c5) (u := u0) (i := tI) comm_c5_u0 comm_c5_tI comm_u0_tI c5_pow5 u0_cube tI_sq
    c5_ne_one u0_ne_one tI_ne_one

theorem s30_f : orderOf s30J = 30 ∧ s30J ^ 6 = c5 ∧ s30J ^ 100 = u0⁻¹ :=
  s30_facts (c := c5) (u := u0) (i := tI) comm_c5_u0 comm_c5_tI comm_u0_tI c5_pow5 u0_cube tI_sq
    c5_ne_one u0_ne_one tI_ne_one

theorem card_r15 : Nat.card (Subgroup.centralizer ({r15J} : Set J)) ≤ 30 :=
  card_cent_le_of_pow r15_f.2.1 r15_f.2.2

theorem card_s15 : Nat.card (Subgroup.centralizer ({s15J} : Set J)) ≤ 30 :=
  card_cent_le_of_pow (b := 20) s15_f.2.1 (by
    rw [show 20 = 10 * 2 by norm_num, pow_mul, s15_f.2.2]; exact inv_sq_of_cube u0_cube)

theorem card_r30 : Nat.card (Subgroup.centralizer ({r30J} : Set J)) ≤ 30 :=
  card_cent_le_of_pow r30_f.2.1 r30_f.2.2

theorem card_s30 : Nat.card (Subgroup.centralizer ({s30J} : Set J)) ≤ 30 :=
  card_cent_le_of_pow (b := 200) s30_f.2.1 (by
    rw [show 200 = 100 * 2 by norm_num, pow_mul, s30_f.2.2]; exact inv_sq_of_cube u0_cube)

theorem nc_r15_s15 : ¬ IsConj r15J s15J :=
  not_isConj_of_pow r15_f.2.1 s15_f.2.1 r15_f.2.2 s15_f.2.2

theorem nc_r30_s30 : ¬ IsConj r30J s30J :=
  not_isConj_of_pow r30_f.2.1 s30_f.2.1 r30_f.2.2 s30_f.2.2

theorem s15_eq : s15J = r15J ^ 11 :=
  s15_eq_pow (c := c5) (u := u0) comm_c5_u0 c5_pow5 u0_cube

theorem s30_eq : s30J = r30J ^ 11 :=
  s30_eq_pow (c := c5) (u := u0) (i := tI) comm_c5_u0 comm_c5_tI comm_u0_tI c5_pow5 u0_cube tI_sq

/-! ## transport to `ThG` -/

theorem repSpec_r15 : RepSpec 24 (thEquivJ.symm r15J) := by
  refine RepSpec.of_none (by decide) ⟨?_, ?_⟩
  · have h1 := orderOf_thEquivJ (thEquivJ.symm r15J)
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [ord] using r15_f.1
  · have h1 := card_cent_thEquivJ (thEquivJ.symm r15J)
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [cc] using card_r15

theorem repSpec_s15 : RepSpec 25 (thEquivJ.symm s15J) := by
  refine RepSpec.of_none (by decide) ⟨?_, ?_⟩
  · have h1 := orderOf_thEquivJ (thEquivJ.symm s15J)
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [ord] using s15_f.1
  · have h1 := card_cent_thEquivJ (thEquivJ.symm s15J)
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [cc] using card_s15

theorem repSpec_r30 : RepSpec 39 (thEquivJ.symm r30J) := by
  refine RepSpec.of_none (by decide) ⟨?_, ?_⟩
  · have h1 := orderOf_thEquivJ (thEquivJ.symm r30J)
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [ord] using r30_f.1
  · have h1 := card_cent_thEquivJ (thEquivJ.symm r30J)
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [cc] using card_r30

theorem repSpec_s30 : RepSpec 40 (thEquivJ.symm s30J) := by
  refine RepSpec.of_none (by decide) ⟨?_, ?_⟩
  · have h1 := orderOf_thEquivJ (thEquivJ.symm s30J)
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [ord] using s30_f.1
  · have h1 := card_cent_thEquivJ (thEquivJ.symm s30J)
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [cc] using card_s30

theorem not_isConj_symm {r s : J} (h : ¬ IsConj r s) :
    ¬ IsConj (thEquivJ.symm r) (thEquivJ.symm s) := by
  intro hc
  obtain ⟨c, hc⟩ := isConj_iff.1 hc
  exact h (isConj_iff.2 ⟨thEquivJ c, by simpa using congrArg thEquivJ hc⟩)

theorem nc_thG_15 : ¬ IsConj (thEquivJ.symm r15J) (thEquivJ.symm s15J) :=
  not_isConj_symm nc_r15_s15

theorem nc_thG_30 : ¬ IsConj (thEquivJ.symm r30J) (thEquivJ.symm s30J) :=
  not_isConj_symm nc_r30_s30

theorem s15_thG : thEquivJ.symm s15J = (thEquivJ.symm r15J) ^ 11 := by
  rw [← map_pow, ← s15_eq]

theorem s30_thG : thEquivJ.symm s30J = (thEquivJ.symm r30J) ^ 11 := by
  rw [← map_pow, ← s30_eq]

end CFSG.LeanEval.Ore.ThD
