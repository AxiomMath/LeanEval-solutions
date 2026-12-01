module

public import LeanEval.Ore.Sporadic.M3B.P16S.Hcls5W0

/-!
# M-3B P16: the elements `S1 = aR`, `S2` (commuting, order 5), `c3`, and the generators `t0 t1 t2`
-/

public section

namespace CFSG.LeanEval.Ore.M3B.H5

open CFSG.LeanEval.Ore.M3B CFSG.LeanEval.Ore.Sporadic

abbrev Γ : Type := GL (Fin 12) (ZMod 3)

noncomputable def S1 : Γ := evalW g0 WS1
noncomputable def S2 : Γ := evalW g0 WS2
noncomputable def C3 : Γ := evalW g0 WC3
noncomputable def T0 : Γ := evalW g0 WT0
noncomputable def T1 : Γ := evalW g0 WT1
noncomputable def T2 : Γ := evalW g0 WT2

theorem cS1 : (S1 : Mat12) = MS1 := chk_spec chkS1
theorem cS2 : (S2 : Mat12) = MS2 := chk_spec chkS2
theorem cC3 : (C3 : Mat12) = MC3 := chk_spec chkC3
theorem cT0 : (T0 : Mat12) = MT0 := chk_spec chkT0
theorem cT1 : (T1 : Mat12) = MT1 := chk_spec chkT1
theorem cT2 : (T2 : Mat12) = MT2 := chk_spec chkT2

theorem S1_mem : S1 ∈ rhoH0.range := chk_mem chkS1
theorem S2_mem : S2 ∈ rhoH0.range := chk_mem chkS2
theorem C3_mem : C3 ∈ rhoH0.range := chk_mem chkC3
theorem T0_mem : T0 ∈ rhoH0.range := chk_mem chkT0
theorem T1_mem : T1 ∈ rhoH0.range := chk_mem chkT1
theorem T2_mem : T2 ∈ rhoH0.range := chk_mem chkT2

theorem MS1_eq_aMat : MS1 = aMat := by decide +kernel

theorem coe_S12 (i j : ℕ) : ((S1 ^ i * S2 ^ j : Γ) : Mat12) = MS1 ^ i * MS2 ^ j := by
  rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, cS1, cS2]

theorem S1_pow5 : S1 ^ 5 = 1 :=
  Units.ext (by rw [Units.val_pow_eq_pow_val, cS1]; simp only [Units.val_one]; decide +kernel)

theorem S2_pow5 : S2 ^ 5 = 1 :=
  Units.ext (by rw [Units.val_pow_eq_pow_val, cS2]; simp only [Units.val_one]; decide +kernel)

theorem S12_comm : S1 * S2 = S2 * S1 :=
  Units.ext (by rw [Units.val_mul, Units.val_mul, cS1, cS2]; decide +kernel)

theorem C3_pow3 : C3 ^ 3 = 1 :=
  Units.ext (by rw [Units.val_pow_eq_pow_val, cC3]; simp only [Units.val_one]; decide +kernel)

theorem C3_ne_one : C3 ≠ 1 := by
  intro h
  have := congrArg (fun u : Γ => (u : Mat12)) h
  simp only [cC3, Units.val_one] at this
  revert this
  decide +kernel

theorem C3_comm_a : C3 * S1 = S1 * C3 :=
  Units.ext (by rw [Units.val_mul, Units.val_mul, cC3, cS1]; decide +kernel)

theorem T0_comm : T0 * S2 = S2 * T0 :=
  Units.ext (by rw [Units.val_mul, Units.val_mul, cT0, cS2]; decide +kernel)
theorem T1_comm : T1 * S2 = S2 * T1 :=
  Units.ext (by rw [Units.val_mul, Units.val_mul, cT1, cS2]; decide +kernel)
theorem T2_comm : T2 * S2 = S2 * T2 :=
  Units.ext (by rw [Units.val_mul, Units.val_mul, cT2, cS2]; decide +kernel)

/-- reusable step for the 24 conjugators -/
theorem el_aux {i j : ℕ} {w : List ℕ} {H T : Mat12} (hw : chk w H = true) {t : Γ}
    (ht : (t : Mat12) = T) (e : MS1 ^ i * MS2 ^ j * H = H * T) :
    ∃ h ∈ rhoH0.range, (S1 ^ i * S2 ^ j) * h = h * t :=
  ⟨evalW g0 w, chk_mem hw, Units.ext (by
    rw [Units.val_mul (S1 ^ i * S2 ^ j) (evalW g0 w), Units.val_mul (evalW g0 w) t, coe_S12, chk_spec hw, ht, e])⟩

end CFSG.LeanEval.Ore.M3B.H5

end
