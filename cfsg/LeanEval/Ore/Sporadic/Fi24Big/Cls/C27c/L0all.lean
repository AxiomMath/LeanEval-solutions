module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_5
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_6
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_7
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_8
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_9
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_10
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_11
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_12
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_13
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_14
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_15
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_16
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_17
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_18
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_19
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_20
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_21
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_22
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_23
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_24
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_25
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_26
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_27
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_28
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_29
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_30
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_31
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_32
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_33
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_34
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_35
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_36
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_37
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_38
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_39
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_40
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0grp_41

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C27c_lv0 : (C27c_cfg.Ts 0 C27c_cfg.E.idC).all (okT C27c_cfg (C27c_A 0) 0) = true := by
  refine all_of_slices _ 1642 187 _ (by decide +kernel) ?_
  intro j hj
  have : (0 ≤ j ∧ j < 40) ∨ (40 ≤ j ∧ j < 80) ∨ (80 ≤ j ∧ j < 120) ∨ (120 ≤ j ∧ j < 160) ∨ (160 ≤ j ∧ j < 200) ∨ (200 ≤ j ∧ j < 240) ∨ (240 ≤ j ∧ j < 280) ∨ (280 ≤ j ∧ j < 320) ∨ (320 ≤ j ∧ j < 360) ∨ (360 ≤ j ∧ j < 400) ∨ (400 ≤ j ∧ j < 440) ∨ (440 ≤ j ∧ j < 480) ∨ (480 ≤ j ∧ j < 520) ∨ (520 ≤ j ∧ j < 560) ∨ (560 ≤ j ∧ j < 600) ∨ (600 ≤ j ∧ j < 640) ∨ (640 ≤ j ∧ j < 680) ∨ (680 ≤ j ∧ j < 720) ∨ (720 ≤ j ∧ j < 760) ∨ (760 ≤ j ∧ j < 800) ∨ (800 ≤ j ∧ j < 840) ∨ (840 ≤ j ∧ j < 880) ∨ (880 ≤ j ∧ j < 920) ∨ (920 ≤ j ∧ j < 960) ∨ (960 ≤ j ∧ j < 1000) ∨ (1000 ≤ j ∧ j < 1040) ∨ (1040 ≤ j ∧ j < 1080) ∨ (1080 ≤ j ∧ j < 1120) ∨ (1120 ≤ j ∧ j < 1160) ∨ (1160 ≤ j ∧ j < 1200) ∨ (1200 ≤ j ∧ j < 1240) ∨ (1240 ≤ j ∧ j < 1280) ∨ (1280 ≤ j ∧ j < 1320) ∨ (1320 ≤ j ∧ j < 1360) ∨ (1360 ≤ j ∧ j < 1400) ∨ (1400 ≤ j ∧ j < 1440) ∨ (1440 ≤ j ∧ j < 1480) ∨ (1480 ≤ j ∧ j < 1520) ∨ (1520 ≤ j ∧ j < 1560) ∨ (1560 ≤ j ∧ j < 1600) ∨ (1600 ≤ j ∧ j < 1640) ∨ (1640 ≤ j ∧ j < 1642) := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact C27c_lv0_g0 j (by omega) (by omega)
  · exact C27c_lv0_g1 j (by omega) (by omega)
  · exact C27c_lv0_g2 j (by omega) (by omega)
  · exact C27c_lv0_g3 j (by omega) (by omega)
  · exact C27c_lv0_g4 j (by omega) (by omega)
  · exact C27c_lv0_g5 j (by omega) (by omega)
  · exact C27c_lv0_g6 j (by omega) (by omega)
  · exact C27c_lv0_g7 j (by omega) (by omega)
  · exact C27c_lv0_g8 j (by omega) (by omega)
  · exact C27c_lv0_g9 j (by omega) (by omega)
  · exact C27c_lv0_g10 j (by omega) (by omega)
  · exact C27c_lv0_g11 j (by omega) (by omega)
  · exact C27c_lv0_g12 j (by omega) (by omega)
  · exact C27c_lv0_g13 j (by omega) (by omega)
  · exact C27c_lv0_g14 j (by omega) (by omega)
  · exact C27c_lv0_g15 j (by omega) (by omega)
  · exact C27c_lv0_g16 j (by omega) (by omega)
  · exact C27c_lv0_g17 j (by omega) (by omega)
  · exact C27c_lv0_g18 j (by omega) (by omega)
  · exact C27c_lv0_g19 j (by omega) (by omega)
  · exact C27c_lv0_g20 j (by omega) (by omega)
  · exact C27c_lv0_g21 j (by omega) (by omega)
  · exact C27c_lv0_g22 j (by omega) (by omega)
  · exact C27c_lv0_g23 j (by omega) (by omega)
  · exact C27c_lv0_g24 j (by omega) (by omega)
  · exact C27c_lv0_g25 j (by omega) (by omega)
  · exact C27c_lv0_g26 j (by omega) (by omega)
  · exact C27c_lv0_g27 j (by omega) (by omega)
  · exact C27c_lv0_g28 j (by omega) (by omega)
  · exact C27c_lv0_g29 j (by omega) (by omega)
  · exact C27c_lv0_g30 j (by omega) (by omega)
  · exact C27c_lv0_g31 j (by omega) (by omega)
  · exact C27c_lv0_g32 j (by omega) (by omega)
  · exact C27c_lv0_g33 j (by omega) (by omega)
  · exact C27c_lv0_g34 j (by omega) (by omega)
  · exact C27c_lv0_g35 j (by omega) (by omega)
  · exact C27c_lv0_g36 j (by omega) (by omega)
  · exact C27c_lv0_g37 j (by omega) (by omega)
  · exact C27c_lv0_g38 j (by omega) (by omega)
  · exact C27c_lv0_g39 j (by omega) (by omega)
  · exact C27c_lv0_g40 j (by omega) (by omega)
  · exact C27c_lv0_g41 j (by omega) (by omega)

end CFSG.LeanEval.Ore.Fi24S
