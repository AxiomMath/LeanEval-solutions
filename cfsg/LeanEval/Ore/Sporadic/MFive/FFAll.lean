module

public import LeanEval.Ore.Sporadic.MFive.FF00
public import LeanEval.Ore.Sporadic.MFive.FF01
public import LeanEval.Ore.Sporadic.MFive.FF02
public import LeanEval.Ore.Sporadic.MFive.FF03
public import LeanEval.Ore.Sporadic.MFive.FF04
public import LeanEval.Ore.Sporadic.MFive.FF05
public import LeanEval.Ore.Sporadic.MFive.FF06
public import LeanEval.Ore.Sporadic.MFive.FF07
public import LeanEval.Ore.Sporadic.MFive.FF08
public import LeanEval.Ore.Sporadic.MFive.FF09
public import LeanEval.Ore.Sporadic.MFive.FF10
public import LeanEval.Ore.Sporadic.MFive.FF11
public import LeanEval.Ore.Sporadic.MFive.FF12
public import LeanEval.Ore.Sporadic.MFive.FF13
public import LeanEval.Ore.Sporadic.MFive.FF14
public import LeanEval.Ore.Sporadic.MFive.FF15
public import LeanEval.Ore.Sporadic.MFive.FF16
public import LeanEval.Ore.Sporadic.MFive.FF17
public import LeanEval.Ore.Sporadic.MFive.FF18
public import LeanEval.Ore.Sporadic.MFive.FF19
public import LeanEval.Ore.Sporadic.MFive.FF20
public import LeanEval.Ore.Sporadic.MFive.FF21
public import LeanEval.Ore.Sporadic.MFive.FF22
public import LeanEval.Ore.Sporadic.MFive.FF23
public import LeanEval.Ore.Sporadic.MFive.FF24

/-!
# Fixed-point-freeness of `autW 2` on the Sylow 5-subgroup of the Monster

Assembles the 25 verified chunks `FF00`–`FF24` (each `decide +kernel` over `15625` indices) into
`ff_all`: the only element of the pc model (`n < 5^9 = 1953125`) fixed by `autW 2` is `0`.
-/

public section

namespace CFSG.KC.MonPcFive

theorem ffChunk (k : Nat) (hk : k < 125) : ffOK (k * 15625) 15625 = true := by
  interval_cases k
  · exact ff_0
  · exact ff_1
  · exact ff_2
  · exact ff_3
  · exact ff_4
  · exact ff_5
  · exact ff_6
  · exact ff_7
  · exact ff_8
  · exact ff_9
  · exact ff_10
  · exact ff_11
  · exact ff_12
  · exact ff_13
  · exact ff_14
  · exact ff_15
  · exact ff_16
  · exact ff_17
  · exact ff_18
  · exact ff_19
  · exact ff_20
  · exact ff_21
  · exact ff_22
  · exact ff_23
  · exact ff_24
  · exact ff_25
  · exact ff_26
  · exact ff_27
  · exact ff_28
  · exact ff_29
  · exact ff_30
  · exact ff_31
  · exact ff_32
  · exact ff_33
  · exact ff_34
  · exact ff_35
  · exact ff_36
  · exact ff_37
  · exact ff_38
  · exact ff_39
  · exact ff_40
  · exact ff_41
  · exact ff_42
  · exact ff_43
  · exact ff_44
  · exact ff_45
  · exact ff_46
  · exact ff_47
  · exact ff_48
  · exact ff_49
  · exact ff_50
  · exact ff_51
  · exact ff_52
  · exact ff_53
  · exact ff_54
  · exact ff_55
  · exact ff_56
  · exact ff_57
  · exact ff_58
  · exact ff_59
  · exact ff_60
  · exact ff_61
  · exact ff_62
  · exact ff_63
  · exact ff_64
  · exact ff_65
  · exact ff_66
  · exact ff_67
  · exact ff_68
  · exact ff_69
  · exact ff_70
  · exact ff_71
  · exact ff_72
  · exact ff_73
  · exact ff_74
  · exact ff_75
  · exact ff_76
  · exact ff_77
  · exact ff_78
  · exact ff_79
  · exact ff_80
  · exact ff_81
  · exact ff_82
  · exact ff_83
  · exact ff_84
  · exact ff_85
  · exact ff_86
  · exact ff_87
  · exact ff_88
  · exact ff_89
  · exact ff_90
  · exact ff_91
  · exact ff_92
  · exact ff_93
  · exact ff_94
  · exact ff_95
  · exact ff_96
  · exact ff_97
  · exact ff_98
  · exact ff_99
  · exact ff_100
  · exact ff_101
  · exact ff_102
  · exact ff_103
  · exact ff_104
  · exact ff_105
  · exact ff_106
  · exact ff_107
  · exact ff_108
  · exact ff_109
  · exact ff_110
  · exact ff_111
  · exact ff_112
  · exact ff_113
  · exact ff_114
  · exact ff_115
  · exact ff_116
  · exact ff_117
  · exact ff_118
  · exact ff_119
  · exact ff_120
  · exact ff_121
  · exact ff_122
  · exact ff_123
  · exact ff_124

/-- `autW 2` has no non-trivial fixed point on the pc model of the Sylow 5-subgroup of M. -/
theorem ff_all : ∀ n < 1953125, alphaW (autW 2) (dec n) = dec n → n = 0 := by
  intro n hn hf
  have h1 := allBelow_spec (ffChunk (n / 15625) (by omega)) (n % 15625) (Nat.mod_lt _ (by norm_num))
  have e : n / 15625 * 15625 + n % 15625 = n := by omega
  rw [e] at h1
  exact ffB_spec h1 hf

end CFSG.KC.MonPcFive
