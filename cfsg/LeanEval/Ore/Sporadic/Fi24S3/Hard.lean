module

public import LeanEval.Ore.Sporadic.Fi24D.Table
public import LeanEval.Ore.Sporadic.Fi24D.Words
public import LeanEval.Ore.Sporadic.Fi24K.Fusion
public import LeanEval.Ore.Sporadic.Fi23.RepWords2
public import LeanEval.Ore.Sporadic.Fi24S3.Pair_25_29
public import LeanEval.Ore.Sporadic.Fi24S3.Pair_25_30
public import LeanEval.Ore.Sporadic.Fi24S3.Pair_50_56
public import LeanEval.Ore.Sporadic.Fi24S3.Pair_50_57
public import LeanEval.Ore.Sporadic.Fi24S3.Pair_56_62
public import LeanEval.Ore.Sporadic.Fi24S3.Pair_56_63
public import LeanEval.Ore.Sporadic.Fi24S3.Pair_72_77
public import LeanEval.Ore.Sporadic.Fi24S3.Pair_72_78
public import LeanEval.Ore.Sporadic.Fi24S3.Pair_73_79
public import LeanEval.Ore.Sporadic.Fi24S3.Pair_74_80
public import LeanEval.Ore.Sporadic.Fi24S3.Pair_82_84
public import LeanEval.Ore.Sporadic.Fi24S3.Pair_82_85
public import LeanEval.Ore.Sporadic.Fi24S3.Pair_98_94
public import LeanEval.Ore.Sporadic.Fi24S3.Pair_99_95

/-! The 14 hard pairs of `fusion_S3` (owner 44d4ce7f), each proved by a 19–26-letter conjugator word
checked on the six chain base points (files `Dat_i_a`, `Pt0..5_i_a`, `Pair_i_a`). -/

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.LeanEval.Ore.Fi24D

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- **S3 for the hard pair (Fi24' class `25`, Fi23 class `29`)**, in the statement of `fusion_S3` -/
theorem s3_25_29 : IsConj ((liftM (CFSG.LeanEval.Ore.Fi23S.Wa (⟨29, by norm_num⟩ : Fin 98)) : M) : J)
    (rep (⟨25, by norm_num⟩ : Fin 108)) := by
  have h1 : CFSG.LeanEval.Ore.Fi23S.Wa (⟨29, by norm_num⟩ : Fin 98) = W_25_29 := by decide +kernel
  have h2 : word (⟨25, by norm_num⟩ : Fin 108) = G_25_29 := by decide +kernel
  have e : (liftM W_25_29 : M) = fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_25_29) :=
    (fi23EquivM.symm_apply_eq.2 (fi23EquivM_liftM _).symm).symm
  unfold rep
  rw [h1, h2, e]
  exact pair_25_29

/-- **S3 for the hard pair (Fi24' class `25`, Fi23 class `30`)**, in the statement of `fusion_S3` -/
theorem s3_25_30 : IsConj ((liftM (CFSG.LeanEval.Ore.Fi23S.Wa (⟨30, by norm_num⟩ : Fin 98)) : M) : J)
    (rep (⟨25, by norm_num⟩ : Fin 108)) := by
  have h1 : CFSG.LeanEval.Ore.Fi23S.Wa (⟨30, by norm_num⟩ : Fin 98) = W_25_30 := by decide +kernel
  have h2 : word (⟨25, by norm_num⟩ : Fin 108) = G_25_30 := by decide +kernel
  have e : (liftM W_25_30 : M) = fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_25_30) :=
    (fi23EquivM.symm_apply_eq.2 (fi23EquivM_liftM _).symm).symm
  unfold rep
  rw [h1, h2, e]
  exact pair_25_30

/-- **S3 for the hard pair (Fi24' class `50`, Fi23 class `56`)**, in the statement of `fusion_S3` -/
theorem s3_50_56 : IsConj ((liftM (CFSG.LeanEval.Ore.Fi23S.Wa (⟨56, by norm_num⟩ : Fin 98)) : M) : J)
    (rep (⟨50, by norm_num⟩ : Fin 108)) := by
  have h1 : CFSG.LeanEval.Ore.Fi23S.Wa (⟨56, by norm_num⟩ : Fin 98) = W_50_56 := by decide +kernel
  have h2 : word (⟨50, by norm_num⟩ : Fin 108) = G_50_56 := by decide +kernel
  have e : (liftM W_50_56 : M) = fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_50_56) :=
    (fi23EquivM.symm_apply_eq.2 (fi23EquivM_liftM _).symm).symm
  unfold rep
  rw [h1, h2, e]
  exact pair_50_56

/-- **S3 for the hard pair (Fi24' class `50`, Fi23 class `57`)**, in the statement of `fusion_S3` -/
theorem s3_50_57 : IsConj ((liftM (CFSG.LeanEval.Ore.Fi23S.Wa (⟨57, by norm_num⟩ : Fin 98)) : M) : J)
    (rep (⟨50, by norm_num⟩ : Fin 108)) := by
  have h1 : CFSG.LeanEval.Ore.Fi23S.Wa (⟨57, by norm_num⟩ : Fin 98) = W_50_57 := by decide +kernel
  have h2 : word (⟨50, by norm_num⟩ : Fin 108) = G_50_57 := by decide +kernel
  have e : (liftM W_50_57 : M) = fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_50_57) :=
    (fi23EquivM.symm_apply_eq.2 (fi23EquivM_liftM _).symm).symm
  unfold rep
  rw [h1, h2, e]
  exact pair_50_57

/-- **S3 for the hard pair (Fi24' class `56`, Fi23 class `62`)**, in the statement of `fusion_S3` -/
theorem s3_56_62 : IsConj ((liftM (CFSG.LeanEval.Ore.Fi23S.Wa (⟨62, by norm_num⟩ : Fin 98)) : M) : J)
    (rep (⟨56, by norm_num⟩ : Fin 108)) := by
  have h1 : CFSG.LeanEval.Ore.Fi23S.Wa (⟨62, by norm_num⟩ : Fin 98) = W_56_62 := by decide +kernel
  have h2 : word (⟨56, by norm_num⟩ : Fin 108) = G_56_62 := by decide +kernel
  have e : (liftM W_56_62 : M) = fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_56_62) :=
    (fi23EquivM.symm_apply_eq.2 (fi23EquivM_liftM _).symm).symm
  unfold rep
  rw [h1, h2, e]
  exact pair_56_62

/-- **S3 for the hard pair (Fi24' class `56`, Fi23 class `63`)**, in the statement of `fusion_S3` -/
theorem s3_56_63 : IsConj ((liftM (CFSG.LeanEval.Ore.Fi23S.Wa (⟨63, by norm_num⟩ : Fin 98)) : M) : J)
    (rep (⟨56, by norm_num⟩ : Fin 108)) := by
  have h1 : CFSG.LeanEval.Ore.Fi23S.Wa (⟨63, by norm_num⟩ : Fin 98) = W_56_63 := by decide +kernel
  have h2 : word (⟨56, by norm_num⟩ : Fin 108) = G_56_63 := by decide +kernel
  have e : (liftM W_56_63 : M) = fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_56_63) :=
    (fi23EquivM.symm_apply_eq.2 (fi23EquivM_liftM _).symm).symm
  unfold rep
  rw [h1, h2, e]
  exact pair_56_63

/-- **S3 for the hard pair (Fi24' class `72`, Fi23 class `77`)**, in the statement of `fusion_S3` -/
theorem s3_72_77 : IsConj ((liftM (CFSG.LeanEval.Ore.Fi23S.Wa (⟨77, by norm_num⟩ : Fin 98)) : M) : J)
    (rep (⟨72, by norm_num⟩ : Fin 108)) := by
  have h1 : CFSG.LeanEval.Ore.Fi23S.Wa (⟨77, by norm_num⟩ : Fin 98) = W_72_77 := by decide +kernel
  have h2 : word (⟨72, by norm_num⟩ : Fin 108) = G_72_77 := by decide +kernel
  have e : (liftM W_72_77 : M) = fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_72_77) :=
    (fi23EquivM.symm_apply_eq.2 (fi23EquivM_liftM _).symm).symm
  unfold rep
  rw [h1, h2, e]
  exact pair_72_77

/-- **S3 for the hard pair (Fi24' class `72`, Fi23 class `78`)**, in the statement of `fusion_S3` -/
theorem s3_72_78 : IsConj ((liftM (CFSG.LeanEval.Ore.Fi23S.Wa (⟨78, by norm_num⟩ : Fin 98)) : M) : J)
    (rep (⟨72, by norm_num⟩ : Fin 108)) := by
  have h1 : CFSG.LeanEval.Ore.Fi23S.Wa (⟨78, by norm_num⟩ : Fin 98) = W_72_78 := by decide +kernel
  have h2 : word (⟨72, by norm_num⟩ : Fin 108) = G_72_78 := by decide +kernel
  have e : (liftM W_72_78 : M) = fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_72_78) :=
    (fi23EquivM.symm_apply_eq.2 (fi23EquivM_liftM _).symm).symm
  unfold rep
  rw [h1, h2, e]
  exact pair_72_78

/-- **S3 for the hard pair (Fi24' class `73`, Fi23 class `79`)**, in the statement of `fusion_S3` -/
theorem s3_73_79 : IsConj ((liftM (CFSG.LeanEval.Ore.Fi23S.Wa (⟨79, by norm_num⟩ : Fin 98)) : M) : J)
    (rep (⟨73, by norm_num⟩ : Fin 108)) := by
  have h1 : CFSG.LeanEval.Ore.Fi23S.Wa (⟨79, by norm_num⟩ : Fin 98) = W_73_79 := by decide +kernel
  have h2 : word (⟨73, by norm_num⟩ : Fin 108) = G_73_79 := by decide +kernel
  have e : (liftM W_73_79 : M) = fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_73_79) :=
    (fi23EquivM.symm_apply_eq.2 (fi23EquivM_liftM _).symm).symm
  unfold rep
  rw [h1, h2, e]
  exact pair_73_79

/-- **S3 for the hard pair (Fi24' class `74`, Fi23 class `80`)**, in the statement of `fusion_S3` -/
theorem s3_74_80 : IsConj ((liftM (CFSG.LeanEval.Ore.Fi23S.Wa (⟨80, by norm_num⟩ : Fin 98)) : M) : J)
    (rep (⟨74, by norm_num⟩ : Fin 108)) := by
  have h1 : CFSG.LeanEval.Ore.Fi23S.Wa (⟨80, by norm_num⟩ : Fin 98) = W_74_80 := by decide +kernel
  have h2 : word (⟨74, by norm_num⟩ : Fin 108) = G_74_80 := by decide +kernel
  have e : (liftM W_74_80 : M) = fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_74_80) :=
    (fi23EquivM.symm_apply_eq.2 (fi23EquivM_liftM _).symm).symm
  unfold rep
  rw [h1, h2, e]
  exact pair_74_80

/-- **S3 for the hard pair (Fi24' class `82`, Fi23 class `84`)**, in the statement of `fusion_S3` -/
theorem s3_82_84 : IsConj ((liftM (CFSG.LeanEval.Ore.Fi23S.Wa (⟨84, by norm_num⟩ : Fin 98)) : M) : J)
    (rep (⟨82, by norm_num⟩ : Fin 108)) := by
  have h1 : CFSG.LeanEval.Ore.Fi23S.Wa (⟨84, by norm_num⟩ : Fin 98) = W_82_84 := by decide +kernel
  have h2 : word (⟨82, by norm_num⟩ : Fin 108) = G_82_84 := by decide +kernel
  have e : (liftM W_82_84 : M) = fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_82_84) :=
    (fi23EquivM.symm_apply_eq.2 (fi23EquivM_liftM _).symm).symm
  unfold rep
  rw [h1, h2, e]
  exact pair_82_84

/-- **S3 for the hard pair (Fi24' class `82`, Fi23 class `85`)**, in the statement of `fusion_S3` -/
theorem s3_82_85 : IsConj ((liftM (CFSG.LeanEval.Ore.Fi23S.Wa (⟨85, by norm_num⟩ : Fin 98)) : M) : J)
    (rep (⟨82, by norm_num⟩ : Fin 108)) := by
  have h1 : CFSG.LeanEval.Ore.Fi23S.Wa (⟨85, by norm_num⟩ : Fin 98) = W_82_85 := by decide +kernel
  have h2 : word (⟨82, by norm_num⟩ : Fin 108) = G_82_85 := by decide +kernel
  have e : (liftM W_82_85 : M) = fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_82_85) :=
    (fi23EquivM.symm_apply_eq.2 (fi23EquivM_liftM _).symm).symm
  unfold rep
  rw [h1, h2, e]
  exact pair_82_85

/-- **S3 for the hard pair (Fi24' class `98`, Fi23 class `94`)**, in the statement of `fusion_S3` -/
theorem s3_98_94 : IsConj ((liftM (CFSG.LeanEval.Ore.Fi23S.Wa (⟨94, by norm_num⟩ : Fin 98)) : M) : J)
    (rep (⟨98, by norm_num⟩ : Fin 108)) := by
  have h1 : CFSG.LeanEval.Ore.Fi23S.Wa (⟨94, by norm_num⟩ : Fin 98) = W_98_94 := by decide +kernel
  have h2 : word (⟨98, by norm_num⟩ : Fin 108) = G_98_94 := by decide +kernel
  have e : (liftM W_98_94 : M) = fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_98_94) :=
    (fi23EquivM.symm_apply_eq.2 (fi23EquivM_liftM _).symm).symm
  unfold rep
  rw [h1, h2, e]
  exact pair_98_94

/-- **S3 for the hard pair (Fi24' class `99`, Fi23 class `95`)**, in the statement of `fusion_S3` -/
theorem s3_99_95 : IsConj ((liftM (CFSG.LeanEval.Ore.Fi23S.Wa (⟨95, by norm_num⟩ : Fin 98)) : M) : J)
    (rep (⟨99, by norm_num⟩ : Fin 108)) := by
  have h1 : CFSG.LeanEval.Ore.Fi23S.Wa (⟨95, by norm_num⟩ : Fin 98) = W_99_95 := by decide +kernel
  have h2 : word (⟨99, by norm_num⟩ : Fin 108) = G_99_95 := by decide +kernel
  have e : (liftM W_99_95 : M) = fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_99_95) :=
    (fi23EquivM.symm_apply_eq.2 (fi23EquivM_liftM _).symm).symm
  unfold rep
  rw [h1, h2, e]
  exact pair_99_95

end CFSG.LeanEval.Ore.Fi24S3
