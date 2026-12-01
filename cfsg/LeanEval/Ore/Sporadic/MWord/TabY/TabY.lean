module

public import LeanEval.Ore.Sporadic.MWord.TabY.TabY0
public import LeanEval.Ore.Sporadic.MWord.TabY.TabY1
public import LeanEval.Ore.Sporadic.MWord.TabY.TabY2
public import LeanEval.Ore.Sporadic.MWord.TabY.TabY3
public import LeanEval.Ore.Sporadic.MWord.TabY.TabY4
public import LeanEval.Ore.Sporadic.MWord.TabY.TabY5
public import LeanEval.Ore.Sporadic.MWord.TabY.TabY6
public import LeanEval.Ore.Sporadic.MWord.TabY.TabY7
public import LeanEval.Ore.Sporadic.MWord.TabY.TabY8
public import LeanEval.Ore.Sporadic.MWord.TabY.TabY9
public import LeanEval.Ore.Sporadic.MWord.TabY.TabY10
public import LeanEval.Ore.Sporadic.MWord.TabY.TabY11
public import LeanEval.Ore.Sporadic.MWord.TabY.TabY12
public import LeanEval.Ore.Sporadic.MWord.TabY.TabY13
public import LeanEval.Ore.Sporadic.MWord.TabY.TabY14
public import LeanEval.Ore.Sporadic.MWord.TabY.TabY15
public import LeanEval.Ore.Sporadic.MWord.TabY.TabY16
public import LeanEval.Ore.Sporadic.MWord.TabY.TabY17
public import LeanEval.Ore.Sporadic.MWord.TabY.TabY18
public import LeanEval.Ore.Sporadic.MWord.TabY.TabY19
public import LeanEval.Ore.Sporadic.MWord.TabY.TabY20
public import LeanEval.Ore.Sporadic.MWord.TabY.TabY21
public import LeanEval.Ore.Sporadic.MWord.TabY.TabY22
public import LeanEval.Ore.Sporadic.MWord.TabY.TabY23
public import LeanEval.Ore.Sporadic.MWord.TabY.TabY24
public import LeanEval.Ore.Sporadic.MWord.TabY.TabY25

public section

#kc_select CFSG.KD.KDTY netXf netX 207
#kc_select CFSG.KD.KDTY sgnXf sgnX 207
#kc_select CFSG.KD.KDTY netWf netW 207
#kc_select CFSG.KD.KDTY sgnWf sgnW 207
#kc_select CFSG.KD.KDTY netAf netA 207

namespace CFSG.KD.KDTY

open CFSG.KC.KDense

/-- the corpus' 72 KDense table perms followed by the extra ones (tools/kd_tab.py) -/
@[expose] noncomputable def T2 : Tab := ⟨[arr0, arr1, arr2, arr3, arr4, arr5, arr6, arr7, arr8, arr9, arr10, arr11, arr12, arr13, arr14, arr15, arr16, arr17, arr18, arr19, arr20, arr21, arr22, arr23, arr24, arr25, arr26, arr27, arr28, arr29, arr30, arr31, arr32, arr33, arr34, arr35, arr36, arr37, arr38, arr39, arr40, arr41, arr42, arr43, arr44, arr45, arr46, arr47, arr48, arr49, arr50, arr51, arr52, arr53, arr54, arr55, arr56, arr57, arr58, arr59, arr60, arr61, arr62, arr63, arr64, arr65, arr66, arr67, arr68, arr69, arr70, arr71, arr72, arr73, arr74, arr75, arr76, arr77, arr78, arr79, arr80, arr81, arr82, arr83, arr84, arr85, arr86, arr87, arr88, arr89, arr90, arr91, arr92, arr93, arr94, arr95, arr96, arr97, arr98, arr99, arr100, arr101, arr102, arr103, arr104, arr105, arr106, arr107, arr108, arr109, arr110, arr111, arr112, arr113, arr114, arr115, arr116, arr117, arr118, arr119, arr120, arr121, arr122, arr123, arr124, arr125, arr126, arr127, arr128, arr129, arr130, arr131, arr132, arr133, arr134, arr135, arr136, arr137, arr138, arr139, arr140, arr141, arr142, arr143, arr144, arr145, arr146, arr147, arr148, arr149, arr150, arr151, arr152, arr153, arr154, arr155, arr156, arr157, arr158, arr159, arr160, arr161, arr162, arr163, arr164, arr165, arr166, arr167, arr168, arr169, arr170, arr171, arr172, arr173, arr174, arr175, arr176, arr177, arr178, arr179, arr180, arr181, arr182, arr183, arr184, arr185, arr186, arr187, arr188, arr189, arr190, arr191, arr192, arr193, arr194, arr195, arr196, arr197, arr198, arr199, arr200, arr201, arr202, arr203, arr204, arr205, arr206], netXf, sgnXf, netWf, sgnWf, netAf⟩

end CFSG.KD.KDTY

namespace CFSG.KD.KDTYE

@[expose] noncomputable def t (k : Nat) : Bool :=
  CFSG.KC.KDense.entryOK CFSG.KD.KDF.F CFSG.KD.KDTY.T2 (CFSG.KD.KDTY.T2.arrs.getD k []) k

end CFSG.KD.KDTYE

end
