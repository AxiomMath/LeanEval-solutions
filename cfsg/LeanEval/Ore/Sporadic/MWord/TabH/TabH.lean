module

public import LeanEval.Ore.Sporadic.MWord.TabH.TabH0
public import LeanEval.Ore.Sporadic.MWord.TabH.TabH1
public import LeanEval.Ore.Sporadic.MWord.TabH.TabH2
public import LeanEval.Ore.Sporadic.MWord.TabH.TabH3
public import LeanEval.Ore.Sporadic.MWord.TabH.TabH4
public import LeanEval.Ore.Sporadic.MWord.TabH.TabH5
public import LeanEval.Ore.Sporadic.MWord.TabH.TabH6
public import LeanEval.Ore.Sporadic.MWord.TabH.TabH7
public import LeanEval.Ore.Sporadic.MWord.TabH.TabH8
public import LeanEval.Ore.Sporadic.MWord.TabH.TabH9
public import LeanEval.Ore.Sporadic.MWord.TabH.TabH10

public section

#kc_select CFSG.KD.KDTH netXf netX 85
#kc_select CFSG.KD.KDTH sgnXf sgnX 85
#kc_select CFSG.KD.KDTH netWf netW 85
#kc_select CFSG.KD.KDTH sgnWf sgnW 85
#kc_select CFSG.KD.KDTH netAf netA 85

namespace CFSG.KD.KDTH

open CFSG.KC.KDense

/-- the corpus' 72 KDense table perms followed by the extra ones (tools/kd_tab.py) -/
@[expose] noncomputable def T2 : Tab := ⟨[arr0, arr1, arr2, arr3, arr4, arr5, arr6, arr7, arr8, arr9, arr10, arr11, arr12, arr13, arr14, arr15, arr16, arr17, arr18, arr19, arr20, arr21, arr22, arr23, arr24, arr25, arr26, arr27, arr28, arr29, arr30, arr31, arr32, arr33, arr34, arr35, arr36, arr37, arr38, arr39, arr40, arr41, arr42, arr43, arr44, arr45, arr46, arr47, arr48, arr49, arr50, arr51, arr52, arr53, arr54, arr55, arr56, arr57, arr58, arr59, arr60, arr61, arr62, arr63, arr64, arr65, arr66, arr67, arr68, arr69, arr70, arr71, arr72, arr73, arr74, arr75, arr76, arr77, arr78, arr79, arr80, arr81, arr82, arr83, arr84], netXf, sgnXf, netWf, sgnWf, netAf⟩

end CFSG.KD.KDTH

namespace CFSG.KD.KDTHE

@[expose] noncomputable def t (k : Nat) : Bool :=
  CFSG.KC.KDense.entryOK CFSG.KD.KDF.F CFSG.KD.KDTH.T2 (CFSG.KD.KDTH.T2.arrs.getD k []) k

end CFSG.KD.KDTHE

end
