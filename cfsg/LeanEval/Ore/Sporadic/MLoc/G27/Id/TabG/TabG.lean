module

public import LeanEval.Ore.Sporadic.MLoc.G27.Id.TabG.TabG0
public import LeanEval.Ore.Sporadic.MLoc.G27.Id.TabG.TabG1
public import LeanEval.Ore.Sporadic.MLoc.G27.Id.TabG.TabG2
public import LeanEval.Ore.Sporadic.MLoc.G27.Id.TabG.TabG3
public import LeanEval.Ore.Sporadic.MLoc.G27.Id.TabG.TabG4
public import LeanEval.Ore.Sporadic.MLoc.G27.Id.TabG.TabG5
public import LeanEval.Ore.Sporadic.MLoc.G27.Id.TabG.TabG6
public import LeanEval.Ore.Sporadic.MLoc.G27.Id.TabG.TabG7
public import LeanEval.Ore.Sporadic.MLoc.G27.Id.TabG.TabG8
public import LeanEval.Ore.Sporadic.MLoc.G27.Id.TabG.TabG9
public import LeanEval.Ore.Sporadic.MLoc.G27.Id.TabG.TabG10
public import LeanEval.Ore.Sporadic.MLoc.G27.Id.TabG.TabG11
public import LeanEval.Ore.Sporadic.MLoc.G27.Id.TabG.TabG12
public import LeanEval.Ore.Sporadic.MLoc.G27.Id.TabG.TabG13
public import LeanEval.Ore.Sporadic.MLoc.G27.Id.TabG.TabG14

public section

#kc_select CFSG.KD.KDTG netXf netX 178
#kc_select CFSG.KD.KDTG sgnXf sgnX 178
#kc_select CFSG.KD.KDTG netWf netW 178
#kc_select CFSG.KD.KDTG sgnWf sgnW 178
#kc_select CFSG.KD.KDTG netAf netA 178

namespace CFSG.KD.KDTG

open CFSG.KC.KDense

/-- the 72 perms of `KDT.T` followed by the extra ones used by the words of `G27/Id` -/
@[expose] noncomputable def T2 : Tab := ⟨[arr0, arr1, arr2, arr3, arr4, arr5, arr6, arr7, arr8, arr9, arr10, arr11, arr12, arr13, arr14, arr15, arr16, arr17, arr18, arr19, arr20, arr21, arr22, arr23, arr24, arr25, arr26, arr27, arr28, arr29, arr30, arr31, arr32, arr33, arr34, arr35, arr36, arr37, arr38, arr39, arr40, arr41, arr42, arr43, arr44, arr45, arr46, arr47, arr48, arr49, arr50, arr51, arr52, arr53, arr54, arr55, arr56, arr57, arr58, arr59, arr60, arr61, arr62, arr63, arr64, arr65, arr66, arr67, arr68, arr69, arr70, arr71, arr72, arr73, arr74, arr75, arr76, arr77, arr78, arr79, arr80, arr81, arr82, arr83, arr84, arr85, arr86, arr87, arr88, arr89, arr90, arr91, arr92, arr93, arr94, arr95, arr96, arr97, arr98, arr99, arr100, arr101, arr102, arr103, arr104, arr105, arr106, arr107, arr108, arr109, arr110, arr111, arr112, arr113, arr114, arr115, arr116, arr117, arr118, arr119, arr120, arr121, arr122, arr123, arr124, arr125, arr126, arr127, arr128, arr129, arr130, arr131, arr132, arr133, arr134, arr135, arr136, arr137, arr138, arr139, arr140, arr141, arr142, arr143, arr144, arr145, arr146, arr147, arr148, arr149, arr150, arr151, arr152, arr153, arr154, arr155, arr156, arr157, arr158, arr159, arr160, arr161, arr162, arr163, arr164, arr165, arr166, arr167, arr168, arr169, arr170, arr171, arr172, arr173, arr174, arr175, arr176, arr177], netXf, sgnXf, netWf, sgnWf, netAf⟩

end CFSG.KD.KDTG

namespace CFSG.KD.KDTGE

@[expose] noncomputable def t (k : Nat) : Bool :=
  CFSG.KC.KDense.entryOK CFSG.KD.KDF.F CFSG.KD.KDTG.T2 (CFSG.KD.KDTG.T2.arrs.getD k []) k

end CFSG.KD.KDTGE

end
