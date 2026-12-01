module

public import LeanEval.Ore.Sporadic.HN5b.OSel
public import LeanEval.Ore.Sporadic.HN5b.ONetA
public import LeanEval.Ore.Sporadic.HN5b.OChk

public section

namespace Om

theorem valid_all : allR 0 (fun j => validOK 2097152 (KcF j)) 133 = true := by decide +kernel

theorem coefA_lt : allR 0 (fun j => allR 0 (fun i => Nat.blt (ent Om.mats 0 j i) 5) 133) 133 = true := by
  decide +kernel

theorem coefB_lt : allR 0 (fun j => allR 0 (fun i => Nat.blt (ent Om.mats 1 j i) 5) 133) 133 = true := by
  decide +kernel

theorem w_ok : allR 0 (fun j => Nat.beq (val0 2097152 (KcF j)) (wEnt Om.mats j)) 133 = true := by
  decide +kernel

end Om
