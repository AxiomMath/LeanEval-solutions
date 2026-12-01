module

public import Certificates.Kernel.KDenseP.Norton
public import LeanEval.Ore.Sporadic.M3B.WordBridge.C

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.M3B.WordBridge

open CFSG.KC CFSG.KC.KDense CFSG.KC.KDenseP CFSG.KC.KDenseP.Norton CertificateChecks.KernelKDenseP.Norton
  CFSG.AGLEmbedding.Norton.MON5_7 

set_option maxRecDepth 100000

theorem bridge_agree : agreeAll eqs = true :=
  (kd_nrt% CFSG.Applications.LeanEval.Ore.Sporadic.M3B.WordBridge.cp eqs []).1

end CFSG.Applications.LeanEval.Ore.Sporadic.M3B.WordBridge
