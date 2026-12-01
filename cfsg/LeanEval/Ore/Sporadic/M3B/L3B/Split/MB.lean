module

public import Certificates.Kernel.KDenseP.Norton
public import LeanEval.Ore.Sporadic.M3B.L3B.Split.CB

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.M3B.Split

open CFSG.KC CFSG.KC.KDense CFSG.KC.KDenseP CFSG.KC.KDenseP.Norton CertificateChecks.KernelKDenseP.Norton
  CFSG.AGLEmbedding.Norton.MON5_7

set_option maxRecDepth 100000

theorem agreeB : agreeAll eqsB = true :=
  (kd_nrt% CFSG.Applications.LeanEval.Ore.Sporadic.M3B.Split.cB eqsB []).1

end CFSG.Applications.LeanEval.Ore.Sporadic.M3B.Split
