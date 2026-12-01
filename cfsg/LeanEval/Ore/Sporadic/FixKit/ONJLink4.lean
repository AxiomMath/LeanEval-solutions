module

public import LeanEval.Ore.Sporadic.FixKit.ONJLink

public section

namespace FixKit.ONJ

open CFSG.KC.Enum

theorem link4_0 : allN 41 (fun s => linkSl CertificateChecks.KernelSpor.ONW2.NEG R4 (Nat.add 0 s)) = true := by decide +kernel
theorem link4_1 : allN 41 (fun s => linkSl CertificateChecks.KernelSpor.ONW2.NEG R4 (Nat.add 41 s)) = true := by decide +kernel
theorem link4_2 : allN 41 (fun s => linkSl CertificateChecks.KernelSpor.ONW2.NEG R4 (Nat.add 82 s)) = true := by decide +kernel
theorem link4_3 : allN 41 (fun s => linkSl CertificateChecks.KernelSpor.ONW2.NEG R4 (Nat.add 123 s)) = true := by decide +kernel
theorem link4_4 : allN 41 (fun s => linkSl CertificateChecks.KernelSpor.ONW2.NEG R4 (Nat.add 164 s)) = true := by decide +kernel
theorem link4_5 : allN 41 (fun s => linkSl CertificateChecks.KernelSpor.ONW2.NEG R4 (Nat.add 205 s)) = true := by decide +kernel

end FixKit.ONJ
