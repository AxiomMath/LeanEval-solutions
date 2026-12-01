module

public import LeanEval.Ore.Sporadic.J4C.Gens
public import LeanEval.Ore.Sporadic.J4C.PtsData

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.J4C

open CFSG.Sporadic.J4 CFSG.Sporadic.J4.Native CFSG.Sporadic.J4.QT CFSG.Sporadic.J4.QT2A
open CFSG.Quasithin.J4M2 CFSG.KC.J4Q CFSG.KD.J4Q CFSG.KC.J4FixCE CFSG.KD.J4FixCE
open CertificateChecks.KernelJ4Q CertificateChecks.KernelJ4Count.FixCE

/-- point `i` of the orbit -/
@[expose] def pt (i : Nat) : Nat := (PTK >>> (112 * i)) % 2 ^ 112
/-- entry `i` of a table packed with 11 bits per entry -/
@[expose] def ap11 (T i : Nat) : Nat := (T >>> (11 * i)) % 2048
@[expose] def key (p : Nat) : Nat := KEYC.foldr (fun c acc => 2 * acc + (p >>> c) % 2) 0

theorem key_inj : (List.range 1980).all (fun i => ap11 KT (key (pt i)) == i) = true := by decide +kernel

@[expose] def tabOK (F Fi : Nat) : Bool :=
  (List.range 1980).all fun i => ap11 F i < 1980 && ap11 Fi (ap11 F i) == i

@[expose] noncomputable def linkOK (m F : Nat) : Bool :=
  (List.range 1980).all fun i => vecJ rm (pt i) m == pt (ap11 F i)

theorem tab_c1 : tabOK F1 F1i = true := by decide +kernel
theorem tab_c2 : tabOK F2 F2i = true := by decide +kernel
theorem tab_c1' : tabOK F1i F1 = true := by decide +kernel
theorem tab_c2' : tabOK F2i F2 = true := by decide +kernel

theorem link_c1 : linkOK (mulJ c rm (getN one GL32 12) (getN one GL32 12)) F1i = true := by quickRfl
theorem link_c1i : linkOK (getN one GL32 12) F1 = true := by quickRfl

theorem link_c2 : linkOK (mulJ c rm (mulJ c rm (mulJ c rm (powJ c rm one (getN one GL32 15) 6)
    (getN one GL32 4)) (getN one GL32 19)) (getN one GL32 31)) F2i = true := by quickRfl
theorem link_c2i : linkOK (mulJ c rm (mulJ c rm (mulJ c rm (getN one GL32 31) (getN one GL32 19))
    (getN one GL32 4)) (getN one GL32 15)) F2 = true := by quickRfl

end CFSG.LeanEval.Ore.J4C
