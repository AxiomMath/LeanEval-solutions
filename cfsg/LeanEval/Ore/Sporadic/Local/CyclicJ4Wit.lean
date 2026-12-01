module

public import Certificates.Kernel.SporSch.J4S.Regs
public import CFSG.Certificates.Kernel.SporSch.J4S11Sound
public import CFSG.Sporadic.Schreier.J4SElevenBase
public import CFSG.Sporadic.Schreier.J4SCheck
public import LeanEval.Ore.Sporadic.Local.CyclicJ4FixData

/-!
# J4: normaliser witnesses for Sylow `p`-subgroups, `p ∈ {29, 31, 37, 43}`

For each `p`, `progP` is the ATLAS program for a maximal subgroup containing `N(P)`
(29:28 = max11, L2(32):5 = max8, 37:12 = max13, 43:14 = max12), register-allocated to the 9
registers of the corpus packed J4 layer (`KernelSporSch.J4B.runPK_ok`); `y` and `x` are short
words in its two outputs (GAP: `numerics/spor-cyclic/j4w2.g`, `alloc.py`). Kernel checks (packed):
`y ^ p = 1`, `e₀ y ≠ e₀`, `x y = y ^ k x`.
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.Cyclic.J4Wit

open CFSG.KC.Enum CFSG.KS CFSG.KC.J4Q CFSG.KD.J4Q CFSG.KS.SporSch.J4B CFSG.Sporadic.GLQ
open CFSG.Sporadic.J4Schreier CFSG.Sporadic.SmallF2.Native CertificateChecks.KernelSporSch
open CertificateChecks.KernelSporSch.J4Real CertificateChecks.KernelSporSch.J4Regs
open CFSG.Sporadic.J4 CFSG.KS.SporSch.J4E

/-- Generic packaging: from the packed checks to the group facts. -/
theorem witness_of {prog : List Instr} (hlt : prog.all (Instr.lt 9) = true)
    (hlt' : ∀ ins ∈ prog, ins.lt 9 = true) {o1 o2 p k : ℕ} (ho1 : o1 < 9) (ho2 : o2 < 9)
    (wy wx : List ℤ) (hwy : ∀ l ∈ wy, l = 1 ∨ l = -1 ∨ l = 2 ∨ l = -2)
    (hwx : ∀ l ∈ wx, l = 1 ∨ l = -1 ∨ l = 2 ∨ l = -2)
    (c1 : Nat.beq (powJ c rm one (wFK c rm one (getN one (runPK c rm one INIT prog) o1)
      (getN one (runPK c rm one INIT prog) (9 + o1)) (getN one (runPK c rm one INIT prog) o2)
      (getN one (runPK c rm one INIT prog) (9 + o2)) wy one) p) one = true)
    (c2 : notB (Nat.beq (vecJ rm (nat_lit 1) (wFK c rm one (getN one (runPK c rm one INIT prog) o1)
      (getN one (runPK c rm one INIT prog) (9 + o1)) (getN one (runPK c rm one INIT prog) o2)
      (getN one (runPK c rm one INIT prog) (9 + o2)) wy one)) (nat_lit 1)) = true)
    (c3 : Nat.beq
      (mulJ c rm (wFK c rm one (getN one (runPK c rm one INIT prog) o1)
        (getN one (runPK c rm one INIT prog) (9 + o1)) (getN one (runPK c rm one INIT prog) o2)
        (getN one (runPK c rm one INIT prog) (9 + o2)) wx one)
       (wFK c rm one (getN one (runPK c rm one INIT prog) o1)
        (getN one (runPK c rm one INIT prog) (9 + o1)) (getN one (runPK c rm one INIT prog) o2)
        (getN one (runPK c rm one INIT prog) (9 + o2)) wy one))
      (mulJ c rm (powJ c rm one (wFK c rm one (getN one (runPK c rm one INIT prog) o1)
        (getN one (runPK c rm one INIT prog) (9 + o1)) (getN one (runPK c rm one INIT prog) o2)
        (getN one (runPK c rm one INIT prog) (9 + o2)) wy one) k)
       (wFK c rm one (getN one (runPK c rm one INIT prog) o1)
        (getN one (runPK c rm one INIT prog) (9 + o1)) (getN one (runPK c rm one INIT prog) o2)
        (getN one (runPK c rm one INIT prog) (9 + o2)) wx one)) = true)
    {P Pi Rc : Array Nat} {d : ℕ} (hd : d ≤ 112) (wP : WfN P) (wPi : WfN Pi) (wR : WfN Rc)
    (c4 : fixK c rm one (wFK c rm one (getN one (runPK c rm one INIT prog) o1)
      (getN one (runPK c rm one INIT prog) (9 + o1)) (getN one (runPK c rm one INIT prog) o2)
      (getN one (runPK c rm one INIT prog) (9 + o2)) wy one) (encN P) (encN Pi) (encN Rc) d = true) :
    ∃ z x : J, z ^ p = 1 ∧ z ≠ 1 ∧ x * z * x⁻¹ = z ^ k ∧
      Module.finrank (ZMod 2) (rowFix (φ z)) = d := by
  have hR := regsRep_runProg prog hlt (regsRep_initRegs (n := 9) (rep_a matFacts) (rep_b matFacts))
  have hok := runPK_ok hK prog init_ok hlt'
  set R := runProgN O (initRegsN O 9 An Bn) prog
  set E := runPK c rm one INIT prog
  have r1 : Rep Sp φ (runProg (initRegs a b) prog o1) R[o1]! := hR.2 o1 ho1
  have r2 : Rep Sp φ (runProg (initRegs a b) prog o2) R[o2]! := hR.2 o2 ho2
  have p1 : PairOK R[o1]! (getN one E o1) (getN one E (9 + o1)) := hok.2.2 o1 ho1
  have p2 : PairOK R[o2]! (getN one E o2) (getN one E (9 + o2)) := hok.2.2 o2 ho2
  have ry := rep_wordP r1 r2 wy
  have rx := rep_wordP r1 r2 wx
  have py := wordP_ok' hK p1 p2 wy hwy
  have px := wordP_ok' hK p1 p2 wx hwx
  set y := signedWord (runProg (initRegs a b) prog o1) (runProg (initRegs a b) prog o2) wy
  set x := signedWord (runProg (initRegs a b) prog o1) (runProg (initRegs a b) prog o2) wx
  refine ⟨y, x, ?_, ?_, ?_, ?_⟩
  · refine pow_eq_one_of_rep_check ry (pow_one_sound hK py.1.1 ?_)
    rw [py.1.2]; exact c1
  · intro h
    apply Sp.toVec_ne (vne_sound hK py.1.1 (by rw [py.1.2]; exact c2))
    rw [Sp.toVec_vmul (Sp.unit_wf _) ry.1, ry.2.2.1, h, map_one, Matrix.vecMul_one]
  · have rw' := rep_powP ry k
    have m := pow_enc hK py.1.1 k
    refine conj_of_rep_check rx ry rw' ?_
    refine eq_sound hK px.1.1 py.1.1 m.1 px.1.1 ?_
    have h := c3
    rw [← px.1.2, ← py.1.2, ← m.2] at h
    exact h
  · refine finrank_rowFix_of_ok hd ry.2.2.1 (fixK_sound hK py.1.1 wP wPi wR hd ?_)
    rw [py.1.2]; exact c4

@[expose] def prog29 : List Instr :=
  [.mu 1 2 0, .pwr 3 0 1, .mu 1 2 1, .mu 1 2 1, .pwr 6 1 3, .pwr 8 0 0, .mu 1 0 1, .iv 0 0,
    .mu 0 1 0, .pwr 6 0 1, .mu 1 2 4, .mu 2 1 1, .iv 1 1, .mu 1 4 1, .pwr 7 1 1, .mu 2 1 1,
    .iv 1 2, .mu 0 2 2, .mu 2 2 2, .pwr 5 1 4, .mu 4 2 2, .iv 2 4, .mu 4 0 0, .mu 0 2 0,
    .mu 1 0 2, .mu 2 2 2, .mu 1 1 1, .pwr 3 0 4, .mu 4 2 5, .mu 2 4 2, .iv 2 2, .mu 2 5 2,
    .mu 2 2 2, .mu 2 1 2, .mu 4 1 5, .mu 1 4 1, .iv 1 1, .mu 1 5 1, .mu 2 1 1, .mu 1 1 2,
    .mu 0 1 1, .mu 1 0 0, .mu 0 1 0, .mu 0 2 0, .pwr 5 0 1, .mu 2 1 1, .mu 2 0 2, .mu 1 1 1,
    .mu 1 2 1, .iv 1 2, .mu 0 1 0, .mu 2 0 0]

theorem witness29 : ∃ z x : J, z ^ 29 = 1 ∧ z ≠ 1 ∧ x * z * x⁻¹ = z ^ 18 ∧
    Module.finrank (ZMod 2) (rowFix (φ z)) = 0 :=
  witness_of (prog := prog29) (P := fixP29) (Pi := fixPi29) (Rc := fixR29) (o1 := 3) (o2 := 0) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) [1, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2] [2] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
    ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
    ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)

@[expose] def prog31 : List Instr :=
  [.mu 1 2 0, .mu 0 2 1, .mu 0 1 3, .mu 0 3 0, .mu 2 1 4, .mu 0 2 2, .pwr 6 2 2, .mu 3 3 5,
    .mu 3 5 3, .pwr 9 4 4, .iv 4 5, .mu 5 2 2, .mu 2 4 2, .mu 1 0 4, .pwr 27 4 4, .mu 0 1 0,
    .pwr 49 0 0, .mu 4 0 0, .iv 0 1, .mu 1 3 1, .mu 1 0 0, .mu 0 0 0]

theorem witness31 : ∃ z x : J, z ^ 31 = 1 ∧ z ≠ 1 ∧ x * z * x⁻¹ = z ^ 29 ∧
    Module.finrank (ZMod 2) (rowFix (φ z)) = 2 :=
  witness_of (prog := prog31) (P := fixP31) (Pi := fixPi31) (Rc := fixR31) (o1 := 2) (o2 := 0) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) [1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 1, 2, 2, 1, 2] [2, 1, 2, 1, 2] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
    ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
    ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)

@[expose] def prog37 : List Instr :=
  [.mu 1 2 0, .mu 0 2 3, .mu 0 3 3, .mu 0 3 4, .pwr 8 4 4, .pwr 5 3 3, .pwr 8 0 0, .iv 0 5,
    .mu 5 3 3, .mu 3 0 0, .mu 2 1 3, .pwr 19 3 3, .iv 3 5, .mu 5 4 4, .mu 4 3 3, .mu 0 3 0,
    .pwr 3 0 4, .mu 1 4 1, .pwr 8 1 1, .mu 2 4 5, .mu 4 2 4, .iv 5 5, .mu 5 4 4, .pwr 18 4 4,
    .mu 2 4 2, .mu 1 2 2, .mu 2 0 4, .mu 4 0 5, .mu 4 5 5, .mu 4 5 6, .mu 6 5 6, .mu 4 6 6,
    .mu 1 6 1, .pwr 7 1 1, .pwr 5 5 5, .mu 0 5 5, .pwr 3 5 5, .iv 4 4, .pwr 4 2 6, .mu 6 4 6,
    .iv 6 7, .mu 7 1 7, .mu 7 6 6, .pwr 8 2 7, .pwr 7 4 8, .mu 7 8 7, .iv 7 8, .mu 8 1 8,
    .mu 8 7 7, .pwr 10 2 2, .pwr 6 4 4, .mu 2 4 2, .iv 2 4, .mu 4 1 1, .mu 1 2 1, .iv 6 2,
    .mu 2 0 4, .mu 4 6 4, .mu 4 0 4, .mu 4 2 2, .iv 7 4, .mu 4 0 6, .mu 6 7 6, .mu 6 0 6,
    .mu 6 4 4, .iv 1 6, .mu 6 0 7, .mu 7 1 1, .mu 1 0 1, .mu 1 6 1, .mu 2 5 5, .mu 4 1 1,
    .mu 5 1 4, .mu 4 1 1, .mu 1 1 1, .iv 5 4, .mu 1 4 1, .iv 1 4, .mu 4 2 2, .mu 2 1 1,
    .mu 0 3 0, .mu 0 3 0]

theorem witness37 : ∃ z x : J, z ^ 37 = 1 ∧ z ≠ 1 ∧ x * z * x⁻¹ = z ^ 8 ∧
    Module.finrank (ZMod 2) (rowFix (φ z)) = 4 :=
  witness_of (prog := prog37) (P := fixP37) (Pi := fixPi37) (Rc := fixR37) (o1 := 0) (o2 := 1) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) [1, -2, -2, -2, -2, -2, -2] [2] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
    ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
    ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)

@[expose] def prog43 : List Instr :=
  [.mu 1 2 0, .mu 0 2 1, .mu 0 1 3, .mu 1 2 2, .mu 3 3 3, .mu 3 2 3, .pwr 3 3 3, .mu 0 0 0,
    .mu 0 2 2, .pwr 6 2 2, .mu 1 1 1, .mu 0 1 1, .pwr 26 1 4, .mu 0 4 4, .iv 4 5, .mu 2 4 2,
    .mu 5 2 2, .pwr 33 1 1, .pwr 11 0 0, .mu 1 0 0, .iv 0 1, .mu 3 0 0, .mu 1 0 0]

theorem witness43 : ∃ z x : J, z ^ 43 = 1 ∧ z ≠ 1 ∧ x * z * x⁻¹ = z ^ 22 ∧
    Module.finrank (ZMod 2) (rowFix (φ z)) = 0 :=
  witness_of (prog := prog43) (P := fixP43) (Pi := fixPi43) (Rc := fixR43) (o1 := 2) (o2 := 0) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) [1, 2, 1, -2] [1, 2] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
    ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
    ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)

end CFSG.LeanEval.Ore.Cyclic.J4Wit
