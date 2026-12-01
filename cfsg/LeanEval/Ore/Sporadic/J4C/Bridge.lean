module

public import LeanEval.Ore.Sporadic.J4C.PtsCheck

/-!
# J4-3A: the action of `⟨c1, c2⟩ ≤ C(cE)` on the 1980 points, as a hom `ρ : Γ →* Perm (Fin 1980)`
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.J4C

open CFSG.Sporadic.J4 CFSG.Sporadic.J4.Native CFSG.Sporadic.J4.QT CFSG.Sporadic.J4.QT2A
open CFSG.Quasithin.J4M2 CFSG.KC.J4Q CFSG.KD.J4Q CFSG.KC.J4FixCE CFSG.KD.J4FixCE
open CertificateChecks.KernelJ4Q CertificateChecks.KernelJ4Count.FixCE
open CFSG.Sporadic.SmallF2 (toVecD)
open Pointwise

@[expose] noncomputable def ptV (i : Nat) : Row := toRow (toVecD 112 (pt i))

theorem pt_lt (i : Nat) : pt i < 2 ^ 112 := Nat.mod_lt _ (by positivity)

theorem key_eq : ∀ i < 1980, ap11 KT (key (pt i)) = i := by
  intro i hi
  have h := key_inj
  rw [List.all_eq_true] at h
  have := h i (List.mem_range.2 hi)
  simpa using this

theorem ptV_inj {i j : Nat} (hi : i < 1980) (hj : j < 1980) (h : ptV i = ptV j) : i = j := by
  have h1 : toVecD 112 (pt i) = toVecD 112 (pt j) := h
  have h2 := CFSG.Sporadic.SmallF2.toVecD_injective (pt_lt i) (pt_lt j) h1
  rw [← key_eq i hi, ← key_eq j hj, h2]

theorem link_apply {h : J} {m : Nat} (hh : PR h m) {F : Nat} (hl : linkOK m F = true) {i : Nat}
    (hi : i < 1980) : h⁻¹ • ptV i = ptV (ap11 F i) := by
  rw [linkOK, List.all_eq_true] at hl
  have := hl i (List.mem_range.2 hi)
  have e : vecJ rm (pt i) m = pt (ap11 F i) := by simpa using this
  have := inv_smul_PR hh (pt_lt i)
  rw [e] at this
  exact this

theorem tab_lt {F Fi : Nat} (h : tabOK F Fi = true) {i : Nat} (hi : i < 1980) : ap11 F i < 1980 := by
  rw [tabOK, List.all_eq_true] at h
  have := h i (List.mem_range.2 hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1

end CFSG.LeanEval.Ore.J4C
