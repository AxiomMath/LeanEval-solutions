module

public import LeanEval.Ore.Sporadic.HN5b.OData
public import LeanEval.Ore.Sporadic.HN5b.OChk
public import CFSG.Sporadic.HNSchreier.Seeds
public import Certificates.Kernel.SporSch.HN.Seeds2106

/-! The corpus matrices `matA`, `matB` (decoded from the ATLAS seed strings) are the packed matrices `Om.mats`. -/

public section

set_option maxRecDepth 400000

namespace Om

open CFSG.Sporadic.HNSchreier CFSG.Sporadic.HNSchreier.Native CFSG.Sporadic.He.Native
open CertificateChecks.KernelSporSch CertificateChecks.KernelSporSch.HNSeeds CFSG.KS.SporSch

theorem lanesA : (List.range 133).all (fun j => (List.range 133).all fun l =>
    lane5 (sl 0 j) l == ent Om.mats 0 j l) = true := by
  decide +kernel

theorem lanesB : (List.range 133).all (fun j => (List.range 133).all fun l =>
    lane5 (sl 1 j) l == ent Om.mats 1 j l) = true := by
  decide +kernel

theorem matA_ent (j l : Fin 133) : matA j l = ((ent Om.mats 0 j.val l.val : ℕ) : ZMod 5) := by
  rw [← toMat_rowsA, toMat_apply, rowsA_eq, rows5_get _ j.2 l.2]
  have h := lanesA
  rw [List.all_eq_true] at h
  have h2 := h j.val (List.mem_range.2 j.2)
  rw [List.all_eq_true] at h2
  have h3 := h2 l.val (List.mem_range.2 l.2)
  rw [beq_iff_eq] at h3
  rw [h3]

theorem matB_ent (j l : Fin 133) : matB j l = ((ent Om.mats 1 j.val l.val : ℕ) : ZMod 5) := by
  rw [← toMat_rowsB, toMat_apply, rowsB_eq, rows5_get _ j.2 l.2]
  have h := lanesB
  rw [List.all_eq_true] at h
  have h2 := h j.val (List.mem_range.2 j.2)
  rw [List.all_eq_true] at h2
  have h3 := h2 l.val (List.mem_range.2 l.2)
  rw [beq_iff_eq] at h3
  rw [h3]

end Om
