module

public import LeanEval.Ore.Sporadic.HeC.Hook
public import LeanEval.Ore.Sporadic.HeC.Fin.Data
public import LeanEval.Ore.Sporadic.HeC.FinalLem
public import LeanEval.Ore.Sporadic.HeC.Cls

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CFSG.LeanEval.Ore.HeC

open Equiv CFSG.LeanEval.Ore.CertKitBig

@[expose] def csN (k : ℕ) : List PA := CSL.getD k []
@[expose] def xsN (k : ℕ) : List PA := XSL.getD k []
@[expose] def ysN (k : ℕ) : List PA := YSL.getD k []
@[expose] def frcN (k : ℕ) (i : ℕ) : Option (ℕ × ℕ) := (FRCL.getD k []).getD i none
@[expose] def ordN (k : ℕ) : ℕ := ORDVL.getD k 0
@[expose] def AN (k i : ℕ) : List ℕ := (AL.getD k []).getD i []
@[expose] def FXN (k : ℕ) : List (ℕ × List ℕ) := FXL.getD k []

/-- the per-class Boolean facts -/
@[expose] noncomputable def PreB (k : ℕ) : Bool :=
  validB DH (csN k) && validB DH (xsN k) && validB DH (ysN k) &&
    baseB DH (csN k) (commCode (xsN k) (ysN k)) && neB DH (csN k) (NEL.getD k 0) &&
    ordB DH (csN k) (ordN k) && frcB DH (csN k) (FRCL.getD k []) && fxB DH (csN k) (FXN k)

theorem PreB_spec {k : ℕ} (h : PreB k = true) :
    validB DH (csN k) = true ∧ validB DH (xsN k) = true ∧ validB DH (ysN k) = true ∧
    baseB DH (csN k) (commCode (xsN k) (ysN k)) = true ∧ neB DH (csN k) (NEL.getD k 0) = true ∧
    ordB DH (csN k) (ordN k) = true ∧ frcB DH (csN k) (FRCL.getD k []) = true ∧
    fxB DH (csN k) (FXN k) = true := by
  unfold PreB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

@[expose] noncomputable def cntOK (q : ℕ × ℕ × ℕ × ℕ) : Bool :=
  cntG DH labH (csN q.1) q.2.2.1 q.2.2.2 != cntG DH labH (csN q.2.1) q.2.2.1 q.2.2.2

/-- the search configuration of the pair of classes `j, k` -/
@[expose] noncomputable def cfgP (j k : ℕ) : Cfg 2058 5 (List PA) :=
  cfgG DH labH posH ORDG FXSG (mkFX (FXN j) (FXN k)) (frcN j) (csN j) (csN k)


end CFSG.LeanEval.Ore.HeC
