module

public import LeanEval.Ore.Sporadic.M3B.Syl.HcL1
public import LeanEval.Ore.Sporadic.M3B.Syl.HcL2
public import LeanEval.Ore.Sporadic.M3B.Syl.HcL3
public import LeanEval.Ore.Sporadic.M3B.Syl.HcL4
public import LeanEval.Ore.Sporadic.M3B.Syl.HcL5
public import LeanEval.Ore.Sporadic.M3B.OrderA.Step

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix

@[expose] def wlT : List (List ℕ) := wlT1 ++ wlT2 ++ wlT3 ++ wlT4 ++ wlT5
@[expose] def liT : List (ℕ × ℕ) := liT1 ++ liT2 ++ liT3 ++ liT4 ++ liT5
@[expose] def letMT : List ℕ := liT.map Prod.fst
@[expose] def invMT : List ℕ := liT.map Prod.snd
@[expose] noncomputable def gT : ℕ → GL (Fin 12) (ZMod 3) := nextG g0 wlT

theorem liT_eq : wlT.map (fun w => pk 128 3 12 (cM 128 (1 : Matrix (Fin 12) (Fin 12) (ZMod 3))) letM0 invM0 w) = liT := by
  simp only [wlT, liT, List.map_append, liT1_eq, liT2_eq, liT3_eq, liT4_eq, liT5_eq]

theorem hwT : ∀ w ∈ wlT, ∀ c ∈ w, c / 2 < 3 := by decide +kernel
theorem wlT_len : wlT.length = 14 := by decide +kernel

theorem hletT : ∀ l < 14, letMT.getD l 0 = cM 128 ((gT l : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) ∧
    invMT.getD l 0 = cM 128 (((gT l)⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) := by
  intro l hl
  have h := pk_next (D := 128) (p := 3) (d := 12) (by norm_num) (by norm_num) g0 3 letM0 invM0 hlet0 hinv0 wlT hwT
  rw [wlT_len] at h
  have e1 : (wlT.map fun w => (pk 128 3 12 (cM 128 (1 : Matrix (Fin 12) (Fin 12) (ZMod 3))) letM0 invM0 w).1) = letMT := by
    show _ = liT.map Prod.fst
    rw [← liT_eq, List.map_map]; rfl
  have e2 : (wlT.map fun w => (pk 128 3 12 (cM 128 (1 : Matrix (Fin 12) (Fin 12) (ZMod 3))) letM0 invM0 w).2) = invMT := by
    show _ = liT.map Prod.snd
    rw [← liT_eq, List.map_map]; rfl
  rw [e1] at h
  rw [e2] at h
  exact ⟨h.1 l hl, h.2 l hl⟩
end CFSG.LeanEval.Ore.M3B
