module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Y
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Defs
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Final.HRc0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Final.HRc4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Final.HRh0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Final.HRh3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Final.HA0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Final.HA1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Final.HA2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Final.HA3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Final.HA4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Final.HA5

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_hY : ∀ i < 6, ∀ y ∈ C9dR_Ys i, chkY C9dR_cs y i = true := by
  intro i hi y hy
  have := List.all_eq_true.1 C9dR_hY_bool i (List.mem_range.2 hi)
  exact List.all_eq_true.1 this y hy

theorem C9dR_hFo : ∀ i < 6, forestGo 306936 (C9dR_Ys i).length
    (fun j v => (Fi24Tables.pathR fi24_checks).ev ((C9dR_Ys i).getD j []) v) (C9dR_R i) (C9dR_Fo i) = true := by
  intro i hi
  exact List.all_eq_true.1 C9dR_hFo_bool i (List.mem_range.2 hi)

theorem C9dR_hRc : ∀ i < 6, ∀ r ∈ C9dR_Rc i, RepOK C9dR_cfg i r := by
  intro i hi r hr
  interval_cases i
  · exact C9dR_hRc0 r hr
  · simp [C9dR_Rc] at hr
  · simp [C9dR_Rc] at hr
  · simp [C9dR_Rc] at hr
  · exact C9dR_hRc4 r hr
  · simp [C9dR_Rc] at hr

theorem C9dR_hRh : ∀ i < 6, ∀ r ∈ C9dR_Rh i, RepOK C9dR_cfg i r := by
  intro i hi r hr
  interval_cases i
  · exact C9dR_hRh0 r hr
  · simp [C9dR_Rh] at hr
  · simp [C9dR_Rh] at hr
  · exact C9dR_hRh3 r hr
  · simp [C9dR_Rh] at hr
  · simp [C9dR_Rh] at hr

theorem C9dR_hR : ∀ i < 6, ∀ r ∈ C9dR_R i, RepOK C9dR_cfg i r := by
  intro i hi r hr
  rcases List.mem_append.1 hr with h | h
  · exact C9dR_hRc i hi r h
  · exact C9dR_hRh i hi r h

theorem C9dR_hA : ∀ i < 6, ∀ t ∈ C9dR_cfg.Ts i C9dR_cfg.E.idC, C9dR_cfg.E.dg t i ∈ C9dR_A i ∨ C9dR_cfg.condK i C9dR_cfg.E.idC t = false ∨
    C9dR_cfg.sub (6 - 1 - i) (i + 1) t = 0 ∨ C9dR_cfg.E.dg t i ∈ C9dR_R i ++ (C9dR_Fo i).map (fun e => e.1) := by
  intro i hi
  interval_cases i
  · exact C9dR_hA0
  · exact C9dR_hA1
  · exact C9dR_hA2
  · exact C9dR_hA3
  · exact C9dR_hA4
  · exact C9dR_hA5

end CFSG.LeanEval.Ore.Fi24S
