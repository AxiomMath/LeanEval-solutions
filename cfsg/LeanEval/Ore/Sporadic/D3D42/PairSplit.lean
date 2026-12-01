module

public import LeanEval.Ore.Sporadic.D3D42.ClassSplit

public section

namespace CFSG.LeanEval.Ore.CertKit

namespace CertData

variable (D : CertData)

/-- the summand of `pairOK` at the top level for the transversal `t`. -/
@[expose] def pairT (j k t : ℕ) : ℕ :=
  if (D.cfgK j k).condK 0 D.E.idC t then (D.cfgK j k).sub (D.m - 1) 1 (D.E.mc D.E.idC t) else 0

theorem pairOK_of_chunks (hm : D.m = D.m - 1 + 1) (j k : ℕ) (s : ℕ) (hs : 0 < s)
    (h : ∀ c, ((((D.cfgK j k).Ts 0).drop (s * c)).take s).all (fun t => D.pairT j k t == 0) = true) :
    D.pairOK j k = true := by
  have h0 := all_of_chunks _ _ s hs h
  unfold pairOK
  have e : (D.cfgK j k).sub D.m 0 D.E.idC = (D.cfgK j k).sub (D.m - 1 + 1) 0 D.E.idC :=
    congrArg (fun r => (D.cfgK j k).sub r 0 D.E.idC) hm
  rw [e]
  simp only [Cfg.sub]
  rw [List.all_eq_true] at h0
  have : (((D.cfgK j k).Ts 0).map (fun t => if (D.cfgK j k).condK 0 D.E.idC t then
      (D.cfgK j k).sub (D.m - 1) 1 (D.E.mc D.E.idC t) else 0)).sum = 0 := by
    rw [List.sum_eq_zero_iff]
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    have := h0 t ht
    simpa [pairT] using this
  exact beq_iff_eq.2 this

end CertData

end CFSG.LeanEval.Ore.CertKit
