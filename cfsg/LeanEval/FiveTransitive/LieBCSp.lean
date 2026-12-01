module

public import LeanEval.FiveTransitive.LieBCCC
public import LeanEval.FiveTransitive.LieBCSpClass
public import LeanEval.FiveTransitive.LieCIndex

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Equiv MulAction CFSG.Open

theorem card_conj_equiv' {G H : Type} [Group G] [Group H] (e : G ≃* H) (g : H) :
    Nat.card {h : G // IsConj (e.symm g) h} = Nat.card {h : H // IsConj g h} := by
  refine Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun h => ?_)
  constructor
  · intro hh
    obtain ⟨c, hc⟩ := isConj_iff.mp hh
    refine isConj_iff.mpr ⟨e c, ?_⟩
    have := congrArg e hc
    rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply] at this
    exact this
  · rintro hh
    obtain ⟨c, hc⟩ := isConj_iff.mp hh
    refine isConj_iff.mpr ⟨e.symm c, ?_⟩
    apply e.injective
    simpa using hc

/-- **(b) for `PSp(2n,Q)`, `Q` odd.** Every proper subgroup has index at least `Q^n + 3`, from
`psp_index_lower_odd` (Heisenberg radical orbit bound, `LieCIface.lean`).  For `Q` even see
`SocleSetup.not_psp_even` (LieCEvenSmall.lean). -/
theorem psp_index_lower {G : Type} [Group G] [Finite G] {n p f : ℕ}
    (hmodel : StatedClassicalModel G .PSp n p f) (hp2 : p ≠ 2) (H : Subgroup G) (hH : H ≠ ⊤) :
    (p ^ f) ^ n + 3 ≤ H.index := by
  · have h1 := psp_index_lower_odd hmodel hp2 H hH
    have hn : 2 ≤ n := hmodel.1.2.2.1
    have hp : p.Prime := hmodel.1.1
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hf : 1 ≤ f := hmodel.1.2.1
    have hq : 3 ≤ p ^ f := hp3.trans (Nat.le_self_pow (by omega) p)
    have h3 : 3 ≤ (p ^ f) ^ (n - 1) := by
      calc 3 ≤ p ^ f := hq
        _ = (p ^ f) ^ 1 := (pow_one _).symm
        _ ≤ (p ^ f) ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- **Node LIE, `PSp(2n, q)`**, reduced to `psp_index_lower` (open), the transvection class bound
(proved) and node CC. -/
theorem SocleSetup.not_psp {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N) {n p f : ℕ}
    (hmodel : StatedClassicalModel N .PSp n p f) (hp2 : p ≠ 2) : False := by
  have hmodel' := hmodel
  obtain ⟨hadm, K, _, hfin, hK, ⟨e⟩⟩ := hmodel'
  have hn : 2 ≤ n := hadm.2.2.1
  obtain ⟨g0, hg0, hc0⟩ := SpClass.psp_class (K := K) (n := n) (by omega)
  have hQ : 0 < (p ^ f) ^ n := by
    have : 0 < p ^ f := pow_pos hadm.1.pos _
    positivity
  refine h.false_of_class_index ((p ^ f) ^ (2 * n)) ((p ^ f) ^ n + 3) (e.symm g0)
    (fun h1 => hg0 (by simpa using h1)) ?_ (fun H hH => psp_index_lower hmodel hp2 H hH) ?_
  · rw [card_conj_equiv', ← hK]; exact hc0
  · have : (p ^ f) ^ (2 * n) = (p ^ f) ^ n * (p ^ f) ^ n := by rw [two_mul, pow_add]
    rw [this]
    have e1 : (p ^ f) ^ n + 3 - 2 = (p ^ f) ^ n + 1 := by omega
    have e2 : (p ^ f) ^ n + 3 - 3 = (p ^ f) ^ n := by omega
    rw [e1, e2]
    nlinarith

end CFSG.Applications.LeanEval.FiveTransitive
