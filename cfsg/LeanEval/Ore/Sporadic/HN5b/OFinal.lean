module

public import LeanEval.Ore.Sporadic.HN5b.OStab3
public import LeanEval.Ore.Sporadic.HN5b.OFix
public import LeanEval.Ore.Sporadic.HN5b.OConj2
public import LeanEval.Ore.Sporadic.HN5b.KpCard2
public import LeanEval.Ore.Sporadic.Fusion.Cert

/-!
# HN-5b: `|C_JH(rep5b)| ≤ 500000`

Fusion through `Kp = 2.HS.2 = Stab(lane 0)` of the `1539000`-point action on `Ω₂`:
`F = 250` fixed lanes, `|Kp| = 177408000`, `|C_Kp(x)| ≤ 2000` for the fusing class of `x`.
`250 · 177408000 = 500000 · (177408000 / 2000)`.
-/

public section

namespace HN5b

open CFSG.Sporadic.HNSchreier

theorem card_Kp : Nat.card Kp = 177408000 := by
  rw [Kp_eq_stab, card_stab]

theorem cent_5b_JH : Nat.card (Subgroup.centralizer {ev rep5bw}) ≤ 500000 := by
  haveI : Finite JH := Nat.finite_of_card_ne_zero (by rw [card_JH]; norm_num)
  haveI := omega_trans
  refine CFSG.LeanEval.Ore.card_centralizer_le (G := JH) Kp (ev rep5bw) (ι := Unit)
    (fun _ => kev xw) (fun _ => 2000) (fun _ => x_conj_proof) (fun i j h => absurd (Subsingleton.elim i j) h)
    (fun _ => x_cent) (X := Fin 1539000) lane0 Kp_eq_stab.symm 250 500000 fix_5b.le ?_ ?_
  · simp [card_Kp]
  · simp [card_Kp]

end HN5b
