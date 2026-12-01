module

public import CFSG.Certificates.Kernel.SporSch.TitsEnum5Sound
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Tits group: definitions for the generated-chain certificates

`e5abc`, the five-level enumeration check `e5ab` restricted to a fixed third coordinate, and
the helper lemmas `strictB_eq''`, `e5ab_of` relating it to the full check; used by `Tits.GenR`
and the `Tits.Cert*` chain certificates.
-/

public section

namespace CFSG.LeanEval.Ore.Tits.GenR

open CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KS.SporSch

/-- `e5ab` restricted to the third coordinate `c`. -/
@[expose] noncomputable def e5abc (n nw : Nat) (LR TR : Nat → Nat)
    (Q : Nat → Nat → Nat → Nat → Nat → Nat → Bool) (a b c : Nat) : Bool :=
  strictB (rcnt (LR 1)) (fun c1 => strictB (rcnt (LR 2)) (fun c2 =>
  strictB (rcnt (LR 3)) (fun c3 => strictB (rcnt (LR 4)) (fun c4 =>
  strictB (trAt n nw LR TR 0 a) (fun t0 => strictB (trAt n nw LR TR 1 b) (fun t1 =>
  strictB (Nat.add (Nat.mul a c1) b) (fun k1 =>
  strictB (trAt n nw LR TR 2 c) (fun t2 =>
  strictB (Nat.add (Nat.mul k1 c2) c) (fun k2 =>
  allN c3 (fun d => strictB (trAt n nw LR TR 3 d) (fun t3 =>
  strictB (Nat.add (Nat.mul k2 c3) d) (fun k3 =>
  allN c4 (fun e => strictB (trAt n nw LR TR 4 e) (fun t4 =>
    Q (Nat.add (Nat.mul k3 c4) e) t0 t1 t2 t3 t4))))))))))))))

theorem strictB_eq'' (y : Nat) (k : Nat → Bool) : strictB y k = k y := by
  cases y <;> rfl

theorem e5ab_of {n nw : Nat} {LR TR : Nat → Nat}
    {Q : Nat → Nat → Nat → Nat → Nat → Nat → Bool} {a b c2 : Nat} (hc : rcnt (LR 2) = c2)
    (h : ∀ c < c2, e5abc n nw LR TR Q a b c = true) : e5ab n nw LR TR Q a b = true := by
  unfold e5ab
  simp only [strictB_eq'']
  rw [hc]
  refine allN_of_forall fun c hc' => ?_
  have := h c hc'
  unfold e5abc at this
  simp only [strictB_eq''] at this
  rw [hc] at this
  simpa only [strictB_eq''] using this

end CFSG.LeanEval.Ore.Tits.GenR
