module

public import LeanEval.Ore.Sporadic.CertKitBig.SplitW

/-!
# CertKitBig: heavy candidates

`Cfg.clsT_of_sub_zero`: a candidate whose `sub` vanishes passes the `hcls` test (used for heavy
candidates, whose `sub = 0` is itself proved by chunks over the next level with `Cfg.sub_zero_of_chunks`).
-/

public section

namespace CFSG.LeanEval.Ore.CertKitBig

variable {n m : ℕ} {X : Type}

/-- If the subtree count vanishes, the class test `clsT` holds. -/
theorem Cfg.clsT_of_sub_zero (c : Cfg n m X) (A : ℕ → List ℕ) (i : ℕ) (t : X)
    (h : c.sub (m - 1 - i) (i + 1) t = 0) : c.clsT A i t = true := by
  unfold Cfg.clsT
  simp [h]

end CFSG.LeanEval.Ore.CertKitBig
