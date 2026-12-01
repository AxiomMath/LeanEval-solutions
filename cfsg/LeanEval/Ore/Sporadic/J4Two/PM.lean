module

public import LeanEval.Ore.Sporadic.J4Two.ChkL
public import LeanEval.Ore.Sporadic.J4Two.ChkS
public import LeanEval.Ore.Sporadic.J4Two.ChkC
public import LeanEval.Ore.Sporadic.J4Two.ChkI
public import LeanEval.Ore.Sporadic.J4Two.ChkY
public import LeanEval.Ore.Sporadic.J4Two.ChkB
public import Certificates.Kernel.J4Count.StarsBase2

/-!
# J4-2: the Sylow 2-subgroup `P_M` of `M24`
-/

public section

namespace CFSG.LeanEval.Ore.J4Two

open CFSG.Sporadic.J4 CFSG.Sporadic.J4.QT CertificateChecks.KernelJ4Count.Stars

/-- the `j`-th generator of `P_M` as an element of `Hj` -/
@[expose] noncomputable def gH (j : Nat) : Hj :=
  ⟨wordProd xJ (dw (gwords.getD j [])), wordProd_mem_Hj (dw_letters _)⟩

/-- its `M24`-image -/
@[expose] noncomputable def gP (j : Nat) : Equiv.Perm (Fin 24) := starHom (gH j)

theorem tl_gP (j : Nat) : tl (gP j) = Gtab j := starHom_word _ (dw_letters _)

/-- the Sylow 2-subgroup of `M24` -/
@[expose] noncomputable def PM : Subgroup (Equiv.Perm (Fin 24)) :=
  Subgroup.closure {gP 0, gP 1, gP 2, gP 3}

theorem gP_mem_range (j : Nat) : gP j ∈ starHom.range := ⟨gH j, rfl⟩

theorem PM_le_range : PM ≤ starHom.range := by
  rw [PM, Subgroup.closure_le]
  rintro _ (rfl | rfl | rfl | rfl) <;> exact gP_mem_range _

theorem tl_prodG (w : List Nat) : tl ((w.map gP).prod) = prodG w := by
  induction w with
  | nil => simp [prodG, tl_one]
  | cons j w ih => simp only [List.map_cons, List.prod_cons, tl_mul, ih, tl_gP, prodG, List.foldr_cons]

theorem gP_mem_PM {j : Nat} (hj : j < 4) : gP j ∈ PM := by
  apply Subgroup.subset_closure
  interval_cases j <;> simp

theorem prod_mem_PM {w : List Nat} (hw : ∀ j ∈ w, j < 4) : (w.map gP).prod ∈ PM := by
  induction w with
  | nil => simp [PM.one_mem]
  | cons j w ih =>
    simp only [List.map_cons, List.prod_cons]
    exact PM.mul_mem (gP_mem_PM (hw j (List.mem_cons_self ..)))
      (ih fun j' h => hw j' (List.mem_cons_of_mem _ h))

theorem all_of {n : Nat} {p : Nat → Bool} (h : (List.range n).all p = true) {k : Nat} (hk : k < n) :
    p k = true := by
  rw [List.all_eq_true] at h
  exact h k (List.mem_range.2 hk)

end CFSG.LeanEval.Ore.J4Two
