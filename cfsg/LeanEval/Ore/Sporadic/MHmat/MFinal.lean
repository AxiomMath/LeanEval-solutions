module

public import LeanEval.Ore.Sporadic.MHmat.MEval

/-!
# M H-Hmat (HH-5′): `H_Hmat` from the per-class data, against a parameter `Co1Inputs`
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M

open CFSG.Blueprint CFSG.Monster.Generated CFSG.LeanEval.Ore.Sporadic.Local.XCalc

/-- the data of one Co1 class `i`: a commutator word with `covered`, and a kernel-checked conjugacy to the representative -/
structure ClassData {N : ℕ} (C : Co1Inputs N) (i : Fin N) where
  x : SW 2
  y : SW 2
  covered : ∀ v ∈ xdataM0.E, xdataM0.eval (XData.wordC x y) * v ∈ commutatorSet Gmat
  repW : List ℕ
  tw : List ℕ
  conj_check : wordL24 (tw ++ flatM (XData.wordC x y) ++ invW24 tw) = wordL24 repW
  hrep : C.rep i = evalWordCo1 repW

/-- `IsConj` in `Co1` from a row-bitmask identity against a given representative matrix -/
theorem isConj_of_rows (W tw R : List ℕ) (r : NativeSporadic.Co1)
    (hr : (r : Matrix (Fin 24) (Fin 24) (ZMod 2)) = bitM24 R)
    (h : wordL24 (tw ++ W ++ invW24 tw) = R) : IsConj (evalWordCo1 W) r := by
  refine isConj_iff.2 ⟨evalWordCo1 tw, ?_⟩
  have e : evalWordCo1 tw * evalWordCo1 W * (evalWordCo1 tw)⁻¹ =
      evalWordCo1 (tw ++ W ++ invW24 tw) := by
    rw [evalWordCo1_append, evalWordCo1_append, evalWordCo1_invW24]
  rw [e]
  apply epsC_injective
  apply Units.ext
  show ((evalWordCo1 (tw ++ W ++ invW24 tw) : NativeSporadic.Co1) : Matrix (Fin 24) (Fin 24) (ZMod 2)) =
    (r : Matrix (Fin 24) (Fin 24) (ZMod 2))
  have := coe_epsC_eval (tw ++ W ++ invW24 tw)
  rw [hr, ← h]
  exact this

/-- the data of one Co1 class `i`, with the representative given by its row bitmasks -/
structure ClassDataR {N : ℕ} (C : Co1Inputs N) (i : Fin N) (R : List ℕ) where
  x : SW 2
  y : SW 2
  covered : ∀ v ∈ xdataM0.E, xdataM0.eval (XData.wordC x y) * v ∈ commutatorSet Gmat
  tw : List ℕ
  conj_check : wordL24 (tw ++ flatM (XData.wordC x y) ++ invW24 tw) = R
  hrep : (C.rep i : Matrix (Fin 24) (Fin 24) (ZMod 2)) = bitM24 R

/-- **H_Hmat** (row-bitmask form): the representative matrices are given by lists `R i`. -/
theorem H_Hmat_final_rows {N : ℕ} (C : Co1Inputs N) (R : Fin N → List ℕ)
    (D : ∀ i, ClassDataR C i (R i)) :
    ∀ g : HmatG, (g : Gmat) ∈ commutatorSet Gmat :=
  H_Hmat_of_classes C (fun i => (D i).x) (fun i => (D i).y)
    (fun i => ⟨eval_memM _, by
      rw [thetaM_eval]
      exact isConj_of_rows _ (D i).tw (R i) (C.rep i) (D i).hrep (D i).conj_check⟩)
    (fun i => (D i).covered)

/-- **H_Hmat.** Every element of `Hmat = 2^{1+24}.Co1` is a commutator of `Gmat`. -/
theorem H_Hmat_final {N : ℕ} (C : Co1Inputs N) (D : ∀ i, ClassData C i) :
    ∀ g : HmatG, (g : Gmat) ∈ commutatorSet Gmat :=
  H_Hmat_of_classes C (fun i => (D i).x) (fun i => (D i).y)
    (fun i => by
      obtain ⟨hm, hc⟩ := theta_conj_of_check (D i).x (D i).y (D i).tw (D i).repW (D i).conj_check
      exact ⟨hm, by rw [(D i).hrep]; exact hc⟩)
    (fun i => (D i).covered)

end CFSG.LeanEval.Ore.M
