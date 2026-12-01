module

public import LeanEval.Ore.Sporadic.MHmat.MFinal
public import LeanEval.Ore.Sporadic.Co1.Export

/-!
# M H-Hmat: instantiation against the Co1 export

The Co1 export's representative `co1Rep i` has matrix `rowsMatrix 24 (co1RepEx i).rows` (computed structurally
by packed matrix arithmetic), so the per-class conjugacy certificate compares `wordL24 (…)` with
`repRows i := ((co1RepEx i).rows).toList` — no flat word of up to 218k letters is ever evaluated.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M

open CFSG.Blueprint CFSG.LeanEval.Ore.Co1S CFSG.Sporadic.Co1Block CFSG.Sporadic.Co1Schreier
  CFSG.Monster.Generated

/-- the row bitmasks of the `i`-th Co1 representative -/
@[expose] noncomputable def repRows (i : Fin 101) : List ℕ := ((co1RepEx i).rows).toList

/-- `co1Rep` in the native `Co1` -/
@[expose] noncomputable def co1RepN (i : Fin 101) : NativeSporadic.Co1 := co1Rep i

theorem co1Rep_matrix (i : Fin 101) :
    (co1RepN i : Matrix (Fin 24) (Fin 24) (ZMod 2)) = bitM24 (repRows i) := by
  have h := co1MatEquiv_val (co1MatEquiv.symm (co1RepEx i).g)
  rw [MulEquiv.apply_symm_apply] at h
  have h2 := (Ex.mrep (co1RepEx i))
  unfold MRep at h2
  show _ = _
  rw [repRows, ← rowsMatrix_bitM24, h2]
  exact h.symm

/-- the Co1 inputs from the export -/
@[expose] noncomputable def co1Inputs : Co1Inputs 101 := ⟨co1RepN, co1_conj_cover⟩

/-- **H_Hmat** against the Co1 export: every element of `Hmat` is a commutator, given the 101 class data. -/
theorem H_Hmat_Co1 (D : ∀ i : Fin 101, ClassDataR co1Inputs i (repRows i)) :
    ∀ g : HmatG, (g : Gmat) ∈ commutatorSet Gmat :=
  H_Hmat_final_rows co1Inputs repRows D

end CFSG.LeanEval.Ore.M
