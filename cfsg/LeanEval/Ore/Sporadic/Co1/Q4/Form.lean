module

public import LeanEval.Ore.Sporadic.Co1.Fast
public import CFSG.Sporadic.Co1.Module.FormsBase1

/-!
# The invariant quadratic form in the kernel, and the refined vector type `typ4`

`q₀` (corpus) is the unique nonzero `GA`-invariant quadratic form on `F₂²⁴`; `q₀ w = 1` iff `w` has Leech type `3`.
`typ4V w ∈ {0, 2, 3, 4}` refines the 3-valued `typV` (types 3 and 4 were merged).
`qBitN v` computes `q₀ (toVecD 24 v)` on packed vectors.
-/

public section

namespace CFSG.LeanEval.Ore.Co1S

open CFSG.KC.Co1BBound CFSG.KC.M1F2 CFSG.KC.Co1BSpin CFSG.KC.Co1F2 CFSG.Sporadic.SmallF2.Native
  CFSG.HardMathSupport.Dickson.I271.TabCo1 CertificateChecks.KernelCo1B
  CFSG.Sporadic.SmallF2 CFSG.Sporadic.Co1Schreier CFSG.Sporadic.Co1Block CFSG.Sporadic.Co1.Module Matrix

/-- packed `Qmᵀ` (row `k` = column `k` of `Qm`) -/
@[expose] def qP : Nat := 37482097814749301159249867368042795440842406132429357232014911893444797220581226990641600204833919272498913630480285585731235185247962078487136988820995045872134599768801280

@[expose] def par24 (y : Nat) : Bool := (List.range 24).foldl (fun a j => xor a (y.testBit j)) false

/-- the quadratic form of a packed vector -/
@[expose] noncomputable def qBitN (v : Nat) : Bool := par24 (v &&& CFSG.KC.M1F2.vmF 24 qP v)

theorem unpack_qP : unpackR 24 qP = transposeRows 24 qRows := by decide +kernel

theorem toVecD_vmF_qP (v : Nat) :
    toVecD 24 (vmF 24 qP v) = Qm *ᵥ toVecD 24 v := by
  rw [← CFSG.KC.F2W.vecMulN_unpackR, unpack_qP]
  exact (rowsMatrix_mulVec 24 qRows v).symm

theorem foldl_par (y : Nat) : ∀ (n : Nat) (b : Bool),
    (if (List.range n).foldl (fun a j => xor a (y.testBit j)) b then (1 : ZMod 2) else 0) =
      (if b then 1 else 0) + ∑ j ∈ Finset.range n, (if y.testBit j then (1 : ZMod 2) else 0)
  | 0, b => by cases b <;> simp
  | n + 1, b => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ,
      ← add_assoc, ← foldl_par y n b]
    cases (List.range n).foldl (fun a j => xor a (y.testBit j)) b <;> cases y.testBit n <;> decide

theorem dot_toVecD (a b : Nat) :
    toVecD 24 a ⬝ᵥ toVecD 24 b = if par24 (a &&& b) then 1 else 0 := by
  have h := foldl_par (a &&& b) 24 false
  unfold par24
  rw [h, if_neg Bool.false_ne_true, zero_add, dotProduct]
  rw [← Fin.sum_univ_eq_sum_range (fun j => if (a &&& b).testBit j then (1 : ZMod 2) else 0) 24]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [toVecD_apply, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> simp

theorem qBitN_iff (v : Nat) : qBitN v = true ↔ q₀ (toVecD 24 v) = 1 := by
  have h : q₀ (toVecD 24 v) = if qBitN v then 1 else 0 := by
    unfold q₀ qBitN
    rw [← toVecD_vmF_qP, dot_toVecD]
  rw [h]
  cases qBitN v <;> simp

theorem q₀_mulVec_GA {g : GL24} (hg : g ∈ GA) (w : Fin 24 → ZMod 2) :
    q₀ (((g : GL24) : Matrix (Fin 24) (Fin 24) (ZMod 2)) *ᵥ w) = q₀ w := by
  have := q₀_smul (⟨g, hg⟩ : Jmat) w
  rwa [CFSG.Sporadic.Co1.Module.smul_eq_mulVec] at this

/-- the refined vector type: `0`, `2` (certificate vectors), `3` (`q₀ = 1`), `4` -/
@[expose] noncomputable def typ4V (w : Fin 24 → ZMod 2) : ℕ :=
  if typV w = 3 then (if q₀ w = 1 then 3 else 4) else typV w

theorem typ4V_mulVec {g : GL24} (hg : g ∈ GA) (w : Fin 24 → ZMod 2) :
    typ4V (((g : GL24) : Matrix (Fin 24) (Fin 24) (ZMod 2)) *ᵥ w) = typ4V w := by
  unfold typ4V
  rw [typV_mulVec hg, q₀_mulVec_GA hg]

@[expose] noncomputable def typ4N (xs : Std.HashSet ℕ) (v : ℕ) : ℕ :=
  if typN xs v = 3 then (if qBitN v then 3 else 4) else typN xs v

theorem typ4N_eq {v : ℕ} (hv : v < 2 ^ 24) : typ4N (xsSet ()) v = typ4V (toVecD 24 v) := by
  unfold typ4N typ4V
  rw [typN_eq hv]
  by_cases h3 : typV (toVecD 24 v) = 3
  · rw [if_pos h3, if_pos h3]
    by_cases hq : q₀ (toVecD 24 v) = 1
    · rw [if_pos hq, if_pos ((qBitN_iff v).2 hq)]
    · rw [if_neg hq, if_neg (fun h => hq ((qBitN_iff v).1 h))]
  · rw [if_neg h3, if_neg h3]

/-- the kernel version -/
@[expose] noncomputable def typ4K (v : Nat) : Nat :=
  if Nat.beq (typK Bound17591.XB v) 3 then (if qBitN v then 3 else 4) else typK Bound17591.XB v

theorem typ4N_eq_K (v : ℕ) : typ4N (xsSet ()) v = typ4K v := by
  unfold typ4N typ4K
  rw [Bound17591.typN_eq]
  by_cases h : typK Bound17591.XB v = 3
  · have hb : Nat.beq (typK Bound17591.XB v) 3 = true := by rw [h]; rfl
    rw [if_pos h, if_pos hb]
  · rw [if_neg h, if_neg]
    intro hb
    exact h (Nat.eq_of_beq_eq_true hb)

end CFSG.LeanEval.Ore.Co1S
