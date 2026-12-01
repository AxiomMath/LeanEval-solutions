module

public import LeanEval.Ore.Sporadic.M3B.Rho
public import LeanEval.Ore.Sporadic.M3B.ConjA
public import LeanEval.Ore.Sporadic.M3B.FixDataA

/-!
# M3B P16: evaluation of words in the generators `gen1 gen2 gen3` of `ρ(H0)`

Letters `0,1,2 = gen1, gen2, gen3`, `3,4,5` their inverses; a word `[l₁,…,lₙ]` is `l₁ * … * lₙ`.
`wordM` is the matrix product (kernel-computable), `wordU` the group element.  `hWord` conjugates
`aMat` to `aMat^2` (GAP, 1ecb2b24).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

open CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Monster.B.Pinned CFSG.HardMathSupport.Foote.E27

/-- the unit for a letter -/
@[expose] noncomputable def letterU : ℕ → GL (Fin 12) (ZMod 3)
  | 0 => gen1
  | 1 => gen2
  | 2 => gen3
  | 3 => gen1⁻¹
  | 4 => gen2⁻¹
  | 5 => gen3⁻¹
  | _ => 1

/-- the matrix for a letter (literals; checked against the corpus rows in `letterM_eq`) -/
@[expose] def letterM : ℕ → Matrix (Fin 12) (Fin 12) (ZMod 3)
  | 0 => !![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 1, 2, 2, 0, 0, 1, 2, 0, 1, 0, 0, 0; 2, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0; 2, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0; 1, 0, 0, 1, 2, 2, 1, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0; 1, 0, 1, 2, 2, 0, 1, 0, 0, 0, 0, 0; 2, 0, 0, 2, 1, 1, 0, 1, 1, 0, 2, 0; 2, 0, 1, 0, 0, 1, 2, 0, 0, 1, 1, 0; 2, 0, 2, 0, 2, 1, 0, 2, 0, 1, 2, 0; 0, 0, 1, 2, 2, 1, 1, 0, 2, 0, 1, 2; 2, 0, 1, 1, 1, 2, 2, 1, 2, 2, 1, 1]
  | 1 => !![2, 1, 0, 2, 1, 0, 0, 2, 0, 2, 2, 0; 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 0, 1; 0, 0, 0, 0, 1, 1, 0, 1, 1, 2, 1, 2; 2, 2, 0, 1, 1, 2, 0, 1, 0, 2, 2, 1; 2, 1, 1, 0, 1, 2, 2, 2, 0, 2, 0, 0; 0, 1, 2, 2, 1, 2, 2, 1, 1, 1, 2, 2; 1, 2, 2, 2, 2, 2, 0, 1, 1, 2, 0, 2; 0, 2, 0, 2, 2, 0, 0, 0, 1, 2, 2, 1; 1, 2, 1, 2, 0, 0, 1, 1, 2, 2, 0, 0; 1, 2, 0, 1, 0, 2, 1, 2, 2, 2, 1, 1; 1, 0, 1, 2, 0, 2, 2, 2, 1, 2, 1, 0; 1, 2, 0, 2, 0, 0, 1, 1, 2, 2, 2, 1]
  | 2 => !![2, 1, 1, 2, 2, 2, 1, 0, 2, 2, 0, 2; 0, 2, 2, 0, 2, 0, 0, 0, 2, 0, 2, 1; 2, 1, 0, 0, 1, 1, 2, 0, 1, 0, 2, 2; 0, 1, 1, 1, 0, 2, 0, 2, 1, 1, 2, 0; 1, 2, 2, 0, 2, 2, 1, 2, 0, 1, 1, 0; 0, 0, 1, 2, 0, 1, 0, 1, 0, 0, 0, 2; 0, 1, 1, 2, 2, 2, 1, 2, 0, 2, 1, 1; 0, 2, 2, 0, 0, 2, 2, 1, 0, 1, 2, 1; 2, 2, 2, 0, 0, 2, 1, 0, 1, 0, 0, 2; 2, 0, 0, 0, 0, 0, 1, 1, 2, 1, 1, 0; 0, 1, 0, 2, 1, 1, 0, 2, 0, 0, 2, 1; 0, 1, 2, 1, 0, 0, 0, 2, 2, 2, 0, 0]
  | 3 => !![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 2, 2, 0, 0, 0, 1, 1, 2, 1, 0, 0; 0, 0, 1, 1, 2, 1, 0, 0, 0, 0, 0, 0; 2, 0, 0, 1, 2, 2, 1, 0, 0, 0, 0, 0; 0, 0, 2, 1, 2, 2, 1, 0, 0, 0, 0, 0; 1, 0, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 2, 1, 2, 2, 2, 2, 2, 1, 1; 0, 0, 2, 1, 0, 1, 1, 1, 2, 1, 0, 0; 1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 2, 2; 0, 0, 0, 1, 2, 0, 0, 2, 1, 0, 1, 1; 2, 0, 0, 1, 0, 2, 0, 1, 2, 2, 0, 1]
  | 4 => !![0, 2, 0, 2, 2, 0, 0, 1, 1, 2, 0, 2; 1, 0, 1, 0, 0, 0, 2, 0, 1, 1, 1, 2; 2, 1, 0, 2, 2, 0, 1, 2, 0, 1, 0, 1; 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1; 0, 1, 1, 2, 0, 1, 2, 1, 2, 1, 1, 2; 2, 1, 2, 1, 0, 0, 2, 0, 0, 2, 2, 0; 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 0, 2; 1, 1, 2, 1, 0, 1, 2, 0, 2, 0, 1, 0; 2, 2, 2, 0, 0, 0, 0, 1, 2, 1, 1, 1; 0, 1, 0, 2, 1, 2, 2, 0, 1, 0, 2, 1; 2, 2, 0, 2, 2, 1, 2, 2, 2, 0, 2, 0; 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 2, 2]
  | 5 => !![2, 2, 1, 1, 2, 2, 2, 0, 0, 1, 1, 0; 0, 1, 1, 1, 2, 1, 2, 1, 0, 1, 1, 0; 0, 2, 0, 2, 2, 2, 2, 0, 2, 0, 0, 2; 1, 2, 1, 2, 1, 1, 2, 2, 2, 0, 2, 2; 2, 1, 1, 2, 1, 0, 1, 1, 2, 2, 2, 0; 2, 2, 2, 2, 0, 1, 0, 2, 1, 1, 2, 0; 1, 1, 1, 1, 2, 2, 0, 1, 1, 2, 0, 2; 1, 0, 2, 2, 0, 2, 2, 1, 2, 1, 1, 1; 2, 2, 0, 0, 2, 1, 2, 0, 0, 0, 2, 1; 1, 2, 0, 2, 2, 0, 1, 2, 1, 0, 0, 0; 1, 1, 1, 2, 0, 2, 1, 2, 2, 2, 2, 1; 2, 2, 0, 1, 1, 0, 2, 1, 0, 2, 1, 1]
  | _ => 1

theorem letterM_eq0 : letterM 0 = rowsMat 3 12 tbYRows := by decide +kernel
theorem letterM_eq1 : letterM 1 = rowsMat 3 12 tbXRows * rowsMat 3 12 tbXRows := by decide +kernel
theorem letterM_eq2 : letterM 2 = rowsMat 3 12 tbXRows * rowsMat 3 12 tbYRows * rowsMat 3 12 tbXiRows := by
  decide +kernel
theorem letterM_eq3 : letterM 3 = rowsMat 3 12 tbYiRows := by decide +kernel
theorem letterM_eq4 : letterM 4 = rowsMat 3 12 tbXiRows * rowsMat 3 12 tbXiRows := by decide +kernel
theorem letterM_eq5 : letterM 5 = rowsMat 3 12 tbXRows * rowsMat 3 12 tbYiRows * rowsMat 3 12 tbXiRows := by
  decide +kernel

@[expose] noncomputable def wordU (w : List ℕ) : GL (Fin 12) (ZMod 3) := (w.map letterU).prod

@[expose] def wordM (w : List ℕ) : Matrix (Fin 12) (Fin 12) (ZMod 3) := (w.map letterM).prod

theorem coe_letterU (n : ℕ) : (letterU n : Matrix (Fin 12) (Fin 12) (ZMod 3)) = letterM n := by
  match n with
  | 0 => rw [letterM_eq0]; rfl
  | 1 => rw [letterM_eq1]; simp only [letterU, gen2, pow_two, Units.val_mul]; rfl
  | 2 => rw [letterM_eq2]; simp only [letterU, gen3, Units.val_mul]; rfl
  | 3 => rw [letterM_eq3]; rfl
  | 4 => rw [letterM_eq4]; simp only [letterU, gen2, pow_two, mul_inv_rev, Units.val_mul]; rfl
  | 5 => rw [letterM_eq5]; simp only [letterU, gen3, mul_inv_rev, inv_inv, Units.val_mul, mul_assoc]; rfl
  | n + 6 => simp [letterU, letterM]

theorem coe_wordU (w : List ℕ) : (wordU w : Matrix (Fin 12) (Fin 12) (ZMod 3)) = wordM w := by
  induction w with
  | nil => simp [wordU, wordM]
  | cons a w ih =>
    simp only [wordU, wordM, List.map_cons, List.prod_cons, Units.val_mul] at ih ⊢
    rw [coe_letterU, ih]

theorem wordU_mem (w : List ℕ) : wordU w ∈ rhoH0.range := by
  induction w with
  | nil => exact Subgroup.one_mem _
  | cons a w ih =>
    simp only [wordU, List.map_cons, List.prod_cons] at ih ⊢
    refine Subgroup.mul_mem _ ?_ ih
    have h1 := gen_mem_range gen1 (by simp)
    have h2 := gen_mem_range gen2 (by simp)
    have h3 := gen_mem_range gen3 (by simp)
    match a with
    | 0 => exact h1
    | 1 => exact h2
    | 2 => exact h3
    | 3 => exact Subgroup.inv_mem _ h1
    | 4 => exact Subgroup.inv_mem _ h2
    | 5 => exact Subgroup.inv_mem _ h3
    | n + 6 => exact Subgroup.one_mem _

/-- the conjugating word for `aMat ↦ aMat²` -/
@[expose] def hWord : List ℕ := [2, 0, 2, 2, 1, 1, 0, 2, 2, 2, 1, 1, 2, 2, 2, 2, 0, 0, 1, 2, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 2, 0, 0, 1, 2, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 2, 0, 0, 1, 2, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 2, 0, 0, 1, 2, 1, 2, 1, 1, 2, 0, 2, 2, 2, 0, 1, 0, 2, 2, 2, 1, 1, 1, 0, 1, 1, 2, 2, 2, 2, 0, 0, 1, 2, 1, 2, 1, 1, 2, 0, 2, 2, 2, 0, 1, 0, 2, 2, 2, 1, 1, 1, 0, 1, 1, 2, 2, 2, 2, 0, 0, 1, 2, 1, 2, 1, 1, 2, 0, 2, 2, 2, 0, 1, 0, 2, 2, 2, 1, 1, 1, 0, 0, 2, 2, 2, 0, 1, 0, 2, 2, 2, 1, 1, 1, 0, 0, 2, 2, 2, 0, 1, 0, 2, 2, 2, 1, 1, 1, 0, 0, 2, 2, 2, 0, 1, 0, 2, 2, 2, 1, 1, 1, 0, 4, 0, 1, 3, 2, 4, 2, 3, 4, 0, 4, 4, 2, 4, 3, 1, 3, 1, 2, 2, 2, 4, 4, 4, 3, 5, 3, 1, 3, 1, 3, 1]

theorem hWord_conj : wordM hWord * aMat = aMat ^ 2 * wordM hWord := by decide +kernel

end CFSG.LeanEval.Ore.M3B
