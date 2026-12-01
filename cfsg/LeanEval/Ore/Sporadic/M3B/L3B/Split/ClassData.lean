module

public import LeanEval.Ore.Sporadic.M3B.L3B.H9Class
public import LeanEval.Ore.Sporadic.M3B.L3B.Split.Glue

/-!
# `cover_nonfree`, type `(6,0)`: data about the `P̄`-class representatives

* `Wg (wRt 1)`, `Wg (wRt 2)` have `(W - 1)² ≠ 0` (types `(6,2)`, `(8,4)`), so only `Wg (wRt 0)` has
  `(W-1)² = 0`;
* `Wg (wRt 0) = U · (a⁻¹c⁻¹a⁻¹d⁻¹cad⁻¹)² · U⁻¹` with `U = Wg [2,-3,-3,2,3,1,3]`.
-/

public section

namespace CFSG.LeanEval.Ore.M3B.N3

open CFSG.LeanEval.Ore.Sporadic

/-- Auxiliary lemma: folding left multiplication by letters from `r` gives `r * Wg w`. -/
theorem Wg_foldl_mul (w : List ℤ) : ∀ r : GL (Fin 12) (ZMod 3),
    w.foldl (fun r l => r * lg l) r = r * Wg w := by
  induction w with
  | nil => intro r; simp [Wg]
  | cons l w ih =>
    intro r
    simp only [List.foldl_cons, Wg]
    rw [ih, ih (1 * lg l)]
    simp [mul_assoc]

/-- `Wg` is multiplicative under word concatenation. -/
theorem Wg_append (w₁ w₂ : List ℤ) : Wg (w₁ ++ w₂) = Wg w₁ * Wg w₂ := by
  simp only [Wg, List.foldl_append]
  rw [Wg_foldl_mul]
  rfl

/-- the conjugator -/
def uR0 : List ℤ := [2, -3, -3, 2, 3, 1, 3]

/-- the short representative of type `(6,0)` -/
@[expose] def R0w : List ℤ := [-1, -2, -1, -3, 2, 1, -3, -1, -2, -1, -3, 2, 1, -3]

theorem Wg_wRt0 : Wg (wRt 0) * Wg uR0 = Wg uR0 * Wg R0w := by
  rw [← Wg_append, ← Wg_append]
  have h0 := (rc_ok 0 (by norm_num)).1
  have hu : ∀ l ∈ uR0, l ∈ [1, 2, 3, -1, -2, -3] := by decide +kernel
  have hl : ∀ l ∈ wRt 0 ++ uR0, l ∈ [1, 2, 3, -1, -2, -3] := by
    intro l hl
    rcases List.mem_append.1 hl with h | h
    · exact h0 l h
    · exact hu l h
  have hr : ∀ l ∈ uR0 ++ R0w, l ∈ [1, 2, 3, -1, -2, -3] := by decide +kernel
  apply Units.ext
  apply cMat_inj
  rw [cMat_Wg _ hl, cMat_Wg _ hr]
  decide +kernel

/-- the matrix of `Wg (wRt 1)` -/
def Mrep1 : Mat := !![1, 0, 1, 1, 1, 2, 0, 2, 2, 1, 1, 0;
   1, 1, 2, 1, 2, 1, 1, 2, 2, 0, 2, 1;
   0, 0, 2, 0, 0, 0, 2, 1, 1, 1, 0, 1;
   0, 1, 0, 0, 2, 0, 0, 2, 0, 0, 0, 1;
   0, 1, 2, 0, 1, 0, 2, 2, 1, 1, 1, 2;
   2, 2, 0, 1, 0, 0, 1, 2, 2, 1, 2, 2;
   1, 2, 0, 2, 0, 0, 1, 1, 2, 2, 2, 1;
   2, 2, 1, 2, 2, 1, 2, 1, 0, 1, 1, 0;
   0, 0, 2, 1, 2, 1, 0, 2, 2, 2, 2, 2;
   0, 2, 2, 2, 0, 1, 0, 0, 1, 0, 2, 1;
   1, 0, 1, 0, 2, 0, 2, 2, 0, 0, 0, 2;
   0, 1, 1, 0, 1, 2, 1, 0, 1, 0, 2, 0]

/-- Kernel check: the type-`1` representative word evaluates to the explicit matrix `Mrep1`. -/
theorem Wg_wRt1_mat : ((Wg (wRt 1) : GL (Fin 12) (ZMod 3)) : Mat) = Mrep1 := by
  apply cMat_inj
  have h := rc_ok 1 (by norm_num)
  rw [cMat_Wg _ h.1, h.2]
  decide +kernel

/-- The type-`1` representative has `(W - 1)² ≠ 0` (not of type `(6,0)`). -/
theorem Wg_wRt1_ne : (((Wg (wRt 1) : GL (Fin 12) (ZMod 3)) : Mat) - 1) *
    (((Wg (wRt 1) : GL (Fin 12) (ZMod 3)) : Mat) - 1) ≠ 0 := by
  rw [Wg_wRt1_mat]
  decide +kernel

/-- the matrix of `Wg (wRt 2)` -/
def Mrep2 : Mat := !![2, 2, 1, 0, 2, 0, 1, 1, 2, 1, 0, 1;
   2, 1, 0, 2, 2, 1, 2, 1, 2, 2, 0, 2;
   2, 0, 0, 0, 2, 2, 2, 2, 2, 1, 1, 1;
   0, 1, 0, 1, 2, 2, 0, 1, 1, 1, 1, 2;
   0, 1, 0, 0, 2, 1, 2, 2, 1, 2, 0, 1;
   0, 2, 2, 1, 1, 0, 0, 0, 1, 2, 1, 0;
   2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 2;
   0, 0, 2, 2, 1, 0, 0, 0, 0, 1, 1, 0;
   1, 0, 0, 1, 1, 1, 1, 2, 1, 0, 0, 1;
   1, 1, 1, 0, 0, 2, 1, 0, 0, 1, 1, 2;
   0, 2, 1, 1, 1, 1, 1, 2, 1, 2, 0, 2;
   2, 1, 1, 0, 0, 2, 2, 2, 2, 1, 0, 1]

/-- Kernel check: the type-`2` representative word evaluates to the explicit matrix `Mrep2`. -/
theorem Wg_wRt2_mat : ((Wg (wRt 2) : GL (Fin 12) (ZMod 3)) : Mat) = Mrep2 := by
  apply cMat_inj
  have h := rc_ok 2 (by norm_num)
  rw [cMat_Wg _ h.1, h.2]
  decide +kernel

/-- The type-`2` representative has `(W - 1)² ≠ 0` (type `(8,4)`). -/
theorem Wg_wRt2_ne : (((Wg (wRt 2) : GL (Fin 12) (ZMod 3)) : Mat) - 1) *
    (((Wg (wRt 2) : GL (Fin 12) (ZMod 3)) : Mat) - 1) ≠ 0 := by
  rw [Wg_wRt2_mat]
  decide +kernel

end CFSG.LeanEval.Ore.M3B.N3
