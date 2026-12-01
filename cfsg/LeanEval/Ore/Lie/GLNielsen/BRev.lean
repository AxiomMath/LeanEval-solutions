module

public import LeanEval.Ore.Lie.GLNielsen.ETune13

/-!
# Block reversal and the B-lemma

`σ` reverses each of the two blocks `[0,m)` and `[m,s)`.  It satisfies `rot ∘ σ ∘ rot = σ`
(`rot = finRotate`), hence `(S⁻¹)(σ i, σ j) = S(i,j)`.
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix Polynomial CFSG.LeanEval.Ore.GLCore

variable {K : Type*} [Field K] {n m : ℕ}

/-- reverse the blocks `[0,m)` and `[m,n+1)` -/
@[expose] def brFun (n m : ℕ) (hms : m < n + 1) (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨if i.val < m then m - 1 - i.val else n + m - i.val, by
    split_ifs with h
    · omega
    · have := i.2; omega⟩

theorem brFun_val_lt (hms : m < n + 1) {i : Fin (n + 1)} (h : i.val < m) :
    (brFun n m hms i).val = m - 1 - i.val := by simp [brFun, h]

theorem brFun_val_ge (hms : m < n + 1) {i : Fin (n + 1)} (h : ¬ i.val < m) :
    (brFun n m hms i).val = n + m - i.val := by simp [brFun, h]

theorem brFun_invol (hm : 0 < m) (hms : m < n + 1) (i : Fin (n + 1)) :
    brFun n m hms (brFun n m hms i) = i := by
  apply Fin.ext
  have hi := i.2
  by_cases h : i.val < m
  · have h1 := brFun_val_lt hms h
    rw [brFun_val_lt hms (by omega : (brFun n m hms i).val < m), h1]; omega
  · have h1 := brFun_val_ge hms h
    rw [brFun_val_ge hms (by omega : ¬ (brFun n m hms i).val < m), h1]; omega

/-- the block reversal as a permutation -/
@[expose] def brPerm (n m : ℕ) (hm : 0 < m) (hms : m < n + 1) : Equiv.Perm (Fin (n + 1)) :=
  Function.Involutive.toPerm (brFun n m hms) (brFun_invol hm hms)

theorem brPerm_apply (hm : 0 < m) (hms : m < n + 1) (i : Fin (n + 1)) :
    brPerm n m hm hms i = brFun n m hms i := rfl

theorem brFun_lt_iff (hm : 0 < m) (hms : m < n + 1) (i : Fin (n + 1)) :
    (brFun n m hms i).val < m ↔ i.val < m := by
  have hi := i.2
  by_cases h : i.val < m
  · rw [brFun_val_lt hms h]; constructor <;> intro _ <;> omega
  · rw [brFun_val_ge hms h]; constructor <;> intro _ <;> omega

theorem brFun_lt_of_lt (hm : 0 < m) (hms : m < n + 1) {i j : Fin (n + 1)}
    (hsame : i.val < m ↔ j.val < m) (hij : i < j) : brFun n m hms j < brFun n m hms i := by
  rw [Fin.lt_def] at hij ⊢
  have hi := i.2
  have hj := j.2
  by_cases h : i.val < m
  · have h2 := hsame.1 h
    rw [brFun_val_lt hms h, brFun_val_lt hms h2]; omega
  · have h2 : ¬ j.val < m := fun h' => h (hsame.2 h')
    rw [brFun_val_ge hms h, brFun_val_ge hms h2]; omega

theorem rot_val (x : Fin (n + 1)) :
    (finRotate (n + 1) x).val = if x.val = n then 0 else x.val + 1 := by
  rw [coe_finRotate]
  by_cases h : x.val = n
  · have : x = Fin.last n := Fin.ext h
    simp [this]
  · have : x ≠ Fin.last n := fun h' => h (by rw [h']; simp)
    simp [this, h]

theorem brFun_rot (hm : 0 < m) (hms : m < n + 1) (i : Fin (n + 1)) :
    finRotate (n + 1) (brFun n m hms (finRotate (n + 1) i)) = brFun n m hms i := by
  apply Fin.ext
  have hi := i.2
  rw [rot_val]
  by_cases hin : i.val = n
  · have hr : (finRotate (n + 1) i).val = 0 := by rw [rot_val, if_pos hin]
    rw [brFun_val_lt hms (by omega : (finRotate (n + 1) i).val < m), hr, if_neg (by omega),
      brFun_val_ge hms (by omega : ¬ i.val < m)]
    omega
  · have hr : (finRotate (n + 1) i).val = i.val + 1 := by rw [rot_val, if_neg hin]
    by_cases h1 : i.val + 1 < m
    · rw [brFun_val_lt hms (by omega : (finRotate (n + 1) i).val < m), hr,
        if_neg (by omega), brFun_val_lt hms (by omega : i.val < m)]
      omega
    · by_cases h2 : i.val + 1 = m
      · rw [brFun_val_ge hms (by omega : ¬ (finRotate (n + 1) i).val < m), hr,
          if_pos (by omega), brFun_val_lt hms (by omega : i.val < m)]
        omega
      · rw [brFun_val_ge hms (by omega : ¬ (finRotate (n + 1) i).val < m), hr,
          if_neg (by omega), brFun_val_ge hms (by omega : ¬ i.val < m)]
        omega

end CFSG.LeanEval.Ore.GLNielsen
