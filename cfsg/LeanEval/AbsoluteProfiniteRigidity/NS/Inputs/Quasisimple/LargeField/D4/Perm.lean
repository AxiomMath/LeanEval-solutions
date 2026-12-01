module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.D4

/-!
# Node `lf-D4-perm`: among three Cartan-preserving permutations of `D4` one sub-block returns `k`
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.D4

open CFSG.Blueprint.Chevalley

@[expose] def d4C : Fin 4 → Fin 4 → ℤ := !![2, 0, -1, 0; 0, 2, -1, 0; -1, -1, 2, -1; 0, 0, -1, 2]

theorem d4C_eq (i j : Fin 4) : d4C i j = (Tag.D4.cartan : Matrix (Fin 4) (Fin 4) ℤ) i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem d4_perm_cases4 : ∀ (pa pb pc : Equiv.Perm (Fin 4)),
    (∀ i j, d4C (pa i) (pa j) = d4C i j) → (∀ i j, d4C (pb i) (pb j) = d4C i j) →
    (∀ i j, d4C (pc i) (pc j) = d4C i j) →
    ∀ k, pa k = k ∨ pb k = k ∨ pc k = k ∨ pb (pa k) = k ∨ pc (pb k) = k ∨
      pc (pb (pa k)) = k := by
  decide +kernel

theorem d4_perm_cases (pa pb pc : Equiv.Perm (Fin Tag.D4.rank))
    (ha : ∀ i j, Tag.D4.cartan (pa i) (pa j) = Tag.D4.cartan i j)
    (hb : ∀ i j, Tag.D4.cartan (pb i) (pb j) = Tag.D4.cartan i j)
    (hc : ∀ i j, Tag.D4.cartan (pc i) (pc j) = Tag.D4.cartan i j) (k : Fin Tag.D4.rank) :
    pa k = k ∨ pb k = k ∨ pc k = k ∨ pb (pa k) = k ∨ pc (pb k) = k ∨
      pc (pb (pa k)) = k :=
  d4_perm_cases4 pa pb pc (fun i j => by rw [d4C_eq, d4C_eq]; exact ha i j)
    (fun i j => by rw [d4C_eq, d4C_eq]; exact hb i j)
    (fun i j => by rw [d4C_eq, d4C_eq]; exact hc i j) k

end NikolovSegal.Quasisimple.LargeField.D4
