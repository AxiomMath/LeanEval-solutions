module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.PZ.Sign

set_option maxSynthPendingDepth 3

@[expose] public section

namespace RamanujanPetersson


theorem pzT1_eq (a b c d : ℤ) : pzT1 !![a, b; c, d] = pzT1S (sgOf a b c d) := by
  simp only [pzT1, pzT1S, sgOf, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
  rcases lt_trichotomy ((c : ℤ)) 0 with h0 | h0 | h0
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy ((a - c : ℤ)) 0 with h1 | h1 | h1
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy ((a - d + b : ℤ)) 0 with h2 | h2 | h2
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy ((b + c : ℤ)) 0 with h3 | h3 | h3
  <;> (try (exfalso; omega))
  <;> (simp (disch := omega) only [sgn_pos, sgn_neg, sgn_zero, if_pos, if_neg, wt2, wt3] <;> norm_num)


theorem pzT2_eq (a b c d : ℤ) : pzT2 !![a, b; c, d] = pzT2S (sgOf a b c d) := by
  simp only [pzT2, pzT2S, sgOf, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
  rcases lt_trichotomy ((d - b : ℤ)) 0 with h0 | h0 | h0
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy ((d : ℤ)) 0 with h1 | h1 | h1
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy ((a - d + b : ℤ)) 0 with h2 | h2 | h2
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy ((a - d - c : ℤ)) 0 with h3 | h3 | h3
  <;> (try (exfalso; omega))
  <;> (simp (disch := omega) only [sgn_pos, sgn_neg, sgn_zero, if_pos, if_neg, wt2, wt3] <;> norm_num)


theorem pzT3_eq (a b c d : ℤ) : pzT3 !![a, b; c, d] = pzT3S (sgOf a b c d) := by
  simp only [pzT3, pzT3S, sgOf, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
  rcases lt_trichotomy ((a : ℤ)) 0 with h0 | h0 | h0
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy ((c : ℤ)) 0 with h1 | h1 | h1
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy ((a - d : ℤ)) 0 with h2 | h2 | h2
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy ((a - d - c : ℤ)) 0 with h3 | h3 | h3
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy ((b + c : ℤ)) 0 with h4 | h4 | h4
  <;> (try (exfalso; omega))
  <;> (simp (disch := omega) only [sgn_pos, sgn_neg, sgn_zero, if_pos, if_neg, wt2, wt3] <;> norm_num)


theorem pzT4_eq (a b c d : ℤ) : pzT4 !![a, b; c, d] = pzT4S (sgOf a b c d) := by
  simp only [pzT4, pzT4S, sgOf, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
  rcases lt_trichotomy ((d : ℤ)) 0 with h0 | h0 | h0
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy ((b : ℤ)) 0 with h1 | h1 | h1
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy ((a - d : ℤ)) 0 with h2 | h2 | h2
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy ((a - d + b : ℤ)) 0 with h3 | h3 | h3
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy ((b + c : ℤ)) 0 with h4 | h4 | h4
  <;> (try (exfalso; omega))
  <;> (simp (disch := omega) only [sgn_pos, sgn_neg, sgn_zero, if_pos, if_neg, wt2, wt3] <;> norm_num)


theorem pzE_eq (a b c d : ℤ) : pzE !![a, b; c, d] = pzES (sgOf a b c d) := by
  simp only [pzE, pzES, sgOf, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
  rcases lt_trichotomy ((b : ℤ)) 0 with h0 | h0 | h0
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy ((c : ℤ)) 0 with h1 | h1 | h1
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy ((a - d : ℤ)) 0 with h2 | h2 | h2
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy ((a - d + b : ℤ)) 0 with h3 | h3 | h3
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy ((a - d - c : ℤ)) 0 with h4 | h4 | h4
  <;> (try (exfalso; omega))
  <;> (simp (disch := omega) only [sgn_pos, sgn_neg, sgn_zero, if_pos, if_neg, wt2, wt3] <;> norm_num)


theorem pzH_eq (a b c d : ℤ) : pzH !![a, b; c, d] = pzHS (sgOf a b c d) := by
  simp only [pzH, pzHS, sgOf, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
  rcases lt_trichotomy ((c : ℤ)) 0 with h0 | h0 | h0
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy ((a : ℤ)) 0 with h1 | h1 | h1
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy ((a - d + b : ℤ)) 0 with h2 | h2 | h2
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy ((b + c : ℤ)) 0 with h3 | h3 | h3
  <;> (try (exfalso; omega))
  <;> (simp (disch := omega) only [sgn_pos, sgn_neg, sgn_zero, if_pos, if_neg, wt2, wt3] <;> norm_num)


theorem pzX_eq (a b c d : ℤ) : pzX !![a, b; c, d] = pzXS (sgOf a b c d) := by
  simp only [pzX, pzXS, sgOf, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
  rcases lt_trichotomy ((b : ℤ)) 0 with h0 | h0 | h0
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy ((d : ℤ)) 0 with h1 | h1 | h1
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy ((a - d : ℤ)) 0 with h2 | h2 | h2
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy ((b + c : ℤ)) 0 with h3 | h3 | h3
  <;> (try (exfalso; omega))
  <;> (simp (disch := omega) only [sgn_pos, sgn_neg, sgn_zero, if_pos, if_neg, wt2, wt3] <;> norm_num)


theorem pzY_eq (a b c d : ℤ) : pzY !![a, b; c, d] = pzYS (sgOf a b c d) := by
  simp only [pzY, pzYS, sgOf, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
  rcases lt_trichotomy ((c : ℤ)) 0 with h0 | h0 | h0
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy ((a - c : ℤ)) 0 with h1 | h1 | h1
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy ((a - d + b : ℤ)) 0 with h2 | h2 | h2
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy ((b + c : ℤ)) 0 with h3 | h3 | h3
  <;> (try (exfalso; omega))
  <;> (simp (disch := omega) only [sgn_pos, sgn_neg, sgn_zero, if_pos, if_neg, wt2, wt3] <;> norm_num)


theorem pzZ_eq (a b c d : ℤ) : pzZ !![a, b; c, d] = pzZS (sgOf a b c d) := by
  simp only [pzZ, pzZS, sgOf, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
  rcases lt_trichotomy ((a : ℤ)) 0 with h0 | h0 | h0
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy ((c : ℤ)) 0 with h1 | h1 | h1
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy ((a - d - c : ℤ)) 0 with h2 | h2 | h2
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy ((b + c : ℤ)) 0 with h3 | h3 | h3
  <;> (try (exfalso; omega))
  <;> (simp (disch := omega) only [sgn_pos, sgn_neg, sgn_zero, if_pos, if_neg, wt2, wt3] <;> norm_num)

end RamanujanPetersson
