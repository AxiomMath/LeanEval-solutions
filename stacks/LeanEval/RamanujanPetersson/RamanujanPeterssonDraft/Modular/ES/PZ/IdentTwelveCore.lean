module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.PZ.SignHat

set_option maxSynthPendingDepth 3

@[expose] public section

namespace RamanujanPetersson

set_option maxHeartbeats 0

theorem pzFun_twelve_core (a b c d : ℤ) :
    pzFunH ⟨Int.sign ((1) * a), Int.sign ((1) * b), Int.sign ((1) * c), Int.sign ((1) * d), Int.sign ((1) * a + (-1) * c), Int.sign ((1) * a + (-1) * d), Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * b + (1) * c), (-Int.sign ((1) * b + (-1) * d)), Int.sign ((1) * a + (-1) * c + (-1) * d)⟩ = -pzEH ⟨Int.sign ((1) * a), Int.sign ((1) * b), Int.sign ((1) * c), Int.sign ((1) * d), Int.sign ((1) * a + (-1) * c), Int.sign ((1) * a + (-1) * d), Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * b + (1) * c), (-Int.sign ((1) * b + (-1) * d)), Int.sign ((1) * a + (-1) * c + (-1) * d)⟩ + pzHH ⟨Int.sign ((1) * a), Int.sign ((1) * b), Int.sign ((1) * c), Int.sign ((1) * d), Int.sign ((1) * a + (-1) * c), Int.sign ((1) * a + (-1) * d), Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * b + (1) * c), (-Int.sign ((1) * b + (-1) * d)), Int.sign ((1) * a + (-1) * c + (-1) * d)⟩
      + (pzXH ⟨Int.sign ((1) * a), Int.sign ((1) * b), Int.sign ((1) * c), Int.sign ((1) * d), Int.sign ((1) * a + (-1) * c), Int.sign ((1) * a + (-1) * d), Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * b + (1) * c), (-Int.sign ((1) * b + (-1) * d)), Int.sign ((1) * a + (-1) * c + (-1) * d)⟩ - pzXH ⟨(-Int.sign ((1) * d)), Int.sign ((1) * c), Int.sign ((1) * b), (-Int.sign ((1) * a)), (-Int.sign ((1) * b + (1) * d)), Int.sign ((1) * a + (-1) * d), Int.sign ((1) * a + (1) * c + (-1) * d), Int.sign ((1) * b + (1) * c), (-Int.sign ((1) * a + (1) * c)), Int.sign ((1) * a + (-1) * b + (-1) * d)⟩)
      + (pzYH ⟨Int.sign ((1) * a), Int.sign ((1) * b), Int.sign ((1) * c), Int.sign ((1) * d), Int.sign ((1) * a + (-1) * c), Int.sign ((1) * a + (-1) * d), Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * b + (1) * c), (-Int.sign ((1) * b + (-1) * d)), Int.sign ((1) * a + (-1) * c + (-1) * d)⟩ - pzYH ⟨Int.sign ((1) * b + (-1) * d), (-Int.sign ((1) * a + (1) * b + (-1) * c + (-1) * d)), Int.sign ((1) * b), (-Int.sign ((1) * a + (1) * b)), (-Int.sign ((1) * d)), Int.sign ((1) * a + (2) * b + (-1) * d), Int.sign ((1) * b + (1) * c), (-Int.sign ((1) * a + (-1) * c + (-1) * d)), (-Int.sign ((1) * c + (1) * d)), Int.sign ((1) * a + (1) * b + (-1) * d)⟩)
      + (pzZH ⟨Int.sign ((1) * a), Int.sign ((1) * b), Int.sign ((1) * c), Int.sign ((1) * d), Int.sign ((1) * a + (-1) * c), Int.sign ((1) * a + (-1) * d), Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * b + (1) * c), (-Int.sign ((1) * b + (-1) * d)), Int.sign ((1) * a + (-1) * c + (-1) * d)⟩ - pzZH ⟨Int.sign ((1) * b + (-1) * d), (-Int.sign ((1) * a + (1) * b + (-1) * c + (-1) * d)), Int.sign ((1) * b), (-Int.sign ((1) * a + (1) * b)), (-Int.sign ((1) * d)), Int.sign ((1) * a + (2) * b + (-1) * d), Int.sign ((1) * b + (1) * c), (-Int.sign ((1) * a + (-1) * c + (-1) * d)), (-Int.sign ((1) * c + (1) * d)), Int.sign ((1) * a + (1) * b + (-1) * d)⟩) := by
  rcases lt_trichotomy (((1) * a : ℤ)) 0 with h0 | h0 | h0
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b : ℤ)) 0 with h1 | h1 | h1
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * c : ℤ)) 0 with h2 | h2 | h2
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * d : ℤ)) 0 with h3 | h3 | h3
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * c : ℤ)) 0 with h4 | h4 | h4
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * d : ℤ)) 0 with h5 | h5 | h5
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b + (-1) * d : ℤ)) 0 with h6 | h6 | h6
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (1) * c : ℤ)) 0 with h7 | h7 | h7
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (-1) * d : ℤ)) 0 with h8 | h8 | h8
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * c + (-1) * d : ℤ)) 0 with h9 | h9 | h9
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (1) * d : ℤ)) 0 with h10 | h10 | h10
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * c + (-1) * d : ℤ)) 0 with h11 | h11 | h11
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * c : ℤ)) 0 with h12 | h12 | h12
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * b + (-1) * d : ℤ)) 0 with h13 | h13 | h13
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b + (-1) * c + (-1) * d : ℤ)) 0 with h14 | h14 | h14
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b : ℤ)) 0 with h15 | h15 | h15
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (2) * b + (-1) * d : ℤ)) 0 with h16 | h16 | h16
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * c + (1) * d : ℤ)) 0 with h17 | h17 | h17
  <;> (try (exfalso; omega))
  <;> (simp (disch := assumption) only [sgn_pos, sgn_neg, sgn_zero, Int.sign_neg, neg_neg] <;> decide +kernel)

end RamanujanPetersson
