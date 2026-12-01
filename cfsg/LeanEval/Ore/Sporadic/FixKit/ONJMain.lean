module

public import LeanEval.Ore.Sporadic.FixKit.ONJCount

public section

/-! # FixKit for `O'N`, `J`: fixed vectors and fixed lines

Final interface of the 245520-vector action: `fix_vec` (fixed vectors of a word in `ga, gb` and their
inverses), `fix_vec_neg` (vectors with `g v = -v`, via the negation letter `4`) and `fix_lines`
(`2 · #fixed lines = #fixed vectors + #anti-fixed vectors`), each stated for a kernel-checked
`FixKit.fixOKP` value.
-/

set_option maxRecDepth 100000

namespace FixKit.ONJ

open CFSG.Sporadic.ON CFSG.Sporadic.ON.Native

/-- `ι` has no fixed vector (kernel check). -/
theorem iota_nofix_check : FixKit.fixOKP 18 245520 L 5 [4] 0 = true := by decide +kernel

theorem negF_ne (k : Fin nPts) : negF k ≠ k := by
  have h := fix_sound iota_nofix_check
  have hz : ∀ x : Fin 245520, negP x ≠ x := by
    intro x hx
    have : Nonempty {x : Fin 245520 // ([4].map σ).prod x = x} :=
      ⟨⟨x, by simpa [σ_4] using hx⟩⟩
    have hpos := Nat.card_pos (α := {x : Fin 245520 // ([4].map σ).prod x = x})
    omega
  exact hz k

/-- **Fixed vectors of a word** in `ga, ga⁻¹, gb, gb⁻¹` (letters `0..3`). -/
theorem fix_vec {w : List Nat} (hw : ∀ l ∈ w, l < 4) {g : J} (hg : (w.map letterJ).prod = g) {F : Nat}
    (h : FixKit.fixOKP 18 245520 L 5 w F = true) : Nat.card {k : Fin nPts // g • k = k} = F := by
  have := fix_sound h
  rw [prod_σ hw, hg] at this
  exact this

/-- **Anti-fixed vectors** (`g v = -v`), i.e. fixed vectors of `ι g`: the word is prefixed by letter `4`. -/
theorem fix_vec_neg {w : List Nat} (hw : ∀ l ∈ w, l < 4) {g : J} (hg : (w.map letterJ).prod = g) {F : Nat}
    (h : FixKit.fixOKP 18 245520 L 5 (4 :: w) F = true) :
    Nat.card {k : Fin nPts // g • k = negF k} = F := by
  have := fix_sound h
  rw [List.map_cons, List.prod_cons, σ_4, prod_σ hw, hg] at this
  rw [← this]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  show g • x = negF x ↔ negF (g • x) = x
  constructor
  · intro e; rw [e, negF_negF]
  · intro e
    have h' := congrArg negF e
    rw [negF_negF] at h'
    exact h'

/-- **Fixed lines of a word**: `2 · #fixed lines = #fixed vectors + #anti-fixed vectors`. -/
theorem fix_lines {w : List Nat} (hw : ∀ l ∈ w, l < 4) {g : J} (hg : (w.map letterJ).prod = g)
    {F1 F2 : Nat} (h1 : FixKit.fixOKP 18 245520 L 5 w F1 = true)
    (h2 : FixKit.fixOKP 18 245520 L 5 (4 :: w) F2 = true) :
    2 * Nat.card {j : Fin nLines // g • j = j} = F1 + F2 := by
  rw [lines_vec g negF_ne, fix_vec hw hg h1, fix_vec_neg hw hg h2]

end FixKit.ONJ
