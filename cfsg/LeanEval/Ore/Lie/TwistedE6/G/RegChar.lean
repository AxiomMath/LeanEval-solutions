module

public import LeanEval.Ore.Lie.TwistedE6.G.RegAct

/-!
# ²E₆: the regular torus element (item I4), for `q ≥ 7`

`h = hm₁(g^{-3(q+1)}) hm₃(g^{-(q+1)}) · (hm₂(g^{-2}) hm₄(g^{-2q})) · (hm₀(g^{-2}) hm₅(g^{-2q}))`
for a generator `g` of `k^×`, `|k| = q²`.  Its character on an `E₆` root is `g^E` with
`E = c₀ + c₁ q`, `(c₀,c₁) ≠ 0`, `|cᵢ| ≤ 5` (`root_coeffs`, by `decide`), hence `E ≠ 0` and
`|E| < q² - 1` for `q ≥ 7`.  So `h` fixes no nontrivial element of a twisted root group, and
`Centr.centralizer_eq_one` gives the trivial centraliser in `Pos`/`Neg`.

**q = 5 is impossible for any torus element of this shape**: a brute-force search over all
θ-symmetric `u = (g^{a_i})` (`a_{ρ i} = q a_i`, `a_1, a_3 ∈ (q+1)ℤ`; `numerics/2e6_reg.py`)
finds none with `χ_γ(u) ≠ 1` on all 72 roots of `E₆` at `q = 5` (the all-ones root always fails
for the best candidates; none exists at all).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6G

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits

/-- exponent pair `(c₀, c₁)`: `E = c₀ + c₁ q`. -/
theorem root_coeffs : ∀ γ ∈ rootFinset Tag.E6,
    (-3 * MinData.toWeight γ (nd 1) - MinData.toWeight γ (nd 3) - 2 * MinData.toWeight γ (nd 2)
        - 2 * MinData.toWeight γ (nd 0) ≠ 0 ∨
      -3 * MinData.toWeight γ (nd 1) - MinData.toWeight γ (nd 3) - 2 * MinData.toWeight γ (nd 4)
        - 2 * MinData.toWeight γ (nd 5) ≠ 0) ∧
    |-3 * MinData.toWeight γ (nd 1) - MinData.toWeight γ (nd 3) - 2 * MinData.toWeight γ (nd 2)
        - 2 * MinData.toWeight γ (nd 0)| ≤ 5 ∧
    |-3 * MinData.toWeight γ (nd 1) - MinData.toWeight γ (nd 3) - 2 * MinData.toWeight γ (nd 4)
        - 2 * MinData.toWeight γ (nd 5)| ≤ 5 := by
  decide +kernel

theorem exponent_ne_dvd {q : ℕ} (hq : 7 ≤ q) {c0 c1 : ℤ}
    (hne : c0 ≠ 0 ∨ c1 ≠ 0) (h0 : |c0| ≤ 5) (h1 : |c1| ≤ 5) :
    ¬ (((q ^ 2 - 1 : ℕ) : ℤ) ∣ c0 + c1 * q) := by
  have hq' : (7 : ℤ) ≤ q := by exact_mod_cast hq
  have hN : ((q ^ 2 - 1 : ℕ) : ℤ) = (q : ℤ) ^ 2 - 1 := by
    have : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
    push_cast [Nat.cast_sub this]; ring
  rw [hN]
  intro hd
  have hE : |c0 + c1 * q| < (q : ℤ) ^ 2 - 1 := by
    rw [abs_lt]
    obtain ⟨a0, a0'⟩ := abs_le.1 h0
    obtain ⟨a1, a1'⟩ := abs_le.1 h1
    constructor <;> nlinarith
  have hE0 := Int.eq_zero_of_abs_lt_dvd hd hE
  have hqd0 : (q : ℤ) ∣ c0 := ⟨-c1, by linarith⟩
  have hc0 : c0 = 0 := Int.eq_zero_of_abs_lt_dvd hqd0 (by omega)
  have hc1 : c1 = 0 := by
    have : c1 * q = 0 := by rw [hc0] at hE0; linarith
    exact (mul_eq_zero.1 this).resolve_right (by positivity)
  rcases hne with h | h <;> contradiction

section Elt

variable {k : Type} [Field k] {θ : k →+* k} {q : ℕ}

/-- the parameter list of the regular element -/
@[expose] def regList (g : kˣ) (q : ℕ) : List (Fin (Tag.rank .E6) × kˣ) :=
  [(nd 1, g ^ (-3 * ((q : ℤ) + 1))), (nd 3, g ^ (-((q : ℤ) + 1))), (nd 2, g ^ (-2 : ℤ)),
    (nd 4, g ^ (-2 * (q : ℤ))), (nd 0, g ^ (-2 : ℤ)), (nd 5, g ^ (-2 * (q : ℤ)))]

theorem HLchar_regList (g : kˣ) (q : ℕ) (γ : Fin (Tag.rank .E6) → ℤ) :
    HLchar (regList g q) γ = g ^ ((-3 * MinData.toWeight γ (nd 1) - MinData.toWeight γ (nd 3)
        - 2 * MinData.toWeight γ (nd 2) - 2 * MinData.toWeight γ (nd 0)) +
      (-3 * MinData.toWeight γ (nd 1) - MinData.toWeight γ (nd 3) - 2 * MinData.toWeight γ (nd 4)
        - 2 * MinData.toWeight γ (nd 5)) * (q : ℤ)) := by
  simp only [HLchar, regList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    ← zpow_mul, ← zpow_add]
  congr 1
  ring

theorem charG_ne_one {g : kˣ} {q : ℕ} (hq : 7 ≤ q) (hord : orderOf g = q ^ 2 - 1)
    {γ : Fin (Tag.rank .E6) → ℤ} (hγ : IsRoot .E6 γ) : HLchar (regList g q) γ ≠ 1 := by
  rw [HLchar_regList]
  intro h
  rw [← orderOf_dvd_iff_zpow_eq_one, hord] at h
  obtain ⟨hne, h0, h1⟩ := root_coeffs γ (mem_rootFinset.2 hγ)
  exact exponent_ne_dvd hq hne h0 h1 h

end Elt

end CFSG.LeanEval.Ore.TwistedE6G
