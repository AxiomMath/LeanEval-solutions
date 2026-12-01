module

public import LeanEval.Ore.Lie.ReeF4.Gauss.H2Prop
public import LeanEval.Ore.Lie.ReeF4.Gauss.H2DescentA
public import LeanEval.Ore.Lie.ReeF4.Gauss.H2DescentS

/-!
# `ree4_h2` P7: level descent (part 1: `U_A`-conjugation moves the A-string)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LeanEval.Ore.Ree4 CFSG.LieType.Ree.LargeReeInvolution CFSG.LieType.Ree.ReeTag
  CFSG.SectionRank.LargeRee

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

/-- The "A-string" coordinates (weights `(1, s)`, `s ≥ 1`): `x₃, x₅, x₉`. -/
@[expose] def AStr (x : Fin 12 → K) : Prop := x 3 ≠ 0 ∨ x 5 ≠ 0 ∨ x 9 ≠ 0

variable (hK : Nat.card K = 2 ^ (2 * m + 1))
include hK

/-- **P7 part 1.** For `u = ucElt x` with nonzero S-block `(x₁,x₂)`, all but at most one `s` make the
`U_A(s)`-conjugate have a nonzero A-string coordinate (`x₃` or `x₅`), keeping `x₀,x₁,x₂`. -/
theorem ree4_UA_conj_AStr {x : Fin 12 → K} (hS : x 1 ≠ 0 ∨ x 2 ≠ 0) :
    ∃ B : Finset K, B.card ≤ 1 ∧ ∀ s ∉ B, ∃ x' : Fin 12 → K,
      reeUA hK s * ucElt hK x * (reeUA hK s)⁻¹ = ucElt hK x' ∧
      x' 0 = x 0 ∧ x' 1 = x 1 ∧ x' 2 = x 2 ∧ AStr x' := by
  classical
  by_cases h1 : x 1 = 0
  · have h2 : x 2 ≠ 0 := hS.resolve_left (not_not.2 h1)
    refine ⟨{-(x 5) / x 2}, by simp, fun s hs => ?_⟩
    obtain ⟨x', he, e0, e1, e2, e3, e5⟩ := conj_UA_coords hK s x
    refine ⟨x', he, e0, e1, e2, Or.inr (Or.inl ?_)⟩
    rw [e5, h1]
    simp only [sigma_zero', zero_mul, zero_add]
    intro h
    apply hs
    rw [Finset.mem_singleton]
    field_simp
    linear_combination h
  · refine ⟨{-(x 3) / x 1}, by simp, fun s hs => ?_⟩
    obtain ⟨x', he, e0, e1, e2, e3, e5⟩ := conj_UA_coords hK s x
    refine ⟨x', he, e0, e1, e2, Or.inl ?_⟩
    rw [e3]
    intro h
    apply hs
    rw [Finset.mem_singleton]
    field_simp
    linear_combination h

/-! ### Staged descent (P7 part 2): `u ∈ radA ∩ radS` without A-string -/

omit hK in
theorem sigma_one'' : largeReeSigma m (1 : K) = 1 := by simp [largeReeSigma]

omit hK in
/-- Classification of deep states: `x ≠ 0` with `x₀=x₁=x₂=x₃=x₅=x₉=0` is in exactly one of three stages. -/
theorem ree4_deep_classify {x : Fin 12 → K} (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0)
    (h3 : x 3 = 0) (h5 : x 5 = 0) (h9 : x 9 = 0) (hx : x ≠ 0) :
    (x 4 ≠ 0 ∨ x 7 ≠ 0 ∨ x 10 ≠ 0) ∨
    ((x 4 = 0 ∧ x 7 = 0 ∧ x 10 = 0) ∧ (x 6 ≠ 0 ∨ x 11 ≠ 0)) ∨
    (x 4 = 0 ∧ x 7 = 0 ∧ x 10 = 0 ∧ x 6 = 0 ∧ x 11 = 0 ∧ x 8 ≠ 0) := by
  by_cases a : x 4 ≠ 0 ∨ x 7 ≠ 0 ∨ x 10 ≠ 0
  · exact Or.inl a
  right
  simp only [not_or, not_not] at a
  obtain ⟨e4, e7, e10⟩ := a
  by_cases b : x 6 ≠ 0 ∨ x 11 ≠ 0
  · exact Or.inl ⟨⟨e4, e7, e10⟩, b⟩
  right
  simp only [not_or, not_not] at b
  obtain ⟨e6, e11⟩ := b
  refine ⟨e4, e7, e10, e6, e11, fun e8 => hx ?_⟩
  funext k
  fin_cases k <;> simp [*]

/-- **Stage 0**: with `c = 1`, one `Y_A(1)`-conjugation exits (S-block or A-string becomes nonzero). -/
theorem ree4_descent_stage0 {x : Fin 12 → K} (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0)
    (h3 : x 3 = 0) (h5 : x 5 = 0) (h9 : x 9 = 0) (h : x 4 ≠ 0 ∨ x 7 ≠ 0 ∨ x 10 ≠ 0) :
    ∃ x' : Fin 12 → K, reeF4Y hK (1 : K) * ucElt hK x * (reeF4Y hK (1 : K))⁻¹ = ucElt hK x' ∧
      x' 0 = 0 ∧ (x' 1 ≠ 0 ∨ x' 2 ≠ 0 ∨ AStr x') := by
  obtain ⟨x', he, e0, e1, e2, e3, e4, e5, e7, e8, e9, e10, e6, e11⟩ :=
    YA_conj_deep hK (1 : K) x h0 h1 h2 h3 h5 h9
  refine ⟨x', he, e0, ?_⟩
  by_cases a : x 4 ≠ 0
  · right; right; right; left
    rw [e5, sigma_one'', mul_one]; exact a
  push Not at a
  by_cases b : x 7 ≠ 0
  · right; left
    rw [e2, a, sigma_one'']; simpa using b
  push Not at b
  have c : x 10 ≠ 0 := by
    rcases h with h | h | h
    · exact absurd a h
    · exact absurd b h
    · exact h
  right; right; right; right
  rw [e9, a, b, sigma_one'']
  simpa [sigma_zero'] using c

/-- **Stage 1**: with `x₄=x₇=x₁₀=0` and `x₆ ≠ 0 ∨ x₁₁ ≠ 0`, one `Y_S(t,v)`-conjugation produces
`x₁₀' ≠ 0` while keeping `x₀=x₁=x₂=x₃=x₅=x₉=0` (so stage 0 applies next). -/
theorem ree4_descent_stage1 {x : Fin 12 → K} (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0)
    (h3 : x 3 = 0) (h5 : x 5 = 0) (h9 : x 9 = 0) (e10 : x 10 = 0) (h : x 6 ≠ 0 ∨ x 11 ≠ 0) :
    ∃ t v : K, ∃ x' : Fin 12 → K,
      (relNrepHom K m (blockGen 1) * reeXS hK t v * (relNrepHom K m (blockGen 1))⁻¹) *
        ucElt hK x * (relNrepHom K m (blockGen 1) * reeXS hK t v *
          (relNrepHom K m (blockGen 1))⁻¹)⁻¹ = ucElt hK x' ∧
      x' 0 = 0 ∧ x' 1 = 0 ∧ x' 2 = 0 ∧ x' 3 = 0 ∧ x' 5 = 0 ∧ x' 9 = 0 ∧ x' 10 ≠ 0 := by
  by_cases a : x 6 ≠ 0
  · obtain ⟨x', he, f0, f1, f2, f3, f5, f9, f10, -, -⟩ := YS_conj_deep hK (0 : K) 1 x h0 h1 h2 h3 h5 h9
    refine ⟨0, 1, x', he, f0, f1, f2, f3, f5, f9, ?_⟩
    rw [f10, e10, sigma_zero']; simpa using a
  · push Not at a
    have b : x 11 ≠ 0 := h.resolve_left (not_not.2 a)
    obtain ⟨x', he, f0, f1, f2, f3, f5, f9, f10, -, -⟩ := YS_conj_deep hK (1 : K) 0 x h0 h1 h2 h3 h5 h9
    refine ⟨1, 0, x', he, f0, f1, f2, f3, f5, f9, ?_⟩
    rw [f10, e10, a, sigma_one'']; simpa using b

/-- **Stage 2**: only `x₈ ≠ 0` remains: one `Y_A(1)`-conjugation makes `x₆' ≠ 0`, landing in stage 1. -/
theorem ree4_descent_stage2 {x : Fin 12 → K} (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0)
    (h3 : x 3 = 0) (h5 : x 5 = 0) (h9 : x 9 = 0) (e4 : x 4 = 0) (e7 : x 7 = 0) (e10 : x 10 = 0)
    (e6 : x 6 = 0) (e11 : x 11 = 0) (h8 : x 8 ≠ 0) :
    ∃ x' : Fin 12 → K, reeF4Y hK (1 : K) * ucElt hK x * (reeF4Y hK (1 : K))⁻¹ = ucElt hK x' ∧
      x' 0 = 0 ∧ x' 1 = 0 ∧ x' 2 = 0 ∧ x' 3 = 0 ∧ x' 5 = 0 ∧ x' 9 = 0 ∧ x' 4 = 0 ∧ x' 7 = 0 ∧
      x' 10 = 0 ∧ x' 6 ≠ 0 := by
  obtain ⟨x', he, f0, f1, f2, f3, f4, f5, f7, f8, f9, f10, f6, f11⟩ :=
    YA_conj_deep hK (1 : K) x h0 h1 h2 h3 h5 h9
  refine ⟨x', he, f0, f1, ?_, f3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [f2, e4, e7]; simp
  · rw [f5, e4]; simp
  · rw [f9, e10, e4, e7]; simp [sigma_zero']
  · rw [f4, e4]
  · rw [f7, e4, e7]; simp
  · rw [f10, e10, e4]; simp [sigma_zero']
  · rw [f6, e4, e6, e7, sigma_one'']; simpa using h8

end CFSG.LeanEval.Ore
