module

public import LeanEval.Ore.Lie.GLCore.Split2CBits
public import LeanEval.Ore.Lie.GLCore.Split2Frame

/-!
# split_two, regime C: the bitmask frame checker and its soundness
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix

@[expose] def sel (b : Bool) (m : ℕ) : ℕ := if b then m else 0
@[expose] def comb3 (a x1 x2 x3 : ℕ) : ℕ :=
  sel (a.testBit 0) x1 ^^^ sel (a.testBit 1) x2 ^^^ sel (a.testBit 2) x3
@[expose] def comb2 (c u1 u2 : ℕ) : ℕ := sel (c.testBit 0) u1 ^^^ sel (c.testBit 1) u2

structure Fr where
  x1 : ℕ
  x2 : ℕ
  x3 : ℕ
  u1 : ℕ
  u2 : ℕ

@[expose] def Eelts (N : ℕ) (cols : List ℕ) (f : Fr) : List ℕ :=
  (List.range 8).flatMap fun b => (List.range 4).map fun c =>
    comb3 b (tB N cols f.x1) (tB N cols f.x2) (tB N cols f.x3) ^^^ comb2 c f.u1 f.u2

@[expose] def inE (N : ℕ) (cols : List ℕ) (f : Fr) (c : ℕ) : Bool :=
  (Eelts N cols f).any fun e => e % 2 ^ N == c % 2 ^ N

@[expose] def f1ok (N : ℕ) (cols : List ℕ) (f : Fr) : Bool :=
  (List.range 8).all fun a => a == 0 || (List.range 8).all fun b => (List.range 4).all fun c =>
    comb3 a f.x1 f.x2 f.x3 % 2 ^ N !=
      (comb3 b (tB N cols f.x1) (tB N cols f.x2) (tB N cols f.x3) ^^^ comb2 c f.u1 f.u2) % 2 ^ N

@[expose] def f2ok (N : ℕ) (cols : List ℕ) (f : Fr) : Bool :=
  (List.range 4).all fun c => c == 0 || (List.range 8).all fun y =>
    tB N cols (comb2 c f.u1 f.u2) % 2 ^ N != mulB N cols (comb3 y f.x1 f.x2 f.x3) % 2 ^ N

@[expose] def f3ok (N : ℕ) (cols : List ℕ) (f : Fr) : Bool :=
  tB N cols f.x1 % 2 ^ N != 0 || tB N cols f.x2 % 2 ^ N != 0 || tB N cols f.x3 % 2 ^ N != 0

@[expose] def f4ok (N : ℕ) (cols : List ℕ) (f : Fr) : Bool :=
  (List.range N).any fun j => !inE N cols f (tB N cols (1 <<< j))

@[expose] def frOk (N : ℕ) (cols : List ℕ) (f : Fr) : Bool :=
  f1ok N cols f && f2ok N cols f && f3ok N cols f && f4ok N cols f

@[expose] def prAny (N r : ℕ) (f : Fr) : Bool := parB N r f.x1 || parB N r f.x2 || parB N r f.x3

section
variable {K : Type*} [Field K]

@[expose] def frX (K : Type*) [Field K] (N : ℕ) (f : Fr) : Fin 3 → (Fin N → K) :=
  ![vb K N f.x1, vb K N f.x2, vb K N f.x3]
@[expose] def frU (K : Type*) [Field K] (N : ℕ) (f : Fr) : Fin 2 → (Fin N → K) :=
  ![vb K N f.u1, vb K N f.u2]

theorem sel_smul [Finite K] (hK : Nat.card K = 2) (N : ℕ) (b : Bool) (m : ℕ) :
    (if b then (1 : K) else 0) • vb K N m = vb K N (sel b m) := by
  cases b <;> simp [sel, vb_zero]

theorem sum3 [Finite K] (hK : Nat.card K = 2) (N a x1 x2 x3 : ℕ) :
    ∑ j : Fin 3, vb K 3 a j • (![vb K N x1, vb K N x2, vb K N x3] : Fin 3 → Fin N → K) j =
      vb K N (comb3 a x1 x2 x3) := by
  rw [Fin.sum_univ_three, comb3, vb_xor hK, vb_xor hK]
  have e0 : vb K 3 a 0 = if a.testBit 0 then 1 else 0 := rfl
  have e1 : vb K 3 a 1 = if a.testBit 1 then 1 else 0 := rfl
  have e2 : vb K 3 a 2 = if a.testBit 2 then 1 else 0 := rfl
  rw [e0, e1, e2]
  show (if a.testBit 0 then (1 : K) else 0) • vb K N x1 + (if a.testBit 1 then (1 : K) else 0) • vb K N x2 +
    (if a.testBit 2 then (1 : K) else 0) • vb K N x3 = _
  rw [sel_smul hK, sel_smul hK, sel_smul hK]

theorem sum2 [Finite K] (hK : Nat.card K = 2) (N c u1 u2 : ℕ) :
    ∑ j : Fin 2, vb K 2 c j • (![vb K N u1, vb K N u2] : Fin 2 → Fin N → K) j =
      vb K N (comb2 c u1 u2) := by
  rw [Fin.sum_univ_two, comb2, vb_xor hK]
  have e0 : vb K 2 c 0 = if c.testBit 0 then 1 else 0 := rfl
  have e1 : vb K 2 c 1 = if c.testBit 1 then 1 else 0 := rfl
  rw [e0, e1]
  show (if c.testBit 0 then (1 : K) else 0) • vb K N u1 + (if c.testBit 1 then (1 : K) else 0) • vb K N u2 = _
  rw [sel_smul hK, sel_smul hK]

/-- `(A-1) x_j` as a masked vector. -/
theorem frame_Tx [Finite K] (hK : Nat.card K = 2) (N : ℕ) (cols : List ℕ) (f : Fr) (j : Fin 3) :
    (mc K N cols - 1) *ᵥ (frX K N f j) =
      (![vb K N (tB N cols f.x1), vb K N (tB N cols f.x2), vb K N (tB N cols f.x3)] :
        Fin 3 → Fin N → K) j := by
  fin_cases j <;> simp [frX, vb_tB hK]

theorem frame_notin_E [Finite K] (hK : Nat.card K = 2) (N : ℕ) (cols : List ℕ) (f : Fr) (c : ℕ)
    (h : inE N cols f c = false) :
    vb K N c ∉ frameE (mc K N cols) (frX K N f) (frU K N f) := by
  intro hmem
  obtain ⟨b, c', hbc⟩ := (mem_frameE _ _ _ _).1 hmem
  obtain ⟨β, hβ, rfl⟩ := exists_vb' hK 3 b
  obtain ⟨γ, hγ, rfl⟩ := exists_vb' hK 2 c'
  have e1 : ∑ j : Fin 3, vb K 3 β j • ((mc K N cols - 1) *ᵥ frX K N f j) =
      vb K N (comb3 β (tB N cols f.x1) (tB N cols f.x2) (tB N cols f.x3)) := by
    rw [← sum3 hK]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [frame_Tx hK]
  have e2 : ∑ i : Fin 2, vb K 2 γ i • frU K N f i = vb K N (comb2 γ f.u1 f.u2) := sum2 hK N γ _ _
  rw [e1, e2, ← vb_xor hK, vb_eq_iff] at hbc
  have : inE N cols f c = true := by
    unfold inE
    rw [List.any_eq_true]
    refine ⟨_, ?_, by simpa using hbc.symm⟩
    unfold Eelts
    simp only [List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨β, hβ, γ, hγ, rfl⟩
  rw [h] at this; exact absurd this (by simp)

theorem frame_sound [Finite K] (hK : Nat.card K = 2) (N : ℕ) (cols : List ℕ) (f : Fr)
    (hf : frOk N cols f = true) (Ai : Matrix (Fin N) (Fin N) K) (hAi : mc K N cols * Ai = 1)
    (c r : ℕ) (hc : inE N cols f c = false) (hr : prAny N r f = true) :
    IsFrame2 (mc K N cols) Ai (vb K N c) (vb K N r) (frX K N f) (frU K N f) := by
  simp only [frOk, Bool.and_eq_true] at hf
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- F1
    intro a b c' hab
    obtain ⟨α, hα, rfl⟩ := exists_vb' hK 3 a
    obtain ⟨β, hβ, rfl⟩ := exists_vb' hK 3 b
    obtain ⟨γ, hγ, rfl⟩ := exists_vb' hK 2 c'
    have e0 : ∑ j : Fin 3, vb K 3 α j • frX K N f j = vb K N (comb3 α f.x1 f.x2 f.x3) :=
      sum3 hK N α _ _ _
    have e1 : ∑ j : Fin 3, vb K 3 β j • ((mc K N cols - 1) *ᵥ frX K N f j) =
        vb K N (comb3 β (tB N cols f.x1) (tB N cols f.x2) (tB N cols f.x3)) := by
      rw [← sum3 hK]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [frame_Tx hK]
    have e2 : ∑ i : Fin 2, vb K 2 γ i • frU K N f i = vb K N (comb2 γ f.u1 f.u2) := sum2 hK N γ _ _
    rw [e0, e1, e2, ← vb_xor hK, vb_eq_iff] at hab
    by_cases hα0 : α = 0
    · subst hα0; exact vb_zero 3
    · exfalso
      simp only [f1ok, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
        Bool.and_eq_true, bne_iff_ne, ne_eq] at h1
      have := h1 α hα
      rcases this with h | h
      · exact hα0 h
      · exact h β hβ γ hγ hab
  · -- F2
    intro c' hc'
    obtain ⟨γ, hγ, rfl⟩ := exists_vb' hK 2 c'
    have hγ0 : γ ≠ 0 := by
      rintro rfl; exact hc' (vb_zero 2)
    have e2 : ∑ i : Fin 2, vb K 2 γ i • frU K N f i = vb K N (comb2 γ f.u1 f.u2) := sum2 hK N γ _ _
    rw [e2]
    intro hmem
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hmem
    obtain ⟨ε, hε, rfl⟩ := exists_vb' hK 3 g
    have e0 : ∑ j : Fin 3, vb K 3 ε j • frX K N f j = vb K N (comb3 ε f.x1 f.x2 f.x3) :=
      sum3 hK N ε _ _ _
    rw [e0] at hg
    -- A y = (A-1) w
    have key : vb K N (mulB N cols (comb3 ε f.x1 f.x2 f.x3)) = vb K N (tB N cols (comb2 γ f.u1 f.u2)) := by
      rw [vb_mulB hK, hg, vb_tB hK, Matrix.mulVec_mulVec, Matrix.mul_sub, hAi, Matrix.mul_one]
      have h2' := two_eq_zero_of_card hK
      have : (1 - mc K N cols) = (mc K N cols - 1) := by
        have : (1 - mc K N cols) - (mc K N cols - 1) = (1 + 1 : K) • (1 - mc K N cols) := by
          rw [add_smul, one_smul]; abel
        rw [h2', zero_smul] at this; exact sub_eq_zero.1 this
      rw [this]
    rw [vb_eq_iff] at key
    simp only [f2ok, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
      bne_iff_ne, ne_eq] at h2
    rcases h2 γ hγ with h | h
    · exact hγ0 h
    · exact h ε hε key.symm
  · -- F3
    simp only [f3ok, Bool.or_eq_true, bne_iff_ne, ne_eq] at h3
    rcases h3 with (h | h) | h
    · refine ⟨0, ?_⟩
      rw [frame_Tx hK]
      intro h'
      exact h ((vb_eq_zero_iff N _).1 (by simpa using h'))
    · refine ⟨1, ?_⟩
      rw [frame_Tx hK]
      intro h'
      exact h ((vb_eq_zero_iff N _).1 (by simpa using h'))
    · refine ⟨2, ?_⟩
      rw [frame_Tx hK]
      intro h'
      exact h ((vb_eq_zero_iff N _).1 (by simpa using h'))
  · exact frame_notin_E hK N cols f c hc
  · simp only [f4ok, List.any_eq_true, List.mem_range, Bool.not_eq_true'] at h4
    obtain ⟨j, -, hj⟩ := h4
    refine ⟨vb K N (1 <<< j), ?_⟩
    rw [← vb_tB hK]
    exact frame_notin_E hK N cols f _ (by simpa using hj)
  · simp only [prAny, Bool.or_eq_true] at hr
    rcases hr with (h | h) | h
    · refine ⟨0, ?_⟩
      show vb K N r ⬝ᵥ vb K N f.x1 ≠ 0
      rw [dot_vb hK, if_pos h]; exact one_ne_zero
    · refine ⟨1, ?_⟩
      show vb K N r ⬝ᵥ vb K N f.x2 ≠ 0
      rw [dot_vb hK, if_pos h]; exact one_ne_zero
    · refine ⟨2, ?_⟩
      show vb K N r ⬝ᵥ vb K N f.x3 ≠ 0
      rw [dot_vb hK, if_pos h]; exact one_ne_zero

end
end CFSG.LeanEval.Ore.GLCore
