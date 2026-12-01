module

public import LeanEval.Ore.Lie.PSL.SmallField.SplitVec
public import LeanEval.Ore.Lie.PSL.SmallField.SplitSpec
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic

public section

namespace CFSG.LeanEval.Ore.F2

open Matrix

/-- the three model matrices `A - 1` for `rank = 2` (types `Ω`, `J₃`, `J₂²`, each plus a zero block) -/
@[expose] def modK (K : Type*) [Field K] (n d : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j =>
    if d = 0 then (if (j.val = 0 ∧ i.val = 1) ∨ (j.val = 1 ∧ (i.val = 0 ∨ i.val = 1)) then 1 else 0)
    else if d = 1 then (if (j.val = 0 ∧ i.val = 1) ∨ (j.val = 1 ∧ i.val = 2) then 1 else 0)
    else (if (j.val = 0 ∧ i.val = 2) ∨ (j.val = 1 ∧ i.val = 3) then 1 else 0)

theorem modK_map {K G : Type*} [Field K] [Field G] (e : K ≃+* G) (n d : ℕ) :
    (modK K n d).map e = modK G n d := by
  ext i j
  simp only [modK, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- decode a bitmask into a vector over `F₂` -/
@[expose] def decV (n c : ℕ) : Fin n → ZMod 2 := fun i => if c.testBit i then 1 else 0

/-- the check for one table entry `(u, l, x, x1, x2, β)` -/
@[expose] def ChkE (n : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod 2)) (a b : ℕ)
    (e : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  let c0 := decV n a
  let r0 := decV n b
  let u := decV n e.1
  let l := decV n e.2.1
  let x := decV n e.2.2.1
  let x1 := decV n e.2.2.2.1
  let x2 := decV n e.2.2.2.2.1
  l ⬝ᵥ u = 1 ∧ r0 ⬝ᵥ u = 1 ∧ l ⬝ᵥ c0 = 1 ∧
    (A - 1) *ᵥ u ≠ 0 ∧ l ⬝ᵥ ((A - 1) *ᵥ u) = 0 ∧
    l ⬝ᵥ x = 0 ∧ l ⬝ᵥ ((A - 1) *ᵥ x) ≠ 0 ∧
    (if e.2.2.2.2.2 = 0 then
      (l ⬝ᵥ x1 = 0 ∧ l ⬝ᵥ x2 = 0 ∧ dlt A u l x1 ≠ 0 ∧ dlt A u l x2 ≠ 0 ∧
        dlt A u l x1 ≠ dlt A u l x2)
     else (n = 4 ∧ ∀ y, l ⬝ᵥ y = 0 → dlt A u l y = 0))

instance (n : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod 2)) (a b : ℕ) (e : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :
    Decidable (ChkE n A a b e) := by
  unfold ChkE
  infer_instance

theorem specP_of_chk {k : ℕ} (A : Matrix (Fin (k + 2)) (Fin (k + 2)) (ZMod 2)) (a b : ℕ)
    (e : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (c0 r0 : Fin (k + 2) → ZMod 2) (hc : decV (k + 2) a = c0)
    (hr : decV (k + 2) b = r0) (h : ChkE (k + 2) A a b e) : SpecP A c0 r0 := by
  subst hc hr
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := e
  simp only [ChkE] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨decV (k + 2) e1, decV (k + 2) e2, h1, h2, h3, h4, h5, ⟨decV (k + 2) e3, h6, h7⟩, ?_⟩
  by_cases hb : e6 = 0
  · rw [if_pos hb] at h8
    exact Or.inl ⟨_, _, h8.1, h8.2.1, h8.2.2.1, h8.2.2.2.1, h8.2.2.2.2⟩
  · rw [if_neg hb] at h8
    exact Or.inr ⟨by have := h8.1; omega, h8.2⟩

theorem decV_cover4 : ∀ c : Fin 4 → ZMod 2, ∃ a < 16, decV 4 a = c := by decide +kernel
theorem decV_ne4 : ∀ a < 16, a ≠ 0 → decV 4 a ≠ 0 := by decide +kernel
theorem decV_cover5 : ∀ c : Fin 5 → ZMod 2, ∃ a < 32, decV 5 a = c := by decide +kernel
theorem decV_ne5 : ∀ a < 32, a ≠ 0 → decV 5 a ≠ 0 := by decide +kernel

end CFSG.LeanEval.Ore.F2
