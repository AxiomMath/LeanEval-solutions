module

public import LeanEval.Ore.Sporadic.M3B.OrderA.Sweep

/-!
# M-3B P9: tree-built families of group elements and their packed check

`famG g X a` is the product along the tree path of node `a`; node `a+1` has parent
`parOf (X / 2^(20 a))` and letter `labOf (X / 2^(20 a))` (same packing as `goS`), node `0` is `1`.
`famChk` verifies in the kernel that a literal list of packed matrices is the packed image.
-/

public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix

variable {Γ : Type*} [Group Γ]

/-- the tree-built family -/
@[expose] def famG (g : ℕ → Γ) (X : ℕ) : ℕ → Γ
  | 0 => 1
  | a + 1 =>
    if h : parOf (X / 2 ^ (20 * a)) < a + 1 then
      g (labOf (X / 2 ^ (20 * a))) * famG g X (parOf (X / 2 ^ (20 * a)))
    else 1
termination_by a => a
decreasing_by exact h

theorem famG_succ (g : ℕ → Γ) (X a : ℕ) (h : parOf (X / 2 ^ (20 * a)) < a + 1) :
    famG g X (a + 1) = g (labOf (X / 2 ^ (20 * a))) * famG g X (parOf (X / 2 ^ (20 * a))) := by
  rw [famG, dif_pos h]

theorem famG_mem (g : ℕ → Γ) (m : ℕ) (K : Subgroup Γ) (hg : ∀ l < m, g l ∈ K) (X n : ℕ)
    (hlab : ∀ a < n, labOf (X / 2 ^ (20 * a)) < m) (hpar : ∀ a < n, parOf (X / 2 ^ (20 * a)) < a + 1) :
    ∀ a, a ≤ n → famG g X a ∈ K
  | 0, _ => by rw [famG]; exact K.one_mem
  | a + 1, ha => by
    rw [famG_succ g X a (hpar a (by omega))]
    exact K.mul_mem (hg _ (hlab a (by omega)))
      (famG_mem g m K hg X n hlab hpar _ (by have := hpar a (by omega); omega))
termination_by a => a
decreasing_by have := hpar a (by omega); omega

variable (D p d : ℕ)

/-- kernel check that `Am` lists the packed values of the family -/
@[expose] def famChk (idP : ℕ) (letM : List ℕ) (m X : ℕ) (Am : List ℕ) : ℕ → Bool
  | 0 => Am.getD 0 0 == idP
  | a + 1 =>
    famChk idP letM m X Am a && decide (parOf (X / 2 ^ (20 * a)) < a + 1) &&
      decide (labOf (X / 2 ^ (20 * a)) < m) &&
      (Am.getD (a + 1) 0 == mmA D p d (letM.getD (labOf (X / 2 ^ (20 * a))) 0) d
        (Am.getD (parOf (X / 2 ^ (20 * a))) 0))

variable {D p d}

theorem famChk_spec [NeZero p] (hp : p ≤ D) (hD : d * (p * p) < D) (idP : ℕ)
    (hidP : idP = cM D (1 : Matrix (Fin d) (Fin d) (ZMod p)))
    (g : ℕ → GL (Fin d) (ZMod p)) (letM : List ℕ) (m X : ℕ) (Am : List ℕ)
    (hlet : ∀ l < m, letM.getD l 0 =
      cM D ((g l : GL (Fin d) (ZMod p)) : Matrix (Fin d) (Fin d) (ZMod p))) :
    ∀ n, famChk D p d idP letM m X Am n = true →
      (∀ a < n, parOf (X / 2 ^ (20 * a)) < a + 1 ∧ labOf (X / 2 ^ (20 * a)) < m) ∧
      ∀ a ≤ n, Am.getD a 0 =
        cM D ((famG g X a : GL (Fin d) (ZMod p)) : Matrix (Fin d) (Fin d) (ZMod p))
  | 0, h => by
    refine ⟨fun a ha => absurd ha (Nat.not_lt_zero _), fun a ha => ?_⟩
    have : a = 0 := by omega
    subst this
    simp only [famChk, beq_iff_eq] at h
    rw [h, hidP, famG]; simp
  | n + 1, h => by
    simp only [famChk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨ih1, ih2⟩ := famChk_spec hp hD idP hidP g letM m X Am hlet n h1
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · by_cases han : a < n
      · exact ih1 a han
      · have : a = n := by omega
        subst this; exact ⟨h2, h3⟩
    · by_cases han : a ≤ n
      · exact ih2 a han
      · have : a = n + 1 := by omega
        subst this
        rw [famG_succ g X n h2, h4, hlet _ h3, ih2 _ (by omega), mmA_spec D hp hD, Units.val_mul]

end CFSG.LeanEval.Ore.M3B
