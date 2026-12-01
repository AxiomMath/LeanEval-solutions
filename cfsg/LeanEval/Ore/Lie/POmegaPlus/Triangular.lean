module

public import LeanEval.Ore.Lie.POmegaPlus.Torus

/-!
# The unitriangular subgroups `U`, `V` of `Ω⁺_{2n}(K)` and the regular-torus argument
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open

/-- Position of an index in the ordered hyperbolic basis `e₁,…,eₙ,fₙ,…,f₁`. -/
@[expose] def hypPos (n : ℕ) : Fin n ⊕ Fin n → ℕ
  | .inl i => i.1
  | .inr i => 2 * n - 1 - i.1

/-- `U`: elements of `Ω⁺_{2n}(K)` that are upper unitriangular in the hyperbolic order. -/
@[expose] def uSet (n : ℕ) (K : Type) [Field K] : Set (GL (Fin n ⊕ Fin n) K) :=
  {A | A ∈ StatedOmega (StatedQuadPlus n K) ∧
    (∀ i, (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) i i = 1) ∧
    ∀ i j, hypPos n j < hypPos n i → (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) i j = 0}

/-- `V`: lower unitriangular analogue. -/
@[expose] def vSet (n : ℕ) (K : Type) [Field K] : Set (GL (Fin n ⊕ Fin n) K) :=
  {A | A ∈ StatedOmega (StatedQuadPlus n K) ∧
    (∀ i, (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) i i = 1) ∧
    ∀ i j, hypPos n i < hypPos n j → (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) i j = 0}

theorem hypPos_injective (n : ℕ) : Function.Injective (hypPos n) := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b <;> simp only [hypPos] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · have := a.2; have := b.2; omega
  · have := a.2; have := b.2; omega
  · have := a.2; have := b.2; exact congrArg Sum.inr (Fin.ext (by omega))

section Tri

variable {n : ℕ} {K : Type} [Field K]

/-- Unitriangular matrices with respect to a strict total order `r`. -/
abbrev triRel {ι : Type} (r : ι → ι → Prop) (A : Matrix ι ι K) : Prop :=
  (∀ i, A i i = 1) ∧ ∀ i j, r j i → A i j = 0

theorem triRel_mul {ι : Type} [Fintype ι] [DecidableEq ι] (r : ι → ι → Prop)
    (htrans : ∀ a b c, r a b → r b c → r a c) (htot : ∀ a b, a ≠ b → r a b ∨ r b a)
    (hirr : ∀ a, ¬ r a a) {A B : Matrix ι ι K} (hA : triRel r A) (hB : triRel r B) :
    triRel r (A * B) := by
  constructor
  · intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hA.1, hB.1, one_mul]
    · intro k _ hk
      rcases htot k i hk with h | h
      · rw [hA.2 i k h, zero_mul]
      · rw [hB.2 k i h, mul_zero]
    · simp
  · intro i j hji
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : r k i
    · rw [hA.2 i k hki, zero_mul]
    · by_cases hk : k = i
      · subst hk; rw [hB.2 _ _ hji, mul_zero]
      · have : r i k := (htot k i hk).resolve_left hki
        rw [hB.2 k j (htrans _ _ _ hji this), mul_zero]

/-- A nonempty set closed under multiplication in a finite group is a subgroup. -/
@[expose] def subgroupOfMulClosed {G : Type*} [Group G] [Finite G] (S : Set G) (h1 : 1 ∈ S)
    (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) : Subgroup G where
  carrier := S
  one_mem' := h1
  mul_mem' := fun {a b} ha hb => hm a ha b hb
  inv_mem' := by
    intro x hx
    have hpow : ∀ k : ℕ, x ^ k ∈ S := by
      intro k
      induction k with
      | zero => simpa using h1
      | succ k ih => rw [pow_succ]; exact hm _ ih _ hx
    have ho : 0 < orderOf x := orderOf_pos x
    have e : x * x ^ (orderOf x - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel ho, pow_orderOf_eq_one]
    rw [← eq_inv_of_mul_eq_one_right e]
    exact hpow _

theorem uSet_mul_mem {A B : GL (Fin n ⊕ Fin n) K} (hA : A ∈ uSet n K) (hB : B ∈ uSet n K) :
    A * B ∈ uSet n K := by
  refine ⟨Subgroup.mul_mem _ hA.1 hB.1, ?_⟩
  exact triRel_mul (fun a b => hypPos n a < hypPos n b)
    (fun a b c h1 h2 => lt_trans h1 h2)
    (fun a b hab => lt_or_gt_of_ne fun h => hab (hypPos_injective n h))
    (fun a => lt_irrefl _) (A := (A : Matrix _ _ K)) (B := (B : Matrix _ _ K)) hA.2 hB.2

theorem vSet_mul_mem {A B : GL (Fin n ⊕ Fin n) K} (hA : A ∈ vSet n K) (hB : B ∈ vSet n K) :
    A * B ∈ vSet n K := by
  refine ⟨Subgroup.mul_mem _ hA.1 hB.1, ?_⟩
  exact triRel_mul (fun a b => hypPos n b < hypPos n a)
    (fun a b c h1 h2 => lt_trans h2 h1)
    (fun a b hab => (lt_or_gt_of_ne fun h => hab (hypPos_injective n h)).symm)
    (fun a => lt_irrefl _) (A := (A : Matrix _ _ K)) (B := (B : Matrix _ _ K)) hA.2 hB.2

theorem one_mem_uSet : (1 : GL (Fin n ⊕ Fin n) K) ∈ uSet n K :=
  ⟨Subgroup.one_mem _, by simp, fun i j h => by
    have : i ≠ j := fun e => by subst e; exact lt_irrefl _ h
    simp [Matrix.one_apply, this]⟩

theorem one_mem_vSet : (1 : GL (Fin n ⊕ Fin n) K) ∈ vSet n K :=
  ⟨Subgroup.one_mem _, by simp, fun i j h => by
    have : i ≠ j := fun e => by subst e; exact lt_irrefl _ h
    simp [Matrix.one_apply, this]⟩

/-- `U` as a subgroup. -/
@[expose] def uGrp (n : ℕ) (K : Type) [Field K] [Finite K] : Subgroup (GL (Fin n ⊕ Fin n) K) :=
  subgroupOfMulClosed (uSet n K) one_mem_uSet fun _ ha _ hb => uSet_mul_mem ha hb

/-- `V` as a subgroup. -/
@[expose] def vGrp (n : ℕ) (K : Type) [Field K] [Finite K] : Subgroup (GL (Fin n ⊕ Fin n) K) :=
  subgroupOfMulClosed (vSet n K) one_mem_vSet fun _ ha _ hb => vSet_mul_mem ha hb

theorem mem_uGrp [Finite K] {A : GL (Fin n ⊕ Fin n) K} : A ∈ uGrp n K ↔ A ∈ uSet n K := Iff.rfl
theorem mem_vGrp [Finite K] {A : GL (Fin n ⊕ Fin n) K} : A ∈ vGrp n K ↔ A ∈ vSet n K := Iff.rfl

end Tri

end CFSG.LeanEval.Ore
