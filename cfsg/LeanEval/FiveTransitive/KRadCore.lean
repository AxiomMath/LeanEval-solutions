module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Submonoid.BigOperators
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.FieldSimp

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Classical in
/-- shift operator -/
@[expose] noncomputable def kShift {F : Type} [Field F] {n : ℕ} {M : Type}
    (nbr : M → Fin n → Option (Fin n))
    (N : M → Fin n → F) (a : M) (s : F) (c : Fin n → F) : Fin n → F :=
  ∑ i, match nbr a i with
    | some j => Pi.single j (N a i * s * c i)
    | none => 0

section
variable {F : Type} [Field F] {n : ℕ} {M : Type} (nbr : M → Fin n → Option (Fin n))
  (N : M → Fin n → F)

theorem kShift_apply_of_nbr
    (hinj : ∀ a i i' j, nbr a i = some j → nbr a i' = some j → i = i')
    {a : M} {i j : Fin n} (h : nbr a i = some j) (s : F) (c : Fin n → F) :
    kShift nbr N a s c j = N a i * s * c i := by
  classical
  unfold kShift
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp [h]
  · intro i' _ hi'
    rcases h' : nbr a i' with _ | j'
    · simp
    · have : j' ≠ j := fun e => hi' (hinj a i' i j (by rw [h', e]) h)
      simp [Pi.single_apply, this]
  · simp

theorem kShift_apply_of_none {a : M} {j : Fin n} (s : F) (c : Fin n → F)
    (h : ∀ i, nbr a i ≠ some j) : kShift nbr N a s c j = 0 := by
  classical
  unfold kShift
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rcases h' : nbr a i with _ | j'
  · simp
  · have : j' ≠ j := fun e => h i (by rw [h', e])
    simp [Pi.single_apply, this]

theorem kShift_single {a : M} {i j : Fin n} (h : nbr a i = some j) (s w : F) :
    kShift nbr N a s (Pi.single i w) = Pi.single j (N a i * s * w) := by
  classical
  unfold kShift
  rw [Finset.sum_eq_single i]
  · simp [h]
  · intro i' _ hi'
    rcases h' : nbr a i' with _ | j'
    · simp
    · simp [hi']
  · simp

end

theorem kShift_irreducible {F : Type} [Field F] {n : ℕ} {M : Type}
    (nbr : M → Fin n → Option (Fin n)) (N : M → Fin n → F) (hN : ∀ a i, N a i ≠ 0)
    (hn : 2 ≤ n)
    (hinj : ∀ a i i' j, nbr a i = some j → nbr a i' = some j → i = i')
    (sep : ∀ i j, i ≠ j → ∃ a, (nbr a i).isSome ∧ nbr a j = none)
    (conn : ∀ i i', Relation.ReflTransGen (fun i i' => ∃ a, nbr a i = some i') i i')
    (W : AddSubgroup (Fin n → F))
    (hW : ∀ a (s : F) c, c ∈ W → kShift nbr N a s c ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  classical
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  have hex : ∃ c ∈ W, c ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hbot ((AddSubgroup.eq_bot_iff_forall W).2 hcon)
  -- support cardinality
  let supp : (Fin n → F) → Finset (Fin n) := fun c => Finset.univ.filter (fun i => c i ≠ 0)
  have hex' : ∃ k, ∃ c ∈ W, c ≠ 0 ∧ (supp c).card = k := by
    obtain ⟨c, hc, h0⟩ := hex
    exact ⟨_, c, hc, h0, rfl⟩
  obtain ⟨c, hcW, hc0, hcard⟩ : ∃ c ∈ W, c ≠ 0 ∧ ∀ d ∈ W, d ≠ 0 → (supp c).card ≤ (supp d).card := by
    obtain ⟨c, hc, h0, hk⟩ := Nat.find_spec hex'
    refine ⟨c, hc, h0, fun d hd hd0 => ?_⟩
    rw [hk]
    exact Nat.find_min' hex' ⟨d, hd, hd0, rfl⟩
  -- the shifted vector has smaller support
  have hlt : ∀ i j, c i ≠ 0 → c j ≠ 0 → i ≠ j → False := by
    intro i j hi hj hij
    obtain ⟨a, hai, haj⟩ := sep i j hij
    obtain ⟨i', hi'⟩ := Option.isSome_iff_exists.1 hai
    have hd : kShift nbr N a 1 c ∈ W := hW a 1 c hcW
    have hd0 : kShift nbr N a 1 c ≠ 0 := by
      intro h
      have := congrFun h i'
      rw [kShift_apply_of_nbr nbr N hinj hi'] at this
      exact mul_ne_zero (mul_ne_zero (hN a i) one_ne_zero) hi this
    have hle := hcard _ hd hd0
    -- injection from supp (kShift) into supp c \ {j}
    have hsub : (supp (kShift nbr N a 1 c)).card ≤ ((supp c).erase j).card := by
      refine Finset.card_le_card_of_injOn
        (fun k => if h : ∃ i, nbr a i = some k then h.choose else k) ?_ ?_
      · intro k hk
        simp only [supp, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hk
        have hex : ∃ i, nbr a i = some k := by
          by_contra hh
          push Not at hh
          exact hk (kShift_apply_of_none nbr N 1 c hh)
        have hch := hex.choose_spec
        simp only [Finset.coe_erase, Set.mem_diff, Set.mem_singleton_iff, dif_pos hex]
        refine ⟨?_, ?_⟩
        · simp only [supp, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
          intro h0
          apply hk
          rw [kShift_apply_of_nbr nbr N hinj hch, h0]; simp
        · intro e
          rw [e, haj] at hch
          exact absurd hch (by simp)
      · intro k hk k' hk' e
        have h1 : ∃ i, nbr a i = some k := by
          by_contra hh
          push Not at hh
          simp only [supp, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hk
          exact hk (kShift_apply_of_none nbr N 1 c hh)
        have h2 : ∃ i, nbr a i = some k' := by
          by_contra hh
          push Not at hh
          simp only [supp, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hk'
          exact hk' (kShift_apply_of_none nbr N 1 c hh)
        simp only [dif_pos h1, dif_pos h2] at e
        have := h1.choose_spec
        rw [e] at this
        rw [h2.choose_spec] at this
        exact (Option.some.inj this).symm
    have hj : j ∈ supp c := by simp [supp, hj]
    have := Finset.card_erase_lt_of_mem hj
    omega
  obtain ⟨i0, hi0⟩ : ∃ i0, c i0 ≠ 0 := by
    by_contra hh; push Not at hh; exact hc0 (funext hh)
  have hcs : c = Pi.single i0 (c i0) := by
    funext k
    by_cases hk : k = i0
    · subst hk; simp
    · rw [Pi.single_eq_of_ne hk]
      by_contra hck
      exact hlt k i0 hck hi0 hk
  -- lines
  let P : Fin n → Prop := fun i => ∀ v, Pi.single i v ∈ W
  have hstep : ∀ a i j, nbr a i = some j → (∃ w ≠ 0, Pi.single i w ∈ W) → P j := by
    rintro a i j h ⟨w, hw, hwW⟩ v
    have := hW a (v / (N a i * w)) _ hwW
    rw [kShift_single nbr N h] at this
    have e : N a i * (v / (N a i * w)) * w = v := by
      field_simp [hN a i, hw]
    rwa [e] at this
  have hstepP : ∀ a i j, nbr a i = some j → P i → P j := fun a i j h hP =>
    hstep a i j h ⟨1, one_ne_zero, hP 1⟩
  obtain ⟨j, hj⟩ : ∃ j, j ≠ i0 := by
    haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    exact exists_ne i0
  obtain ⟨a, hai, -⟩ := sep i0 j hj.symm
  obtain ⟨j1, hj1⟩ := Option.isSome_iff_exists.1 hai
  have hP1 : P j1 := hstep a i0 j1 hj1 ⟨c i0, hi0, hcs ▸ hcW⟩
  have hall : ∀ i, P i := by
    intro i
    induction conn j1 i with
    | refl => exact hP1
    | tail _ hbc ih =>
      obtain ⟨a, ha⟩ := hbc
      exact hstepP a _ _ ha ih
  apply (AddSubgroup.eq_top_iff' W).2
  intro x
  have : x = ∑ i, Pi.single i (x i) := (Finset.univ_sum_single x).symm
  rw [this]
  exact _root_.sum_mem (fun i _ => hall i (x i))

end CFSG.Applications.LeanEval.FiveTransitive
