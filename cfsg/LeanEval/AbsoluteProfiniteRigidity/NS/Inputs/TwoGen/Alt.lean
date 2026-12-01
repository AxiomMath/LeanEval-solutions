module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.TwoGen.Skeleton
public import CFSG.Quasithin.H13.VolIAltCoverChain
public import CFSG.LocalAnalysis.ComponentInitial.GroupAlternatingCoverPerm

/-! # Leaf ALT: `A_n` is 2-generated

`A_n = ⟨(0 1 2), c⟩` with `c` the `n`-cycle (`n` odd) or the `(n-1)`-cycle on `{1,…,n-1}` (`n` even). -/

public section

namespace NikolovSegal.TwoGen

open Equiv Equiv.Perm Subgroup
open Fin.NatCast

universe u

theorem genBy_two_of_le {n : ℕ} (a b : Perm (Fin n)) (ha : a ∈ alternatingGroup (Fin n))
    (hb : b ∈ alternatingGroup (Fin n))
    (h : alternatingGroup (Fin n) ≤ closure ({a, b} : Set (Perm (Fin n)))) :
    GenBy 2 (alternatingGroup (Fin n)) := by
  refine ⟨![⟨a, ha⟩, ⟨b, hb⟩], ?_⟩
  apply Subgroup.map_injective (alternatingGroup (Fin n)).subtype_injective
  rw [MonoidHom.map_closure, ← Set.range_comp, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have hr : (alternatingGroup (Fin n)).subtype ∘ ![⟨a, ha⟩, ⟨b, hb⟩] =
      ![a, b] := by
    ext i; fin_cases i <;> rfl
  rw [hr]
  have hs : Set.range ![a, b] = ({a, b} : Set (Perm (Fin n))) := by
    ext x; simp [Fin.exists_fin_two]; tauto
  rw [hs]
  refine le_antisymm ?_ h
  rw [Subgroup.closure_le]
  rintro x (rfl | rfl) <;> assumption

/-! ### Odd case -/

theorem finRotate_pow_apply {m : ℕ} (k : ℕ) (x : Fin (m + 1)) :
    ((finRotate (m + 1)) ^ k) x = x + (k : Fin (m + 1)) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Perm.mul_apply, ih, finRotate_apply]
    push_cast
    rw [add_assoc, add_comm (1 : Fin (m + 1)) (k : Fin (m + 1))]

theorem conj_tri {α : Type*} [DecidableEq α] (f : Perm α) (a b c : α) :
    f * (swap a c * swap a b) * f⁻¹ = swap (f a) (f c) * swap (f a) (f b) := by
  rw [swap_apply_apply, swap_apply_apply]; group

theorem genBy_alt_odd (m : ℕ) (hm : 4 ≤ m) (hodd : Odd (m + 1)) :
    GenBy 2 (alternatingGroup (Fin (m + 1))) := by
  haveI : NeZero (m + 1) := ⟨by omega⟩
  set r : Perm (Fin (m + 1)) := finRotate (m + 1) with hr
  set t : Perm (Fin (m + 1)) := swap 0 2 * swap 0 1 with ht
  have hn : 3 ≤ m + 1 := by omega
  have hr_alt : r ∈ alternatingGroup (Fin (m + 1)) := by
    rw [hr, mem_alternatingGroup, sign_finRotate]
    obtain ⟨j, hj⟩ := hodd
    have : m = 2 * j := by omega
    subst this; simp [pow_mul]
  have h2 : (2 : Fin (m + 1)) ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp [Fin.val_ofNat, Nat.mod_eq_of_lt (show 2 < m + 1 by omega)] at this
  have h1 : (1 : Fin (m + 1)) ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have h21 : (2 : Fin (m + 1)) ≠ 1 := by
    intro h; have := congrArg Fin.val h; simp [Fin.val_ofNat, Nat.mod_eq_of_lt (show 2 < m + 1 by omega), Nat.mod_eq_of_lt (show 1 < m + 1 by omega)] at this
  have ht_alt : t ∈ alternatingGroup (Fin (m + 1)) :=
    (isThreeCycle_swap_mul_swap_same h2.symm h1.symm h21).mem_alternatingGroup
  refine genBy_two_of_le t r ht_alt hr_alt ?_
  have key : ∀ i : Fin ((m + 1) / 2), CFSG.Quasithin.H13.VolI.altChainTri hn i ∈
      closure ({t, r} : Set (Perm (Fin (m + 1)))) := by
    intro i
    set a := CFSG.Quasithin.H13.VolI.altChainPt (m + 1) i with ha
    have hlt := CFSG.Quasithin.H13.VolI.altChainPt_add_two_lt hn i
    have e : CFSG.Quasithin.H13.VolI.altChainTri hn i = (r ^ a) * t * (r ^ a)⁻¹ := by
      rw [ht, conj_tri]
      unfold CFSG.Quasithin.H13.VolI.altChainTri GL83.PiGen.tri
      simp only [hr, finRotate_pow_apply, zero_add]
      have hlt' : a + 2 < m + 1 := hlt
      have e0 : CFSG.Quasithin.H13.VolI.altChainFin hn i 0 = (a : Fin (m + 1)) :=
        Fin.ext (by simp [CFSG.Quasithin.H13.VolI.altChainFin, ← ha, Nat.mod_eq_of_lt (show a < m + 1 by omega)])
      have e1 : CFSG.Quasithin.H13.VolI.altChainFin hn i 1 = 1 + (a : Fin (m + 1)) :=
        Fin.ext (by simp [CFSG.Quasithin.H13.VolI.altChainFin, ← ha, Fin.val_add, Fin.val_ofNat,
          Nat.mod_eq_of_lt (show a < m + 1 by omega), Nat.mod_eq_of_lt (show 1 < m + 1 by omega),
          Nat.mod_eq_of_lt (show a + 1 < m + 1 by omega), Nat.mod_eq_of_lt (show 1 + a < m + 1 by omega), add_comm])
      have e2 : CFSG.Quasithin.H13.VolI.altChainFin hn i 2 = 2 + (a : Fin (m + 1)) :=
        Fin.ext (by simp [CFSG.Quasithin.H13.VolI.altChainFin, ← ha, Fin.val_add, Fin.val_ofNat,
          Nat.mod_eq_of_lt (show a < m + 1 by omega), Nat.mod_eq_of_lt (show 2 < m + 1 by omega),
          Nat.mod_eq_of_lt (show a + 2 < m + 1 by omega), Nat.mod_eq_of_lt (show 2 + a < m + 1 by omega), add_comm])
      rw [e0, e1, e2]
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.pow_mem _ (subset_closure (by simp)) _)
      (subset_closure (by simp))) (Subgroup.inv_mem _ (Subgroup.pow_mem _ (subset_closure (by simp)) _))
  intro g hg
  have := CFSG.Quasithin.H13.VolI.alternatingGroup_le_closure_altChainTri hn hg
  refine (Subgroup.closure_le _).2 ?_ this
  rintro _ ⟨i, rfl⟩
  exact key i

/-! ### Even case -/

section Even

variable (k : ℕ)

/-- the `(k+1)`-cycle `1 → 2 → … → k+1 → 1` fixing `0`. -/
def evenCyc : Perm (Fin (k + 2)) := finRotate (k + 2) * swap 0 (Fin.last (k + 1))

theorem evenCyc_zero : evenCyc k 0 = 0 := by
  simp [evenCyc, Perm.mul_apply, swap_apply_left, finRotate_last]

theorem evenCyc_val (x : Fin (k + 2)) (h1 : 1 ≤ x.val) (h2 : x.val ≤ k) :
    (evenCyc k x).val = x.val + 1 := by
  have h0 : x ≠ 0 := fun h => by simp [h] at h1
  have hl : x ≠ Fin.last (k + 1) := fun h => by simp [h] at h2
  simp only [evenCyc, Perm.mul_apply, swap_apply_of_ne_of_ne h0 hl, finRotate_apply]
  rw [Fin.val_add_one_of_lt]
  rw [Fin.lt_def, Fin.val_last]; omega

theorem evenCyc_pow_zero (j : ℕ) : (evenCyc k ^ j) 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ, Perm.mul_apply, evenCyc_zero, ih]

theorem evenCyc_pow_val (j : ℕ) : ∀ x : Fin (k + 2), 1 ≤ x.val → x.val + j ≤ k + 1 →
    ((evenCyc k ^ j) x).val = x.val + j := by
  induction j with
  | zero => intro x _ _; simp
  | succ j ih =>
    intro x h1 h2
    rw [pow_succ, Perm.mul_apply]
    have := evenCyc_val k x h1 (by omega)
    rw [ih _ (by omega) (by omega), this]; ring

theorem evenCyc_mem_alt (hk : Odd (k + 1)) : evenCyc k ∈ alternatingGroup (Fin (k + 2)) := by
  rw [evenCyc, mem_alternatingGroup, map_mul, sign_finRotate, sign_swap (by simp [Fin.ext_iff])]
  obtain ⟨j, hj⟩ := hk
  have : k + 2 - 1 = 2 * j + 1 := by omega
  rw [this]; simp [pow_succ, pow_mul]

theorem genBy_alt_even (k : ℕ) (hk : 3 ≤ k) (hodd : Odd (k + 1)) :
    GenBy 2 (alternatingGroup (Fin (k + 2))) := by
  set c := evenCyc k with hc
  set t : Perm (Fin (k + 2)) := swap 0 (⟨2, by omega⟩ : Fin (k + 2)) * swap 0 1 with ht
  have hal := CFSG.LocalAnalysis.ComponentInitial.closure_altThreeCyclePerm (n := k)
  have htalt : t ∈ alternatingGroup (Fin (k + 2)) :=
    (CFSG.LocalAnalysis.ComponentInitial.isThreeCycle_altThreeCyclePerm
      (n := k) ⟨0, by omega⟩).mem_alternatingGroup
  refine genBy_two_of_le t c htalt (evenCyc_mem_alt k hodd) ?_
  set H := closure ({t, c} : Set (Perm (Fin (k + 2)))) with hH
  have htH : t ∈ H := subset_closure (by simp)
  have hcH : c ∈ H := subset_closure (by simp)
  -- g j = swap 0 (j+1) * swap 0 j
  have hg : ∀ j : ℕ, 1 ≤ j → j ≤ k → ∀ (h1 : j < k + 2) (h2 : j + 1 < k + 2),
      swap (0 : Fin (k + 2)) ⟨j + 1, h2⟩ * swap 0 ⟨j, h1⟩ ∈ H := by
    intro j hj1 hjk h1 h2
    have e : swap (0 : Fin (k + 2)) ⟨j + 1, h2⟩ * swap 0 ⟨j, h1⟩ = (c ^ (j - 1)) * t * (c ^ (j - 1))⁻¹ := by
      rw [ht, conj_tri, evenCyc_pow_zero]
      have e1 : (c ^ (j - 1)) (1 : Fin (k + 2)) = ⟨j, h1⟩ :=
        Fin.ext (by
          have : ((c ^ (j - 1)) (1 : Fin (k + 2))).val = (1 : Fin (k + 2)).val + (j - 1) :=
            evenCyc_pow_val k (j - 1) 1 (by simp) (by simp; omega)
          simp at this; simp; omega)
      have e2 : (c ^ (j - 1)) (⟨2, by omega⟩ : Fin (k + 2)) = ⟨j + 1, h2⟩ :=
        Fin.ext (by
          have : ((c ^ (j - 1)) (⟨2, by omega⟩ : Fin (k + 2))).val = 2 + (j - 1) :=
            evenCyc_pow_val k (j - 1) ⟨2, by omega⟩ (by simp) (by simp; omega)
          show _ = j + 1
          omega)
      rw [e1, e2]
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.pow_mem _ hcH _) htH)
      (Subgroup.inv_mem _ (Subgroup.pow_mem _ hcH _))
  have hu : ∀ i : ℕ, ∀ hi : i < k, swap (0 : Fin (k + 2)) ⟨i + 2, by omega⟩ * swap 0 1 ∈ H := by
    intro i
    induction i with
    | zero => intro _; exact htH
    | succ i ih =>
      intro hi
      have := Subgroup.mul_mem _ (hg (i + 2) (by omega) (by omega) (by omega) (by omega)) (ih (by omega))
      convert this using 1
      rw [mul_assoc, swap_mul_self_mul]
  rw [← hal]
  refine (Subgroup.closure_le _).2 ?_
  rintro _ ⟨i, rfl⟩
  exact hu i i.2

end Even

theorem genBy_alt_proof (n : ℕ) (hn : 5 ≤ n) : GenBy 2 (alternatingGroup (Fin n)) := by
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨j, hj⟩ := he
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact genBy_alt_even k (by omega) ⟨j - 1, by omega⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact genBy_alt_odd m (by omega) ho

end NikolovSegal.TwoGen
