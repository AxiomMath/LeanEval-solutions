module

public import LeanEval.Ore.Sporadic.B3B.P2cl
public import LeanEval.Ore.Sporadic.B3B.P2chk
public import Mathlib.GroupTheory.Sylow

/-!
# B3B model: `P2 = ⟨gl 0,…,gl 3⟩` has exactly `2^13` elements; every 2-element of `S` is conjugate into `P2`
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

public section

namespace CFSG.LeanEval.Ore.B3B.H3a

open scoped Matrix Pointwise

@[expose] def gl (l : ℕ) : S := wordS (PGW.getD l [])
@[expose] def P2 : Subgroup S := Subgroup.closure {gl 0, gl 1, gl 2, gl 3}
@[expose] def Pset (x : S) : Prop := ∃ k < 8192, ((x : G8) : Mat8) = mOf (pcode k)

theorem gl_mat {l : ℕ} (hl : l < 4) : (((gl l : S) : G8) : Mat8) = PGM.getD l 1 := (gensOK l hl).symm

theorem Pset_mul {x : S} (hx : Pset x) {l : ℕ} (hl : l < 4) : Pset (x * gl l) := by
  obtain ⟨k, hk, e⟩ := hx
  obtain ⟨h1, h2⟩ := cl_facts hk hl
  refine ⟨pnx k l, h1, ?_⟩
  simp only [Subgroup.coe_mul, Units.val_mul]
  rw [e, gl_mat hl, h2]

theorem Pset_pow {x : S} (hx : Pset x) {l : ℕ} (hl : l < 4) (n : ℕ) : Pset (x * (gl l) ^ n) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ, ← mul_assoc]
    exact Pset_mul ih hl

theorem Pset_inv {x : S} (hx : Pset x) {l : ℕ} (hl : l < 4) : Pset (x * (gl l)⁻¹) := by
  haveI : Finite S := inferInstance
  have hpos : 0 < orderOf (gl l) := orderOf_pos _
  have : (gl l)⁻¹ = (gl l) ^ (orderOf (gl l) - 1) := by
    refine (inv_eq_of_mul_eq_one_right ?_)
    rw [← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
  rw [this]
  exact Pset_pow hx hl _

theorem Pset_one : Pset (1 : S) := ⟨PI0, rootOK.2.1, by rw [rootOK.2.2]; rfl⟩

theorem Pset_of_mem {x : S} (hx : x ∈ P2) : Pset x := by
  have key : ∀ y : S, y ∈ ({gl 0, gl 1, gl 2, gl 3} : Set S) → ∃ l, l < 4 ∧ y = gl l := by
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨0, by norm_num, rfl⟩
    · exact ⟨1, by norm_num, rfl⟩
    · exact ⟨2, by norm_num, rfl⟩
    · exact ⟨3, by norm_num, rfl⟩
  refine Subgroup.closure_induction_right (p := fun x _ => Pset x) Pset_one ?_ ?_ hx
  · intro x _ y hy hxp
    obtain ⟨l, hl, rfl⟩ := key y hy
    exact Pset_mul hxp hl
  · intro x _ y hy hxp
    obtain ⟨l, hl, rfl⟩ := key y hy
    exact Pset_inv hxp hl

theorem tree_facts {k : ℕ} (hk : k < 8192) :
    k = PI0 ∨ (pdep (ppar k) + 1 = pdep k ∧ ppar k < 8192 ∧ plet k < 4 ∧ pnx (ppar k) (plet k) = k) := by
  have h := List.all_eq_true.1 treeOK k (List.mem_range.2 hk)
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  rcases h with h | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, h2, h3, h4⟩

theorem reach : ∀ d : ℕ, ∀ k < 8192, pdep k = d → ∃ p ∈ P2, ((p : G8) : Mat8) = mOf (pcode k) := by
  intro d
  induction d with
  | zero =>
    intro k hk hd
    rcases tree_facts hk with h | ⟨h1, -, -, -⟩
    · subst h
      exact ⟨1, P2.one_mem, by rw [rootOK.2.2]; rfl⟩
    · omega
  | succ d ih =>
    intro k hk hd
    rcases tree_facts hk with h | ⟨h1, h2, h3, h4⟩
    · subst h; have := rootOK.1; omega
    · obtain ⟨p, hp, e⟩ := ih (ppar k) h2 (by omega)
      refine ⟨p * gl (plet k), P2.mul_mem hp (Subgroup.subset_closure ?_), ?_⟩
      · have : plet k = 0 ∨ plet k = 1 ∨ plet k = 2 ∨ plet k = 3 := by omega
        rcases this with h | h | h | h <;> rw [h] <;> simp
      · obtain ⟨-, h6⟩ := cl_facts h2 h3
        simp only [Subgroup.coe_mul, Units.val_mul]
        rw [e, gl_mat h3, h6, h4]

theorem code_inj {k k' : ℕ} (hk : k < 8192) (hk' : k' < 8192) (h : mOf (pcode k) = mOf (pcode k')) : k = k' := by
  have e1 := Nat.eq_of_beq_eq_true (List.all_eq_true.1 encOK k (List.mem_range.2 hk))
  have e2 := Nat.eq_of_beq_eq_true (List.all_eq_true.1 encOK k' (List.mem_range.2 hk'))
  have hc : pcode k = pcode k' := by rw [← e1, ← e2, h]
  have mono : ∀ a b, a < b → b < 8192 → pcode a < pcode b := by
    intro a b hab hb
    induction b with
    | zero => omega
    | succ b ih =>
      have hs := Nat.blt_eq ▸ List.all_eq_true.1 sortedOK b (List.mem_range.2 (by omega))
      rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | h
      · exact lt_trans (ih h (by omega)) hs
      · rw [h]; exact hs
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · exact absurd hc (ne_of_lt (mono k k' hl hk'))
  · exact absurd hc.symm (ne_of_lt (mono k' k hl hk))

theorem card_P2 : Nat.card P2 = 8192 := by
  haveI : Finite P2 := inferInstance
  apply le_antisymm
  · -- injection into Fin 8192
    have hex : ∀ p : P2, ∃ k : Fin 8192, ((p.1 : G8) : Mat8) = mOf (pcode k) := by
      intro p
      obtain ⟨k, hk, e⟩ := Pset_of_mem p.2
      exact ⟨⟨k, hk⟩, e⟩
    choose f hf using hex
    have hinj : Function.Injective f := by
      intro p q h
      apply Subtype.ext
      apply Subtype.ext
      apply Units.ext
      rw [hf p, hf q, h]
    simpa using Nat.card_le_card_of_injective f hinj
  · have hex : ∀ k : Fin 8192, ∃ p : P2, ((p.1 : G8) : Mat8) = mOf (pcode k) := by
      intro k
      obtain ⟨p, hp, e⟩ := reach (pdep k) k k.2 rfl
      exact ⟨⟨p, hp⟩, e⟩
    choose g hg using hex
    have hinj : Function.Injective g := by
      intro k k' h
      apply Fin.ext
      exact code_inj k.2 k'.2 (by rw [← hg k, ← hg k', h])
    simpa using Nat.card_le_card_of_injective g hinj

theorem P2_pgroup : IsPGroup 2 P2 := IsPGroup.of_card (n := 13) (by rw [card_P2]; norm_num)

/-- every element of `S` of 2-power order is conjugate into `P2` (needs `|S| = 3317760`) -/
theorem two_conj (hS : Nat.card S = 3317760) {A : S} (hA : ∃ n : ℕ, orderOf A = 2 ^ n) :
    ∃ g : S, g * A * g⁻¹ ∈ P2 := by
  haveI : Finite S := inferInstance
  have hidx : ¬ 2 ∣ P2.index := by
    have h := P2.card_mul_index
    rw [hS, card_P2] at h
    intro hd
    obtain ⟨c, hc⟩ := hd
    omega
  let P : Sylow 2 S := P2_pgroup.toSylow hidx
  have hz : IsPGroup 2 (Subgroup.zpowers A) := by
    obtain ⟨n, hn⟩ := hA
    exact IsPGroup.of_card (n := n) (by rw [Nat.card_zpowers, hn])
  obtain ⟨Q, hQ⟩ := hz.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq S Q P
  refine ⟨g, ?_⟩
  have hAQ : A ∈ (Q : Subgroup S) := hQ (Subgroup.mem_zpowers A)
  have h2 := congrArg (fun R : Sylow _ S => (R : Subgroup S)) hg
  change Subgroup.map (MulAut.conj g).toMonoidHom (Q : Subgroup S) = (P : Subgroup S) at h2
  have h3 : (MulAut.conj g).toMonoidHom A ∈ Subgroup.map (MulAut.conj g).toMonoidHom (Q : Subgroup S) :=
    Subgroup.mem_map_of_mem _ hAQ
  rw [h2] at h3
  exact h3

end CFSG.LeanEval.Ore.B3B.H3a
