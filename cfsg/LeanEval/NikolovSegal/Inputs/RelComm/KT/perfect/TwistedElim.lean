module

public import LeanEval.NikolovSegal.Inputs.RelComm.KT.perfect.TwistedElimData
public import LeanEval.NikolovSegal.Inputs.RelComm.KT.perfect.TwistedSubst

/-! # The elimination word `U_n` and NS12 Claim 1 -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

open KeyThm KeyThm.QSS
open scoped Classical

variable {S : Type u} [Group S] {I : Type u} [Fintype I] [DecidableEq I]

namespace ElimData

variable {L : ℕ} {σ : Fin L → Equiv.Perm I} {a : Fin L → I → MulAut S} {r : I → ℕ} {t : I}
  (E : ElimData σ a r t)

theorem δ_const (j : Fin L) {s s' : I} (h : (σ j).SameCycle s s') : E.δ j s = E.δ j s' := by
  obtain ⟨k, hk⟩ := h
  rw [← hk]
  have hp : ∀ x, E.δ j (σ j x) = E.δ j x := E.hδ2 j
  have hm : ∀ x, E.δ j ((σ j)⁻¹ x) = E.δ j x := fun x => by
    rw [← hp ((σ j)⁻¹ x)]; simp
  have : ∀ k : ℤ, E.δ j (((σ j) ^ k) s) = E.δ j s := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hp, ih]
    | pred n ih =>
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hm, ih]
  exact (this k).symm

theorem δ_δ (j : Fin L) (u : I) : E.δ j (E.δ j u) = E.δ j u :=
  E.δ_const j (E.hδ1 j u).symm

theorem δ_t (j : Fin L) : E.δ j t = t :=
  E.hr (le_antisymm (E.hδmin j t) (E.hrt _))

/-- A point `k ≠ d` with representative `d` has larger rank than `d`. -/
theorem rank_lt_of_δ {j : Fin L} {k d : I} (h : E.δ j k = d) (hk : k ≠ d) : r d < r k := by
  subst h
  exact lt_of_le_of_ne (E.hδmin j k) fun h => hk (E.hr h).symm

theorem par_lt {s : I} (hs : s ≠ t) : r (E.δ (E.ι s) s) < r s :=
  E.rank_lt_of_δ rfl (fun h => E.hι s hs h.symm)

theorem Sp_iff {j : Fin L} {s : I} (hs : s ≠ t) : E.Sp (j, s) ↔ j = E.ι s := by
  simp [Sp, hs]

/-- Derivative of `y` at the slot `(j,s)`. -/
def dv (_E : ElimData σ a r t) (y : Fin L → I → S) (j : Fin L) (s : I) : S := (y j s)⁻¹ * a j s (y
    j (σ j s))

theorem val_nonrep (y : Fin L → I → S) {j : Fin L} {s : I} (h : E.δ j s ≠ s) :
    E.val y (Sum.inl (j, s)) = E.dv y j s := by
  simp [val, h, dv]

/-- The block `Y_{j,d}` for a representative `d`. -/
noncomputable def Yrep (j : Fin L) (d : I) : Word (Fin L × I ⊕ {s : I // s ≠ t}) (MulAut S) :=
  [⟨Sum.inl (j, d), true, 1⟩, ⟨Sum.inl (j, d), false, E.θ j d⟩] ++
    (E.ks j d).map fun p => ⟨Sum.inl (j, p.1), true, p.2⟩

/-- The block `Y_{j,s}`: the word for the derivative `D_j(s)`. -/
noncomputable def Yblock (j : Fin L) (s : I) : Word (Fin L × I ⊕ {s : I // s ≠ t}) (MulAut S) :=
  if E.δ j s = s then E.Yrep j s else [⟨Sum.inl (j, s), false, 1⟩]

theorem ev_Yblock (y : Fin L → I → S) (j : Fin L) (s : I) (hsp : ¬ E.Sp (j, s)) :
    Word.ev (E.val y) (E.Yblock j s) = E.dv y j s := by
  unfold Yblock
  split_ifs with h
  · unfold Yrep
    rw [Word.ev_append]
    unfold dv
    rw [E.hks_val j s h (y j)]
    have h1 : Word.ev (E.val y) [(⟨Sum.inl (j, s), true, 1⟩ : Letter _ (MulAut S)),
        ⟨Sum.inl (j, s), false, E.θ j s⟩] = (y j s)⁻¹ * E.θ j s (y j s) := by
      simp [Word.ev, Letter.ev, val, h]
    rw [h1]
    congr 1
    simp only [Word.ev, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p hp
    have hk := (E.hks_mem j s p.1 h).1 (List.mem_map_of_mem hp)
    have hne : E.δ j p.1 ≠ p.1 := by rw [hk.1]; exact fun e => hk.2 e.symm
    simp [Letter.ev, E.val_nonrep y hne, dv]
  · simp [Word.ev, Letter.ev, E.val_nonrep y h, dv]

theorem cnt_ks (j : Fin L) (d : I) (j' : Fin L) (u' : I) (b : Bool) :
    Word.cnt ((E.ks j d).map fun p => (⟨Sum.inl (j, p.1), true, p.2⟩ :
      Letter (Fin L × I ⊕ {s : I // s ≠ t}) (MulAut S))) (Sum.inl (j', u')) b =
      if b = true ∧ j' = j ∧ u' ∈ (E.ks j d).map Prod.fst then 1 else 0 := by
  have hnd := E.hks_nodup j d
  have h1 : Word.cnt ((E.ks j d).map fun p => (⟨Sum.inl (j, p.1), true, p.2⟩ :
      Letter (Fin L × I ⊕ {s : I // s ≠ t}) (MulAut S))) (Sum.inl (j', u')) b =
      if b = true ∧ j' = j then ((E.ks j d).map Prod.fst).count u' else 0 := by
    simp only [Word.cnt, List.countP_map, List.count_eq_countP, List.countP_map]
    by_cases hb : b = true ∧ j' = j
    · rw [if_pos hb]
      obtain ⟨rfl, rfl⟩ := hb
      refine List.countP_congr fun p _ => ?_
      by_cases hp : p.1 = u' <;> simp [hp]
    · rw [if_neg hb, List.countP_eq_zero]
      intro p _
      simp only [Function.comp_apply, decide_eq_true_eq, not_and]
      intro h
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      exact fun h' => hb ⟨h'.symm, h.1.symm⟩
  rw [h1]
  by_cases h : b = true ∧ j' = j
  · by_cases hm : u' ∈ (E.ks j d).map Prod.fst
    · rw [if_pos h, List.count_eq_one_of_mem hnd hm, if_pos ⟨h.1, h.2, hm⟩]
    · rw [if_pos h, List.count_eq_zero.2 hm, if_neg (fun h' => hm h'.2.2)]
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.1⟩)]

theorem cnt_nil' {Var P : Type*} {Θ : Type*} (n : Var ⊕ P) (b : Bool) :
    Word.cnt ([] : Word (Var ⊕ P) Θ) n b = 0 := by simp [Word.cnt]

theorem cnt_Yblock_false (j : Fin L) (s : I) (j' : Fin L) (u' : I) :
    Word.cnt (E.Yblock j s) (Sum.inl (j', u')) false = if j' = j ∧ u' = s then 1 else 0 := by
  unfold Yblock
  by_cases h : E.δ j s = s
  · rw [if_pos h]
    unfold Yrep
    rw [cnt_append_eq, E.cnt_ks, cnt_cons_eq, cnt_cons_eq, cnt_nil']
    rcases eq_or_ne j' j with rfl | h1 <;> rcases eq_or_ne u' s with rfl | h2
    · simp
    · simp [h2, h2.symm]
    · simp [h1, h1.symm]
    · simp [h1, h1.symm]
  · rw [if_neg h, cnt_cons_eq, cnt_nil']
    rcases eq_or_ne j' j with rfl | h1 <;> rcases eq_or_ne u' s with rfl | h2
    · simp
    · simp [h2, h2.symm]
    · simp [h1, h1.symm]
    · simp [h1, h1.symm]

theorem cnt_Yblock_true (j : Fin L) (s : I) (j' : Fin L) (u' : I) :
    Word.cnt (E.Yblock j s) (Sum.inl (j', u')) true = if j' = j ∧ E.δ j u' = s then 1 else 0 := by
  unfold Yblock
  by_cases h : E.δ j s = s
  · rw [if_pos h]
    unfold Yrep
    rw [cnt_append_eq, E.cnt_ks, cnt_cons_eq, cnt_cons_eq, cnt_nil']
    have hmem := E.hks_mem j s u' h
    by_cases h1 : j' = j
    · subst h1
      by_cases h2 : u' = s
      · subst h2
        have hn : u' ∉ (E.ks j' u').map Prod.fst := fun hh => (hmem.1 hh).2 rfl
        simp [h, hn]
      · by_cases h3 : E.δ j' u' = s
        · have hy := hmem.2 ⟨h3, h2⟩
          simp [h2, h3, hy, Ne.symm h2]
        · have hy : u' ∉ (E.ks j' s).map Prod.fst := fun hh => h3 (hmem.1 hh).1
          simp [h2, h3, hy, Ne.symm h2]
    · simp [h1, Ne.symm h1]
  · rw [if_neg h, cnt_cons_eq, cnt_nil']
    by_cases h1 : j' = j
    · subst h1
      have : E.δ j' u' ≠ s := fun h3 => h (by rw [← h3, E.δ_δ])
      simp [this]
    · simp [h1, Ne.symm h1]

theorem cnt_Yblock_true' (j : Fin L) (s : I) (j' : Fin L) (u' : I) :
    Word.cnt (E.Yblock j s) (Sum.inl (j', u')) true = if j' = j ∧ E.δ j' u' = s then 1 else 0 := by
  rw [cnt_Yblock_true]
  by_cases h : j' = j
  · subst h; rfl
  · simp [h]

/-- The word `Z_s` with value `D_{ι s}(s)⁻¹` (equation `S(s)`). -/
noncomputable def Zw (s : {s : I // s ≠ t}) : Word (Fin L × I ⊕ {s : I // s ≠ t}) (MulAut S) :=
  (((List.finRange L).drop (E.ι s.1 + 1)).flatMap fun j => E.Yblock j s.1) ++
    [⟨Sum.inr s, true, 1⟩] ++
    (((List.finRange L).take (E.ι s.1)).flatMap fun j => E.Yblock j s.1)

/-- The initial word `U_1 = ∏_j Y_{j,t}`. -/
noncomputable def U0 : Word (Fin L × I ⊕ {s : I // s ≠ t}) (MulAut S) :=
  (List.finRange L).flatMap fun j => E.Yblock j t

theorem finRange_split (k : Fin L) :
    List.finRange L = (List.finRange L).take k ++ [k] ++ (List.finRange L).drop (k + 1) := by
  have h1 := List.take_append_drop k (List.finRange L)
  have h2 : (List.finRange L).drop k = k :: (List.finRange L).drop (k + 1) := by
    rw [List.drop_eq_getElem_cons (by simp)]
    simp
  rw [List.append_assoc, List.singleton_append, ← h2, h1]

theorem ev_flatMap {N : Type*} {G : Type*} [Group G] {Θ : Type*} [Group Θ]
    [MulDistribMulAction Θ G] (a : N → G) {α : Type*} (l : List α) (g : α → Word N Θ) :
    Word.ev a (l.flatMap g) = (l.map fun x => Word.ev a (g x)).prod := by
  induction l with
  | nil => simp [Word.ev]
  | cons x l ih => simp [Word.ev_append, ih]

theorem twDeriv_apply (y : Fin L → I → S) (s : I) :
    twDeriv σ a y s = prodFin fun j => E.dv y j s := by
  unfold twDeriv prodFin
  rw [Pi.list_prod_apply]
  simp [List.map_ofFn, Function.comp_def, dv, twAct]

theorem ev_Zw (y : Fin L → I → S) (s : {s : I // s ≠ t}) :
    Word.ev (E.val y) (E.Zw s) = (E.val y (Sum.inl (E.ι s.1, s.1)))⁻¹ := by
  have hnr : E.δ (E.ι s.1) s.1 ≠ s.1 := E.hι s.1 s.2
  have hsp : ∀ j, j ≠ E.ι s.1 → ¬ E.Sp (j, s.1) := fun j hj hs => hj ((E.Sp_iff s.2).1 hs)
  set k := E.ι s.1 with hk
  have hsplit := finRange_split k
  have hnd : ((List.finRange L).take k ++ [k] ++ (List.finRange L).drop (k + 1)).Nodup := by
    rw [← hsplit]; exact List.nodup_finRange L
  simp only [List.nodup_append, List.mem_append, List.mem_singleton] at hnd
  have hlo : ∀ j ∈ (List.finRange L).take k, j ≠ k := fun j hj e => by
    exact hnd.1.2.2 j hj k rfl e
  have hhi : ∀ j ∈ (List.finRange L).drop (k + 1), j ≠ k := fun j hj e => by
    exact hnd.2.2 k (Or.inr rfl) j hj e.symm
  have hprod : ∀ l : List (Fin L), (∀ j ∈ l, j ≠ k) →
      Word.ev (E.val y) (l.flatMap fun j => E.Yblock j s.1) = (l.map fun j => E.dv y j s.1).prod :=
          by
    intro l hl
    rw [ev_flatMap]
    congr 1
    apply List.map_congr_left
    intro j hj
    exact E.ev_Yblock y j s.1 (hsp j (hl j hj))
  unfold Zw
  rw [Word.ev_append, Word.ev_append, hprod _ hhi, hprod _ hlo]
  have hz : Word.ev (E.val y) [(⟨Sum.inr s, true, 1⟩ : Letter (Fin L × I ⊕ {s : I // s ≠ t})
      (MulAut S))] =
      (prodFin fun j => E.dv y j s.1)⁻¹ := by
    simp [Word.ev, Letter.ev, val, E.twDeriv_apply y s.1]
  rw [hz, E.val_nonrep y hnr]
  have hP : (prodFin fun j => E.dv y j s.1) =
      (((List.finRange L).take k).map fun j => E.dv y j s.1).prod * E.dv y k s.1 *
        (((List.finRange L).drop (k + 1)).map fun j => E.dv y j s.1).prod := by
    unfold prodFin
    rw [List.ofFn_eq_map]
    conv_lhs => rw [hsplit]
    simp [List.map_append, List.prod_append]
  rw [hP]
  simp only [dv] at *
  group

theorem cnt_flatMap {Var P : Type*} {Θ : Type*} {α : Type*} (l : List α)
    (g : α → Word (Var ⊕ P) Θ) (n : Var ⊕ P) (b : Bool) :
    Word.cnt (l.flatMap g) n b = (l.map fun x => Word.cnt (g x) n b).sum := by
  induction l with
  | nil => simp [Word.cnt]
  | cons x l ih => simp [cnt_append_eq, ih]

theorem sum_ite_nodup {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup) (x : α) (P : Prop)
    [Decidable P] :
    (l.map fun j => if x = j ∧ P then 1 else 0).sum = if x ∈ l ∧ P then 1 else 0 := by
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons, ih hl.2, List.mem_cons]
    by_cases hx : x = y
    · subst hx
      simp [hl.1]
    · simp [hx, Ne.symm hx]

theorem cnt_Zw (s : {s : I // s ≠ t}) (j' : Fin L) (u' : I) :
    (Word.cnt (E.Zw s) (Sum.inl (j', u')) false = if u' = s.1 ∧ j' ≠ E.ι s.1 then 1 else 0) ∧
    (Word.cnt (E.Zw s) (Sum.inl (j', u')) true =
      if E.δ j' u' = s.1 ∧ j' ≠ E.ι s.1 then 1 else 0) := by
  obtain ⟨k, hk⟩ : ∃ k, k = E.ι s.1 := ⟨_, rfl⟩
  have hsplit := finRange_split k
  have hnd : ((List.finRange L).take k ++ [k] ++ (List.finRange L).drop (k + 1)).Nodup := by
    rw [← hsplit]; exact List.nodup_finRange L
  have hnd' := hnd
  simp only [List.nodup_append, List.mem_append, List.mem_singleton] at hnd'
  have hmem : (j' ∈ (List.finRange L).drop (k + 1) ∨ j' ∈ (List.finRange L).take k) ↔ j' ≠ k := by
    have : j' ∈ List.finRange L := List.mem_finRange j'
    rw [hsplit] at this
    simp only [List.mem_append, List.mem_singleton] at this
    constructor
    · rintro (h | h) e
      · exact hnd'.2.2 k (Or.inr rfl) j' h e.symm
      · exact hnd'.1.2.2 j' h k rfl e
    · intro hne
      rcases this with (h | h) | h
      · exact Or.inr h
      · exact absurd h hne
      · exact Or.inl h
  have hdisj : ¬ (j' ∈ (List.finRange L).drop (k + 1) ∧ j' ∈ (List.finRange L).take k) := by
    rintro ⟨h1, h2⟩
    exact hnd'.2.2 j' (Or.inl h2) j' h1 rfl
  have hnd1 : ((List.finRange L).take k).Nodup := hnd'.1.1
  have hnd2 : ((List.finRange L).drop (k + 1)).Nodup := hnd'.2.1
  unfold Zw
  rw [← hk]
  constructor
  · rw [cnt_append_eq, cnt_append_eq, cnt_flatMap, cnt_flatMap]
    simp only [E.cnt_Yblock_false]
    rw [sum_ite_nodup _ hnd2, sum_ite_nodup _ hnd1, cnt_cons_eq, cnt_nil']
    by_cases ha : j' ∈ (List.finRange L).drop (k + 1)
    · have hb : j' ∉ (List.finRange L).take k := fun hb => hdisj ⟨ha, hb⟩
      by_cases hu : u' = s.1 <;> simp [ha, hb, hu, ← hmem]
    · by_cases hb : j' ∈ (List.finRange L).take k <;> by_cases hu : u' = s.1 <;>
        simp [ha, hb, hu, ← hmem]
  · rw [cnt_append_eq, cnt_append_eq, cnt_flatMap, cnt_flatMap]
    simp only [E.cnt_Yblock_true']
    rw [sum_ite_nodup _ hnd2, sum_ite_nodup _ hnd1, cnt_cons_eq, cnt_nil']
    by_cases ha : j' ∈ (List.finRange L).drop (k + 1)
    · have hb : j' ∉ (List.finRange L).take k := fun hb => hdisj ⟨ha, hb⟩
      by_cases hu : E.δ j' u' = s.1 <;> simp [ha, hb, hu, ← hmem]
    · by_cases hb : j' ∈ (List.finRange L).take k <;> by_cases hu : E.δ j' u' = s.1 <;>
        simp [ha, hb, hu, ← hmem]

theorem contractNeg_replicate_succ (c n : ℕ) :
    contractNeg (List.replicate (n + 1) (c, true)) = [c] := by
  induction n with
  | zero => simp [contractNeg]
  | succ n ih =>
    rw [List.replicate_succ, contractNeg, ih]
    simp [List.replicate_succ]

theorem contractNeg_replicate (c n : ℕ) :
    (contractNeg (List.replicate n (c, true))).Sublist [c] := by
  cases n with
  | zero => simp [contractNeg]
  | succ n => rw [contractNeg_replicate_succ]

theorem colLetters_negs (ks : List (I × MulAut S)) (j : Fin L)
    (h : ∀ p ∈ ks, E.col (j, p.1) = some j.val) :
    colLetters E.col (ks.map fun p => (⟨Sum.inl (j, p.1), true, p.2⟩ :
      Letter (Fin L × I ⊕ {s : I // s ≠ t}) (MulAut S))) = List.replicate ks.length (j.val, true)
          := by
  induction ks with
  | nil => simp [colLetters]
  | cons p l ih =>
    have := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hp := h p (by simp)
    simp only [colLetters, List.map_cons, List.filterMap_cons, hp, Option.map_some,
        List.length_cons,
      List.replicate_succ] at this ⊢
    rw [this]

theorem colLetters_Yblock (j : Fin L) (s : I) :
    (contractNeg (colLetters E.col (E.Yblock j s))).Sublist [j.val] := by
  unfold Yblock
  by_cases h : E.δ j s = s
  · rw [if_pos h]
    unfold Yrep
    have h1 := E.colLetters_negs (E.ks j s) j (by
      intro p hp
      have hk := (E.hks_mem j s p.1 h).1 (List.mem_map_of_mem hp)
      have hne : E.δ j p.1 ≠ p.1 := by rw [hk.1]; exact fun e => hk.2 e.symm
      simp [col, hne])
    rw [colLetters_append, h1]
    have h0 : colLetters E.col ([⟨Sum.inl (j, s), true, 1⟩, ⟨Sum.inl (j, s), false, E.θ j s⟩] :
          Word (Fin L × I ⊕ {s : I // s ≠ t}) (MulAut S)) = [] := by
      simp [colLetters, col, h]
    rw [h0, List.nil_append]
    exact contractNeg_replicate _ _
  · rw [if_neg h]
    simp [colLetters, contractNeg, col, h]

theorem colLetters_flatMap {α : Type*} (l : List α)
    (g : α → Word (Fin L × I ⊕ {s : I // s ≠ t}) (MulAut S)) :
    colLetters E.col (l.flatMap g) = l.flatMap (fun x => colLetters E.col (g x)) := by
  induction l with
  | nil => simp [colLetters]
  | cons x l ih => simp [colLetters_append, ih]

theorem contractNeg_flatMap_fin (l : List (Fin L)) (f : Fin L → List (ℕ × Bool))
    (hf : ∀ j ∈ l, (contractNeg (f j)).Sublist [j.val]) :
    (contractNeg (l.flatMap f)).Sublist (l.map Fin.val) := by
  induction l with
  | nil => simp [contractNeg]
  | cons j l ih =>
    rw [List.flatMap_cons, List.map_cons]
    refine (contractNeg_append_sublist _ _).trans ?_
    exact List.Sublist.append (hf j (by simp)) (ih fun i hi => hf i (List.mem_cons_of_mem _ hi))

theorem rot_val (k : Fin L) :
    (((List.finRange L).drop (k + 1) ++ (List.finRange L).take k).map Fin.val) = rotSeq L k := by
  rw [List.map_append, List.map_drop, List.map_take]
  have h1 : (List.finRange L).map Fin.val = List.range L := by simp
  have hd : (List.range L).drop (k + 1) = List.range' (k + 1) (L - (k + 1)) := by
    rw [List.range_eq_range', List.drop_range']; simp
  have ht : (List.range L).take k = List.range k := by
    simp [List.take_range, min_eq_left k.2.le]
  rw [h1, hd, ht, rotSeq]
  congr 2

theorem colType_Zw (s : {s : I // s ≠ t}) :
    (contractNeg (colLetters E.col (E.Zw s))).Sublist (rotSeq L (E.ι s.1)) := by
  have : colLetters E.col (E.Zw s) =
      (((List.finRange L).drop (E.ι s.1 + 1) ++ (List.finRange L).take (E.ι s.1)).flatMap
        fun j => colLetters E.col (E.Yblock j s.1)) := by
    unfold Zw
    rw [colLetters_append, colLetters_append, colLetters_flatMap, colLetters_flatMap,
      List.flatMap_append]
    simp [colLetters]
  rw [this, ← rot_val]
  exact contractNeg_flatMap_fin _ _ fun j _ => E.colLetters_Yblock j s.1

theorem colType_U0 : (contractNeg (colLetters E.col E.U0)).Sublist (seqL L 1) := by
  unfold U0
  rw [colLetters_flatMap]
  have := contractNeg_flatMap_fin (List.finRange L) _ fun j _ => E.colLetters_Yblock j t
  simpa [seqL] using this

/-- `u` has been processed (it is `t` or occurs in `pre`). -/
def pr (pre : List {s : I // s ≠ t}) (u : I) : Prop :=
  u = t ∨ ∃ h : u ≠ t, (⟨u, h⟩ : {s : I // s ≠ t}) ∈ pre

theorem pr_nil (u : I) : pr ([] : List {s : I // s ≠ t}) u ↔ u = t := by
  simp [pr]

theorem pr_append (pre : List {s : I // s ≠ t}) (s : {s : I // s ≠ t}) (u : I) :
    pr (pre ++ [s]) u ↔ pr pre u ∨ u = s.1 := by
  unfold pr
  constructor
  · rintro (h | ⟨h, hm⟩)
    · exact Or.inl (Or.inl h)
    · rcases List.mem_append.1 hm with hm | hm
      · exact Or.inl (Or.inr ⟨h, hm⟩)
      · exact Or.inr (by simpa using congrArg Subtype.val (List.mem_singleton.1 hm))
  · rintro ((h | ⟨h, hm⟩) | h)
    · exact Or.inl h
    · exact Or.inr ⟨h, List.mem_append_left _ hm⟩
    · exact Or.inr ⟨h ▸ s.2, List.mem_append_right _ (by simp [Subtype.ext_iff, h])⟩

/-- The invariant of the elimination process after the elements of `pre` have been processed. -/
def Inv (pre : List {s : I // s ≠ t}) (U : Word (Fin L × I ⊕ {s : I // s ≠ t}) (MulAut S)) :
    Prop :=
  (∀ y, Word.ev (E.val y) U = twDeriv σ a y t) ∧
  (∀ j u, U.cnt (Sum.inl (j, u)) false = if pr pre u ∧ ¬ E.Sp (j, u) then 1 else 0) ∧
  (∀ j u, U.cnt (Sum.inl (j, u)) true =
    if pr pre (E.δ j u) ∧ ¬ (E.Sp (j, u) ∧ pr pre u) then 1 else 0) ∧
  (contractNeg (colLetters E.col U)).Sublist (seqL L (pre.length + 1))

theorem inv_U0 : E.Inv [] E.U0 := by
  have hSp : ∀ j : Fin L, ¬ E.Sp (j, t) := fun j h => h.1 rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y
    unfold U0
    rw [ev_flatMap, E.twDeriv_apply y t]
    unfold prodFin
    rw [List.ofFn_eq_map]
    congr 1
    apply List.map_congr_left
    intro j _
    exact E.ev_Yblock y j t (hSp j)
  · intro j' u'
    unfold U0
    rw [cnt_flatMap]
    simp only [E.cnt_Yblock_false]
    rw [sum_ite_nodup _ (List.nodup_finRange L)]
    by_cases hu : u' = t
    · subst hu
      simp [pr, hSp]
    · simp [pr, hu]
  · intro j' u'
    unfold U0
    rw [cnt_flatMap]
    simp only [E.cnt_Yblock_true']
    rw [sum_ite_nodup _ (List.nodup_finRange L)]
    by_cases hu : E.δ j' u' = t
    · have : ¬ (E.Sp (j', u') ∧ pr ([] : List {s : I // s ≠ t}) u') := by
        rintro ⟨h1, h2⟩
        exact h1.1 ((pr_nil (t := t) u').1 h2)
      have h2 : E.Sp (j', u') → ¬ u' = t := fun h => h.1
      simp [pr_nil, hu]
      exact h2
    · simp [pr_nil, hu]
  · simpa using E.colType_U0

theorem inv_step (pre : List {s : I // s ≠ t}) (U : Word (Fin L × I ⊕ {s : I // s ≠ t}) (MulAut S))
    (hU : E.Inv pre U) (s : {s : I // s ≠ t}) (hs : ¬ pr pre s.1)
    (hlow : ∀ w, r w < r s.1 → pr pre w) (hhigh : ∀ u, pr pre u → r u < r s.1) :
    E.Inv (pre ++ [s]) (U.substNeg (Sum.inl (E.ι s.1, s.1)) (E.Zw s)) := by
  obtain ⟨hV, hF, hT, hC⟩ := hU
  have hsne : s.1 ≠ t := s.2
  have hpar : pr pre (E.δ (E.ι s.1) s.1) := hlow _ (E.par_lt hsne)
  have h0 : U.cnt (Sum.inl (E.ι s.1, s.1)) false = 0 := by rw [hF]; simp [hs]
  have h1 : U.cnt (Sum.inl (E.ι s.1, s.1)) true = 1 := by
    rw [hT]; simp [hpar, hs]
  have hW : ∀ b, (E.Zw s).cnt (Sum.inl (E.ι s.1, s.1)) b = 0 := by
    intro b; cases b
    · rw [(E.cnt_Zw s _ _).1]; simp
    · rw [(E.cnt_Zw s _ _).2]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y
    rw [Word.ev_substNeg (E.val y) U _ _ (E.ev_Zw y s)]
    exact hV y
  · intro j u
    rw [Word.cnt_substNeg U (E.Zw s) _ h0 h1 hW, (E.cnt_Zw s j u).1, hF]
    simp only [pr_append]
    by_cases hu : u = s.1
    · subst hu
      simp [hs, E.Sp_iff hsne]
    · simp [hu]
  · intro j u
    rw [Word.cnt_substNeg U (E.Zw s) _ h0 h1 hW, (E.cnt_Zw s j u).2, hT]
    simp only [pr_append]
    by_cases hA : j = E.ι s.1 ∧ u = s.1
    · obtain ⟨hj, hu⟩ := hA
      subst hu
      subst hj
      have hsp : E.Sp (E.ι s.1, s.1) := (E.Sp_iff hsne).2 rfl
      simp [hpar, hs, hsp, E.hι s.1 hsne]
    · by_cases hx : E.δ j u = s.1
      · have hj : j ≠ E.ι s.1 := by
          intro hj
          apply E.hι s.1 hsne
          subst hj
          calc E.δ (E.ι s.1) s.1 = E.δ (E.ι s.1) (E.δ (E.ι s.1) u) := by rw [hx]
            _ = E.δ (E.ι s.1) u := E.δ_δ _ _
            _ = s.1 := hx
        have hnotSp : ¬ (E.Sp (j, u) ∧ (pr pre u ∨ u = s.1)) := by
          rintro ⟨hsp, hpu | hus⟩
          · have h1 := hhigh u hpu
            obtain ⟨hut, hju⟩ := hsp
            simp only at hut hju
            subst hju
            have h2 := E.par_lt hut
            rw [hx] at h2
            omega
          · subst hus
            exact hj ((E.Sp_iff hsne).1 hsp)
        have hold : ¬ pr pre (E.δ j u) := by rw [hx]; exact hs
        simp [hx, hs, hj, hnotSp]
      · by_cases hu : u = s.1
        · subst hu
          have : ¬ E.Sp (j, s.1) := fun h => hA ⟨(E.Sp_iff hsne).1 h, rfl⟩
          have hj' : j ≠ E.ι s.1 := fun h => hA ⟨h, rfl⟩
          simp [hx, this, hj']
        · simp [hx, hu]
  · obtain ⟨X, Y, tw, hXY, hsub⟩ := Word.exists_split_substNeg U (E.Zw s) _ h0 h1
    rw [hsub, List.length_append, List.length_singleton]
    have hcol : E.col (E.ι s.1, s.1) = some (E.ι s.1).val := by simp [col, E.hι s.1 hsne]
    have hhole : colLetters E.col ((⟨Sum.inl (E.ι s.1, s.1), true, tw⟩ :
        Letter (Fin L × I ⊕ {s : I // s ≠ t}) (MulAut S)) :: Y) =
        ((E.ι s.1).val, true) :: colLetters E.col Y := by
      simp [colLetters, hcol]
    rw [hXY, colLetters_append, hhole] at hC
    rw [colLetters_append, colLetters_append, colLetters_twist]
    exact contractNeg_subst_sublist L (pre.length + 1) (E.ι s.1).val (E.ι s.1).2 _ _ _
      (E.colType_Zw s) hC

theorem exists_inv (m : ℕ) (hm : m ≤ Fintype.card {s : I // s ≠ t}) :
    ∃ (pre : List {s : I // s ≠ t}) (U : Word (Fin L × I ⊕ {s : I // s ≠ t}) (MulAut S)),
      pre.length = m ∧ pre.Nodup ∧ (∀ u, pr pre u → ∀ w, r w < r u → pr pre w) ∧ E.Inv pre U := by
  induction m with
  | zero =>
    refine ⟨[], E.U0, rfl, List.nodup_nil, ?_, E.inv_U0⟩
    intro u hu w hw
    rw [pr_nil] at hu
    subst hu
    exact absurd hw (not_lt.2 (E.hrt w))
  | succ m ih =>
    obtain ⟨pre, U, hlen, hnd, hcl, hinv⟩ := ih (by omega)
    have hex : ∃ s : {s : I // s ≠ t}, ¬ pr pre s.1 := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset {s : I // s ≠ t}) ⊆ pre.toFinset := by
        intro s _
        have := hall s
        unfold pr at this
        simp only [s.2, false_or] at this
        obtain ⟨h, hm'⟩ := this
        simpa using hm'
      have := Finset.card_le_card hsub
      have h2 := List.toFinset_card_le pre
      simp only [Finset.card_univ] at this
      omega
    obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun s : {s : I // s ≠ t} => ¬ pr pre s.1) (fun s => r s.1)
      (by obtain ⟨s, hs⟩ := hex; exact ⟨s, by simp [hs]⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs hmin
    have hlow : ∀ w, r w < r s.1 → pr pre w := by
      intro w hw
      by_contra hwp
      have hwt : w ≠ t := fun h => hwp (Or.inl h)
      exact absurd (hmin ⟨w, hwt⟩ hwp) (not_le.2 hw)
    have hhigh : ∀ u, pr pre u → r u < r s.1 := by
      intro u hu
      rcases lt_trichotomy (r u) (r s.1) with h | h | h
      · exact h
      · exact absurd (E.hr h ▸ hu) hs
      · exact absurd (hcl u hu s.1 h) hs
    refine ⟨pre ++ [s], U.substNeg (Sum.inl (E.ι s.1, s.1)) (E.Zw s), by simp [hlen], ?_, ?_,
      E.inv_step pre U hinv s hs hlow hhigh⟩
    · rw [List.nodup_append]
      refine ⟨hnd, List.nodup_singleton _, ?_⟩
      intro x hx y hy hxy
      rw [List.mem_singleton] at hy
      rw [hy] at hxy
      exact hs (Or.inr ⟨s.2, by rw [← hxy]; exact hx⟩)
    · intro u hu w hw
      rw [pr_append] at hu ⊢
      rcases hu with hu | hu
      · exact Or.inl (hcl u hu w hw)
      · subst hu
        exact Or.inl (hlow w hw)

end ElimData

open ElimData in
/-- **The elimination word** (NS12, words `U_1,…,U_n`): a word in the slots `Fin L × I` and the
parameters `z_s`, `s ≠ t`, whose value (under `E.val y`) is the derivative at `t`, in which every
non-special slot occurs exactly once positively and once negatively and no special slot occurs
(balancedness), and whose colour type (colour of a non-representative slot `(j,s)` is `j`) is a
subsequence of `L_n` (Claim 1). -/
theorem exists_elim_word {L : ℕ} {σ : Fin L → Equiv.Perm I} {a : Fin L → I → MulAut S}
    {r : I → ℕ} {t : I} (E : ElimData σ a r t) :
    ∃ U : Word (Fin L × I ⊕ {s : I // s ≠ t}) (MulAut S),
      (∀ y, Word.ev (E.val y) U = twDeriv σ a y t) ∧
      (∀ j u, U.cnt (Sum.inl (j, u)) false = if E.Sp (j, u) then 0 else 1) ∧
      (∀ j u, U.cnt (Sum.inl (j, u)) true = if E.Sp (j, u) then 0 else 1) ∧
      (colType E.col U).Sublist (seqL L (Fintype.card I)) := by
  classical
  obtain ⟨pre, U, hlen, hnd, -, hV, hF, hT, hC⟩ :=
    E.exists_inv (Fintype.card {s : I // s ≠ t}) le_rfl
  have hall : ∀ u, pr pre u := by
    intro u
    by_cases hu : u = t
    · exact Or.inl hu
    · refine Or.inr ⟨hu, ?_⟩
      have hcard : pre.toFinset.card = Fintype.card {s : I // s ≠ t} := by
        rw [List.toFinset_card_of_nodup hnd, hlen]
      have := Finset.eq_univ_of_card pre.toFinset hcard
      have hm : (⟨u, hu⟩ : {s : I // s ≠ t}) ∈ pre.toFinset := by
        rw [this]; exact Finset.mem_univ _
      simpa using hm
  have hcardI : Fintype.card {s : I // s ≠ t} + 1 = Fintype.card I := by
    have h := Fintype.card_subtype_compl (fun s : I => s = t)
    rw [Fintype.card_subtype_eq] at h
    have := Fintype.card_pos_iff.2 ⟨t⟩
    simp only [ne_eq]
    omega
  refine ⟨U, hV, ?_, ?_, ?_⟩
  · intro j u
    rw [hF]
    simp [hall u]
  · intro j u
    rw [hT]
    simp [hall (E.δ j u), hall u]
  · rw [hlen, hcardI] at hC
    exact hC

end NikolovSegal.RelComm
