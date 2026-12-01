module

public import LeanEval.Ore.Sporadic.B3B.Induct
public import LeanEval.Ore.Sporadic.B3B.ChainS
public import LeanEval.Ore.Sporadic.Th3B.Act

/-!
# B3B model: `3317760 ≤ |S|` (stabiliser chain `1440 · 24 · 16 · 2 · 3` on the 6561 vectors of `F_3^8`)

`S` acts on the right on the points `0..6560` (`p ↔ vecN p`).  Tables `PT0 PT1 QT0 QT1` (packed) give the generators
and their inverses; `Act.chain_card` turns the transversal words `CHS` into the lower bound.
The matching upper bound comes from the Monster side (H5): `|S| ≤ |C_B(3B)| / 3^9`.
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix
open CFSG.LeanEval.Ore.Th3B

@[expose] def vecN (n : ℕ) : V := fun i => ((n / 3 ^ i.val % 3 : ℕ) : ZMod 3)
@[expose] def idxN (v : V) : ℕ := ∑ i : Fin 8, (v i).val * 3 ^ i.val

theorem idx_vec : ∀ n < 6561, idxN (vecN n) = n := by decide +kernel
theorem idx_lt : ∀ v : V, idxN v < 6561 := by decide +kernel

theorem vecN_inj {p q : ℕ} (hp : p < 6561) (hq : q < 6561) (h : vecN p = vecN q) : p = q := by
  rw [← idx_vec p hp, ← idx_vec q hq, h]

/-- right action of `GL₈(F₃)` on the 6561 vectors -/
@[expose] def PAct : Act G8 where
  dom p := p < 6561
  rel g p q := p < 6561 ∧ q < 6561 ∧ vecN p ᵥ* (g : Mat8) = vecN q
  dom_l h := h.1
  dom_r h := h.2.1
  one hp := ⟨hp, hp, by simp⟩
  mul := by
    rintro a b p q r ⟨hp, hq, h1⟩ ⟨-, hr, h2⟩
    refine ⟨hp, hr, ?_⟩
    rw [Units.val_mul, ← Matrix.vecMul_vecMul, h1, h2]
  inv := by
    rintro a p q ⟨hp, hq, h1⟩
    refine ⟨hq, hp, ?_⟩
    rw [← h1, Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one]
  func := by
    rintro a p q q' ⟨hp, hq, h1⟩ ⟨-, hq', h2⟩
    exact vecN_inj hq hq' (h1.symm.trans h2)

@[expose] def lk (t p : ℕ) : ℕ := t / 2 ^ (13 * p) % 8192

/-- letters `0,1 = gS0, gS1`, `2,3` their inverses -/
@[expose] def Lg (l : ℕ) : G8 :=
  if l = 0 then gS0 else if l = 1 then gS1 else if l = 2 then gS0⁻¹ else gS1⁻¹

@[expose] def TLt (l p : ℕ) : ℕ :=
  if l = 0 then lk PT0 p else if l = 1 then lk PT1 p else if l = 2 then lk QT0 p else lk QT1 p

@[expose] def INV (l : ℕ) : ℕ := (l + 2) % 4

@[expose] def vN (p i : ℕ) : ℕ := p / 3 ^ i % 3
@[expose] def mn (L : List (List ℕ)) (i j : ℕ) : ℕ := (L.getD i []).getD j 0

@[expose] def MA : List (List ℕ) := [[1, 0, 0, 2, 1, 0, 0, 2], [0, 2, 2, 0, 0, 2, 2, 0], [1, 0, 0, 1, 0, 0, 0, 0], [0, 1, 2, 0, 0, 0, 0, 0], [2, 0, 0, 1, 1, 0, 0, 2], [0, 1, 1, 0, 0, 2, 2, 0], [0, 0, 0, 0, 2, 0, 0, 2], [0, 0, 0, 0, 0, 2, 1, 0]]
@[expose] def MAi : List (List ℕ) := [[1, 0, 2, 0, 2, 0, 0, 0], [0, 2, 0, 2, 0, 1, 0, 0], [0, 2, 0, 1, 0, 1, 0, 0], [2, 0, 2, 0, 1, 0, 0, 0], [1, 0, 0, 0, 1, 0, 1, 0], [0, 2, 0, 0, 0, 2, 0, 1], [0, 2, 0, 0, 0, 2, 0, 2], [2, 0, 0, 0, 2, 0, 1, 0]]
@[expose] def MB : List (List ℕ) := [[0, 1, 1, 2, 2, 1, 0, 1], [0, 2, 1, 2, 1, 2, 0, 1], [2, 2, 1, 0, 1, 0, 1, 1], [2, 2, 2, 0, 1, 0, 2, 2], [1, 1, 0, 1, 0, 2, 1, 1], [2, 2, 0, 1, 0, 1, 1, 1], [1, 0, 1, 2, 1, 2, 2, 0], [1, 0, 2, 1, 1, 2, 1, 0]]
@[expose] def MBi : List (List ℕ) := [[0, 0, 1, 1, 1, 2, 2, 2], [2, 1, 2, 2, 2, 1, 0, 0], [1, 1, 2, 1, 0, 0, 2, 1], [1, 1, 0, 0, 2, 2, 2, 1], [2, 1, 2, 2, 0, 0, 2, 2], [2, 1, 0, 0, 1, 2, 2, 2], [0, 0, 2, 1, 1, 1, 1, 2], [2, 2, 1, 2, 2, 2, 0, 0]]

/-- Nat-level check: `lk t` is the permutation `v ↦ v M` for the matrix `M` with entries `mn L` -/
@[expose] def chkN (L : List (List ℕ)) (t : ℕ) : Bool :=
  (List.range 6561).all fun p => Nat.blt (lk t p) 6561 &&
    (List.range 8).all fun j =>
      Nat.beq ((vN p 0 * mn L 0 j + vN p 1 * mn L 1 j + vN p 2 * mn L 2 j + vN p 3 * mn L 3 j +
        vN p 4 * mn L 4 j + vN p 5 * mn L 5 j + vN p 6 * mn L 6 j + vN p 7 * mn L 7 j) % 3) (vN (lk t p) j)

theorem ent_gS0 : (gS0 : Mat8) = Matrix.of fun (i j : Fin 8) => ((mn MA i.val j.val : ℕ) : ZMod 3) := by decide +kernel
theorem ent_gS0i : ((gS0⁻¹ : G8) : Mat8) = Matrix.of fun (i j : Fin 8) => ((mn MAi i.val j.val : ℕ) : ZMod 3) := by decide +kernel
theorem ent_gS1 : (gS1 : Mat8) = Matrix.of fun (i j : Fin 8) => ((mn MB i.val j.val : ℕ) : ZMod 3) := by decide +kernel
theorem ent_gS1i : ((gS1⁻¹ : G8) : Mat8) = Matrix.of fun (i j : Fin 8) => ((mn MBi i.val j.val : ℕ) : ZMod 3) := by decide +kernel

theorem chk0 : chkN MA PT0 = true := by decide +kernel
theorem chk1 : chkN MB PT1 = true := by decide +kernel
theorem chk2 : chkN MAi QT0 = true := by decide +kernel
theorem chk3 : chkN MBi QT1 = true := by decide +kernel

theorem chk_rel (M : G8) (L : List (List ℕ)) (t : ℕ)
    (hent : (M : Mat8) = Matrix.of fun (i j : Fin 8) => ((mn L i.val j.val : ℕ) : ZMod 3)) (h : chkN L t = true)
    (p : ℕ) (hp : p < 6561) : PAct.rel M p (lk t p) := by
  have h1 := List.all_eq_true.1 h p (List.mem_range.2 hp)
  simp only [Bool.and_eq_true, Nat.blt_eq] at h1
  refine ⟨hp, h1.1, ?_⟩
  funext j
  have h2 := List.all_eq_true.1 h1.2 j.val (List.mem_range.2 j.2)
  have h3 := Nat.eq_of_beq_eq_true h2
  have h4 : (((vN p 0 * mn L 0 j + vN p 1 * mn L 1 j + vN p 2 * mn L 2 j + vN p 3 * mn L 3 j +
        vN p 4 * mn L 4 j + vN p 5 * mn L 5 j + vN p 6 * mn L 6 j + vN p 7 * mn L 7 j : ℕ)) : ZMod 3)
      = ((vN (lk t p) j : ℕ) : ZMod 3) := by
    rw [← h3, ZMod.natCast_mod]
  simp only [hent, Matrix.vecMul, dotProduct, Fin.sum_univ_eight, Matrix.of_apply]
  push_cast at h4
  exact h4

theorem hTL : ∀ l < 4, ∀ p, PAct.dom p → PAct.rel (Lg l) p (TLt l p) := by
  intro l hl p hp
  have hp' : p < 6561 := hp
  by_cases h0 : l = 0
  · subst h0; simpa [Lg, TLt] using chk_rel gS0 MA PT0 ent_gS0 chk0 p hp'
  by_cases h1 : l = 1
  · subst h1; simpa [Lg, TLt] using chk_rel gS1 MB PT1 ent_gS1 chk1 p hp'
  by_cases h2 : l = 2
  · subst h2; simpa [Lg, TLt] using chk_rel gS0⁻¹ MAi QT0 ent_gS0i chk2 p hp'
  have h3 : l = 3 := by omega
  subst h3; simpa [Lg, TLt] using chk_rel gS1⁻¹ MBi QT1 ent_gS1i chk3 p hp'

theorem Lg_inv (l : ℕ) (hl : l < 4) : (Lg l)⁻¹ = Lg (INV l) := by
  interval_cases l <;> simp [Lg, INV]

theorem hQL : ∀ l < 4, ∀ p, PAct.dom p → PAct.rel (Lg l)⁻¹ p (TLt (INV l) p) := by
  intro l hl p hp
  rw [Lg_inv l hl]
  exact hTL (INV l) (by unfold INV; omega) p hp

theorem Lg_mem (l : ℕ) (hl : l < 4) : Lg l ∈ S := by
  interval_cases l
  · exact Subgroup.subset_closure (by simp [Lg])
  · exact Subgroup.subset_closure (by simp [Lg])
  · exact S.inv_mem (Subgroup.subset_closure (by simp))
  · exact S.inv_mem (Subgroup.subset_closure (by simp))

theorem ev_mem (w : List ℕ) (hw : ∀ l ∈ w, l < 4) : Act.ev Lg w ∈ S := by
  induction w with
  | nil => simpa [Act.ev] using S.one_mem
  | cons l w ih =>
    rw [Act.ev_cons]
    exact S.mul_mem (Lg_mem l (hw l List.mem_cons_self)) (ih fun l' hl' => hw l' (List.mem_cons_of_mem _ hl'))

@[expose] def PB (i : ℕ) : ℕ := [1, 3, 9, 27, 81].getD i 0
@[expose] def SB (i : ℕ) : ℕ := [1440, 24, 16, 2, 3].getD i 0
@[expose] def UW (i j : ℕ) : List ℕ := (CHS.getD i []).getD j []
@[expose] def QB (i j : ℕ) : ℕ := Act.ap TLt (UW i j) (PB i)

@[expose] def incr : List ℕ → Bool
  | a :: b :: t => Nat.blt a b && incr (b :: t)
  | _ => true

theorem incr_lt : ∀ (t : List ℕ) (a : ℕ), incr (a :: t) = true → ∀ x ∈ t, a < x
  | [], a, _, x, hx => by simp at hx
  | b :: t, a, h, x, hx => by
    simp only [incr, Bool.and_eq_true, Nat.blt_eq] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact lt_trans h.1 (incr_lt t b h.2 x hx)

theorem incr_pairwise : ∀ (l : List ℕ), incr l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | a :: t, h => by
    refine List.Pairwise.cons (incr_lt t a h) (incr_pairwise t ?_)
    cases t with
    | nil => rfl
    | cons b t => simp only [incr, Bool.and_eq_true] at h; exact h.2

theorem chk_letters : ((List.range 5).all fun i => (List.range (SB i)).all fun j =>
    (UW i j).all fun l => Nat.blt l 4) = true := by decide +kernel

theorem chk_fix : ((List.range 5).all fun i => (List.range (SB i)).all fun j =>
    (List.range i).all fun k => Nat.beq (Act.ap TLt (UW i j) (PB k)) (PB k)) = true := by decide +kernel

theorem chk_inc : ((List.range 5).all fun i => incr ((List.range (SB i)).map fun j => QB i j)) = true := by
  decide +kernel

theorem PB_dom : ∀ i < 5, PAct.dom (PB i) := by
  intro i hi
  show PB i < 6561
  interval_cases i <;> simp [PB]

theorem SB_prod : (∏ i ∈ Finset.range 5, SB i) = 3317760 := by decide +kernel

theorem UW_letters {i j : ℕ} (hi : i < 5) (hj : j < SB i) : ∀ l ∈ UW i j, l < 4 := by
  intro l hl
  have h1 := List.all_eq_true.1 chk_letters i (List.mem_range.2 hi)
  have h2 := List.all_eq_true.1 h1 j (List.mem_range.2 hj)
  have h3 := List.all_eq_true.1 h2 l hl
  exact (Nat.blt_eq ▸ h3 : _ < _)

theorem UW_fix {i j k : ℕ} (hi : i < 5) (hj : j < SB i) (hk : k < i) :
    Act.ap TLt (UW i j) (PB k) = PB k := by
  have h1 := List.all_eq_true.1 chk_fix i (List.mem_range.2 hi)
  have h2 := List.all_eq_true.1 h1 j (List.mem_range.2 hj)
  have h3 := List.all_eq_true.1 h2 k (List.mem_range.2 hk)
  exact Nat.eq_of_beq_eq_true h3

theorem QB_inj {i : ℕ} (hi : i < 5) {j j' : ℕ} (hj : j < SB i) (hj' : j' < SB i) (h : QB i j = QB i j') :
    j = j' := by
  have hP := incr_pairwise _ (List.all_eq_true.1 chk_inc i (List.mem_range.2 hi))
  rw [List.pairwise_iff_getElem] at hP
  by_contra hne
  have hj1 : j < ((List.range (SB i)).map fun j => QB i j).length := by simpa using hj
  have hj2 : j' < ((List.range (SB i)).map fun j => QB i j).length := by simpa using hj'
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := hP j j' hj1 hj2 hlt
    rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range] at this
    exact absurd h (ne_of_lt this)
  · have := hP j' j hj2 hj1 hlt
    rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range] at this
    exact absurd h.symm (ne_of_lt this)

/-- **`3317760 ≤ |S|`.** -/
theorem S_card_ge : 3317760 ≤ Nat.card S := by
  rw [← SB_prod]
  refine Act.chain_card PAct S 5 PB SB (fun i j => Act.ev Lg (UW i j)) QB PB_dom ?_ ?_ ?_
  · intro i hi j hj
    refine ⟨ev_mem _ (UW_letters hi hj), ?_⟩
    rintro f ⟨k, hk, rfl⟩
    have h1 := Act.ap_rel PAct Lg TLt 4 hTL (UW i j) (UW_letters hi hj) (PB k) (PB_dom k (by omega))
    rw [UW_fix hi hj hk] at h1
    exact h1
  · intro i hi j hj
    exact Act.ap_rel PAct Lg TLt 4 hTL (UW i j) (UW_letters hi hj) (PB i) (PB_dom i hi)
  · intro i hi j hj j' hj' h
    exact QB_inj hi hj hj' h

end CFSG.LeanEval.Ore.B3B
