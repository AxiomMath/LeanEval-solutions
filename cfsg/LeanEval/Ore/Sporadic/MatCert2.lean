module

public import LeanEval.Ore.Sporadic.MatCert
public import Mathlib.Data.Nat.Bitwise

/-!
# Large tables: shift-based lookups and independently checkable table rows

For `D = 2^w` digits are extracted by shifts (linear time) instead of divisions, and the tables
`S, T, W` of group elements are checked row by row (`tabC`), so the rows can be checked in
parallel.
-/

public section

namespace CFSG.LeanEval.Ore.Sporadic

open scoped Matrix

attribute [local instance] commutatorElement

@[expose] def dg (e x i : ℕ) : ℕ := (x >>> (e * i)) &&& (2 ^ e - 1)

theorem dg_eq (e x i : ℕ) : dg e x i = digit (2 ^ e) x i := by
  unfold dg digit
  rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, ← pow_mul]

theorem dg_D {D w : ℕ} (hw : D = 2 ^ w) (d x i : ℕ) : dg (w * d) x i = digit (D ^ d) x i := by
  rw [dg_eq, hw, ← pow_mul]

theorem dg_Dm {D w : ℕ} (hw : D = 2 ^ w) (d x i : ℕ) :
    dg (w * d * d) x i = digit ((D ^ d) ^ d) x i := by
  rw [dg_eq, hw, ← pow_mul, ← pow_mul, mul_assoc]

@[expose] def itemKey2 (D p d w S T W i j : ℕ) : ℕ :=
  mvr D p d (mvr D p d (mvr D p d (dg (w * d) W j) (dg (w * d * d) T i))
    (dg (w * d * d) S j)) (dg (w * d * d) S i)

@[expose] def itemsA2 (D p d w s S T W : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, lo => lo
  | n + 1, X, lo =>
    if X % 67108864 / 8192 < s ∧ X % 67108864 % 8192 < s then
      if lo ≤ itemKey2 D p d w S T W (X % 67108864 / 8192) (X % 67108864 % 8192) then
        itemsA2 D p d w s S T W n (X / 67108864)
          (itemKey2 D p d w S T W (X % 67108864 / 8192) (X % 67108864 % 8192) + 1)
      else 0
    else 0

theorem itemKey2_eq {D w : ℕ} (hw : D = 2 ^ w) (p d S T W i j : ℕ) :
    itemKey2 D p d w S T W i j = itemKey D p d S T W i j := by
  unfold itemKey2 itemKey
  rw [dg_D hw, dg_Dm hw, dg_Dm hw, dg_Dm hw]

theorem itemsA2_eq {D w : ℕ} (hw : D = 2 ^ w) (p d s S T W : ℕ) :
    ∀ n X lo, itemsA2 D p d w s S T W n X lo = itemsA D p d s S T W n X lo
  | 0, X, lo => rfl
  | n + 1, X, lo => by
    unfold itemsA2 itemsA
    rw [itemKey2_eq hw]
    split_ifs <;> first | rfl | exact itemsA2_eq hw p d s S T W n _ _

/-! ### Table rows -/

@[expose] def tabC (D p d w : ℕ) (letM par lab : List ℕ) (idc v0c S T W i : ℕ) : Bool :=
  if i = 0 then dg (w * d * d) S 0 == idc && dg (w * d * d) T 0 == idc && dg (w * d) W 0 == v0c
  else
    dg (w * d * d) S i == mmA D p d (dg (w * d * d) S (par.getD i 0)) d
        (letM.getD (lab.getD i 0) 0) &&
    dg (w * d * d) T i == mmA D p d (letM.getD (lab.getD i 0 ^^^ 1) 0) d
        (dg (w * d * d) T (par.getD i 0)) &&
    dg (w * d) W i == mvr D p d (dg (w * d) W (par.getD i 0)) (letM.getD (lab.getD i 0 ^^^ 1) 0)

@[expose] def tabRange (D p d w : ℕ) (letM par lab : List ℕ) (idc v0c S T W lo n : ℕ) : Bool :=
  (List.range' lo n).all (tabC D p d w letM par lab idc v0c S T W)

theorem tabRange_spec {D p d w : ℕ} {letM par lab : List ℕ} {idc v0c S T W : ℕ} (lo n : ℕ)
    (h : tabRange D p d w letM par lab idc v0c S T W lo n = true) :
    ∀ i, lo ≤ i → i < lo + n → tabC D p d w letM par lab idc v0c S T W i = true := by
  intro i h1 h2
  unfold tabRange at h
  rw [List.all_eq_true] at h
  exact h i (List.mem_range'.2 ⟨i - lo, by omega, by omega⟩)

theorem digit_succ (b X k : ℕ) : digit b X (k + 1) = digit b (X / b) k := by
  unfold digit
  rw [pow_succ', ← Nat.div_div_eq_div_mul]

theorem recon (b : ℕ) (hb : 0 < b) :
    ∀ (s X : ℕ), X < b ^ s → X = codeL b ((List.range s).map (digit b X))
  | 0, X, h => by simp at h; simp [h, codeL]
  | s + 1, X, h => by
    have h' : X / b < b ^ s := by
      rw [Nat.div_lt_iff_lt_mul hb]; rwa [pow_succ] at h
    have ih := recon b hb s (X / b) h'
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, codeL_cons]
    have : (digit b X ∘ Nat.succ) = digit b (X / b) := by
      funext k; simp [Function.comp, digit_succ]
    rw [this, ← ih]
    simp [digit]
    exact (Nat.mod_add_div X b).symm

theorem semElts_prefix {G : Type*} [Group G] (lt : ℕ → G) (par lab : List ℕ) (m : ℕ) :
    ∀ n, m ≤ n → ∃ t, semElts lt par lab n = semElts lt par lab m ++ t := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ n hn ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨t ++ _, by rw [semElts, ht, List.append_assoc]⟩

theorem semElts_getD_lt {G : Type*} [Group G] (lt : ℕ → G) (par lab : List ℕ) (m n k : ℕ)
    (hmn : m ≤ n) (hk : k < m) :
    (semElts lt par lab n).getD k 1 = (semElts lt par lab m).getD k 1 := by
  obtain ⟨t, ht⟩ := semElts_prefix lt par lab m n hmn
  have hl : k < (semElts lt par lab m).length := by rw [semElts_length]; exact hk
  rw [ht]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hl]

theorem semElts_getD_eq {G : Type*} [Group G] (lt : ℕ → G) (par lab : List ℕ) (s : ℕ)
    (hpar : ∀ k < s, 0 < k → par.getD k 0 < k) (i : ℕ) (hi : i < s) :
    (semElts lt par lab s).getD i 1 =
      if i = 0 then 1 else (semElts lt par lab s).getD (par.getD i 0) 1 * lt (lab.getD i 0) := by
  rw [semElts_getD_lt lt par lab (i + 1) s i hi (Nat.lt_succ_self i)]
  have hl : (semElts lt par lab i).length = i := semElts_length lt par lab i
  rw [semElts]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega)]
  simp only [hl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  by_cases h0 : i = 0
  · simp [h0]
  · simp only [if_neg h0]
    have hq := hpar i hi (Nat.pos_of_ne_zero h0)
    have := semElts_getD_lt lt par lab i s (par.getD i 0) hi.le hq
    simp only [List.getD_eq_getElem?_getD] at this
    rw [this]

section Tables

variable {D p d : ℕ} [NeZero p] {G : Type*} [Group G] (ρ : G →* Matrix (Fin d) (Fin d) (ZMod p))

theorem tab_spec {w : ℕ} (hw : D = 2 ^ w) (hp : p ≤ D) (hD : d * (p * p) < D) (lt : ℕ → G)
    (hlt : ∀ k < 4, lt (k ^^^ 1) = (lt k)⁻¹) (letM par lab : List ℕ)
    (hlet : ∀ k < 4, letM.getD k 0 = cM D (ρ (lt k))) (s : ℕ)
    (hpar : ∀ k < s, 0 < k → par.getD k 0 < k) (hlab : ∀ k < s, lab.getD k 0 < 4)
    (v0 : Fin d → ZMod p) {idc v0c S T W : ℕ}
    (hidc : idc = cM D (1 : Matrix (Fin d) (Fin d) (ZMod p))) (hv0c : v0c = cV D v0)
    (hall : ∀ i < s, tabC D p d w letM par lab idc v0c S T W i = true)
    (hSb : S < ((D ^ d) ^ d) ^ s) (hTb : T < ((D ^ d) ^ d) ^ s) (hWb : W < (D ^ d) ^ s) :
    S = codeL ((D ^ d) ^ d) ((semElts lt par lab s).map fun g => cM D (ρ g)) ∧
    T = codeL ((D ^ d) ^ d) ((semElts lt par lab s).map fun g => cM D (ρ g⁻¹)) ∧
    W = codeL (D ^ d) ((semElts lt par lab s).map fun g => cV D (ρ g⁻¹ *ᵥ v0)) := by
  have hD0 : 0 < D := lt_of_le_of_lt (Nat.zero_le _) hD
  have hDd : 0 < D ^ d := pow_pos hD0 d
  have hDm : 0 < (D ^ d) ^ d := pow_pos hDd d
  set L := semElts lt par lab s with hL
  have hLlen : L.length = s := semElts_length lt par lab s
  -- the digits
  have key : ∀ i, (hi : i < s) →
      digit ((D ^ d) ^ d) S i = cM D (ρ (L.getD i 1)) ∧
      digit ((D ^ d) ^ d) T i = cM D (ρ (L.getD i 1)⁻¹) ∧
      digit (D ^ d) W i = cV D (ρ (L.getD i 1)⁻¹ *ᵥ v0) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      have hc := hall i hi
      have hge := semElts_getD_eq lt par lab s hpar i hi
      rw [← hL] at hge
      unfold tabC at hc
      by_cases h0 : i = 0
      · subst h0
        rw [if_pos rfl] at hc
        simp only [Bool.and_eq_true, beq_iff_eq, dg_Dm hw, dg_D hw] at hc
        obtain ⟨⟨h1, h2⟩, h3⟩ := hc
        rw [if_pos rfl] at hge
        rw [hge, h1, h2, h3, hidc, hv0c]
        simp
      · rw [if_neg h0] at hc
        rw [if_neg h0] at hge
        simp only [Bool.and_eq_true, beq_iff_eq, dg_Dm hw, dg_D hw] at hc
        obtain ⟨⟨h1, h2⟩, h3⟩ := hc
        have hq : par.getD i 0 < i := hpar i hi (Nat.pos_of_ne_zero h0)
        obtain ⟨e1, e2, e3⟩ := ih _ hq (by omega)
        have hl : lab.getD i 0 < 4 := hlab i hi
        have hl1 : lab.getD i 0 ^^^ 1 < 4 := by
          have : ∀ x : ℕ, x < 4 → x ^^^ 1 < 4 := by decide
          exact this _ hl
        have hinv : lt (lab.getD i 0 ^^^ 1) = (lt (lab.getD i 0))⁻¹ := hlt _ hl
        rw [hge, h1, h2, h3, e1, e2, e3, hlet _ hl, hlet _ hl1, hinv, mmA_spec D hp hD,
          mmA_spec D hp hD, mvr_spec D hp hD]
        simp only [map_mul, mul_inv_rev, map_inv, ← Matrix.mulVec_mulVec]
        exact ⟨trivial, trivial, trivial⟩
  have hS := recon ((D ^ d) ^ d) hDm s S hSb
  have hT := recon ((D ^ d) ^ d) hDm s T hTb
  have hW := recon (D ^ d) hDd s W hWb
  have mk : ∀ {b : ℕ} (f : G → ℕ) (X : ℕ),
      X = codeL b ((List.range s).map (digit b X)) →
      (∀ i, i < s → digit b X i = f (L.getD i 1)) →
      X = codeL b (L.map f) := by
    intro b f X hX hd
    rw [hX]
    congr 1
    apply List.ext_getElem (by simp [hLlen])
    intro i h1 h2
    have hi : i < s := by simpa using h1
    simp only [List.getElem_map, List.getElem_range]
    rw [hd i hi]
    have : L.getD i 1 = L[i]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < L.length by omega)]
    rw [this]
  exact ⟨mk (fun g => cM D (ρ g)) S hS (fun i hi => (key i hi).1),
    mk (fun g => cM D (ρ g⁻¹)) T hT (fun i hi => (key i hi).2.1),
    mk (fun g => cV D (ρ g⁻¹ *ᵥ v0)) W hW (fun i hi => (key i hi).2.2)⟩

theorem ore_of_tables [Finite G] {w : ℕ} (hw : D = 2 ^ w) (hp : p ≤ D) (hD : d * (p * p) < D)
    (lt : ℕ → G)
    (hlt : ∀ k < 4, lt (k ^^^ 1) = (lt k)⁻¹) (letM par lab : List ℕ)
    (hlet : ∀ k < 4, letM.getD k 0 = cM D (ρ (lt k))) (s : ℕ)
    (hpar : ∀ k < s, 0 < k → par.getD k 0 < k) (hlab : ∀ k < s, lab.getD k 0 < 4)
    (v0 : Fin d → ZMod p) {idc v0c S T W : ℕ}
    (hidc : idc = cM D (1 : Matrix (Fin d) (Fin d) (ZMod p))) (hv0c : v0c = cV D v0)
    (hall : ∀ i < s, tabC D p d w letM par lab idc v0c S T W i = true)
    (hSb : S < ((D ^ d) ^ d) ^ s) (hTb : T < ((D ^ d) ^ d) ^ s) (hWb : W < (D ^ d) ^ s)
    (N : ℕ) (hcard : Nat.card G ≤ N) (chunks : List (ℕ × ℕ × ℕ))
    (hch : ChunksValid (itemsA2 D p d w s S T W) chunks 0)
    (hN : (chunks.map (·.1)).sum = N) :
    commutatorSet G = Set.univ := by
  obtain ⟨hS, hT, hW⟩ := tab_spec ρ hw hp hD lt hlt letM par lab hlet s hpar hlab v0 hidc hv0c hall
    hSb hTb hWb
  have hL := semElts_length lt par lab s
  have hf : itemsA2 D p d w s S T W = itemsA D p d s S T W := by
    funext n X lo; exact itemsA2_eq hw p d s S T W n X lo
  rw [hf] at hch
  have hsp := chunks_spec D ρ hp hD v0 _ s hL hS hT hW chunks 0 hch
  refine ore_gen N hcard
    ((allItems chunks).map fun m =>
      ((semElts lt par lab s).getD (m / 8192) 1, (semElts lt par lab s).getD (m % 8192) 1))
    (by rw [List.length_map, length_allItems, hN]) (fun g => cV D (ρ g *ᵥ v0)) ?_
  rw [List.map_map]
  exact ChainFrom_isChain _ _ hsp.2

end Tables

theorem rangeOK_append {P : ℕ → Prop} {a b c : ℕ} (h1 : ∀ i, a ≤ i → i < b → P i)
    (h2 : ∀ i, b ≤ i → i < c → P i) : ∀ i, a ≤ i → i < c → P i := by
  intro i ha hc
  by_cases h : i < b
  · exact h1 i ha h
  · exact h2 i (by omega) hc

end CFSG.LeanEval.Ore.Sporadic
