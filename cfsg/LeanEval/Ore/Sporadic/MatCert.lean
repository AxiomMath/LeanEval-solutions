module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Mul
public import LeanEval.Ore.Sporadic.Cert

/-!
# Counting certificates in matrix groups over `ZMod p`

Vectors/matrices are packed into natural numbers (base `D` digits; a matrix is the base-`D^d`
packing of its columns), so that products are computed by `/ % * +` (GMP-accelerated in the kernel).
-/

public section

namespace CFSG.LeanEval.Ore.Sporadic

open Finset
open scoped Matrix

attribute [local instance] commutatorElement

/-! ### Packing arithmetic -/

theorem codeL_cons (b x : ℕ) (l : List ℕ) : codeL b (x :: l) = x + b * codeL b l := rfl

theorem codeL_lt {b : ℕ} (hb : 0 < b) :
    ∀ l : List ℕ, (∀ x ∈ l, x < b) → codeL b l < b ^ l.length
  | [], _ => by simp [codeL]
  | x :: l, h => by
    have hx := h x (by simp)
    have ih := codeL_lt hb l (fun y hy => h y (by simp [hy]))
    rw [codeL_cons, List.length_cons, pow_succ]
    have : b * (codeL b l + 1) ≤ b * b ^ l.length := Nat.mul_le_mul_left _ ih
    nlinarith

theorem codeL_mod {b x : ℕ} (l : List ℕ) (hx : x < b) : codeL b (x :: l) % b = x := by
  rw [codeL_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem codeL_div {b x : ℕ} (l : List ℕ) (hb : 0 < b) (hx : x < b) :
    codeL b (x :: l) / b = codeL b l := by
  rw [codeL_cons, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hx, zero_add]

theorem codeL_append_single (b : ℕ) : ∀ (l : List ℕ) (x : ℕ),
    codeL b (l ++ [x]) = codeL b l + b ^ l.length * x
  | [], x => by simp [codeL]
  | y :: l, x => by
    rw [List.cons_append, codeL_cons, codeL_append_single b l x, codeL_cons, List.length_cons,
      pow_succ]
    ring

theorem codeL_ofFn_sum (b : ℕ) : ∀ (n : ℕ) (f : Fin n → ℕ),
    codeL b (List.ofFn f) = ∑ i : Fin n, f i * b ^ (i : ℕ)
  | 0, f => by simp [codeL]
  | n + 1, f => by
    rw [List.ofFn_succ, codeL_cons, codeL_ofFn_sum b n, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring

/-! ### Kernel functions -/

@[expose] def mvA (D Dd : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | n + 1, V, M, acc => mvA D Dd n (V / D) (M / Dd) (acc + V % D * (M % Dd))

@[expose] def redA (D p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, V => V % D % p + D * redA D p n (V / D)

/-- Matrix (packed by columns) times vector, reduced mod `p`. -/
@[expose] def mvr (D p d : ℕ) (V M : ℕ) : ℕ := redA D p d (mvA D (D ^ d) d V M 0)

/-- Product of matrices, `A` times the (packed) `B`, peeled column by column. -/
@[expose] def mmA (D p d : ℕ) (A : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, B => mvr D p d (B % D ^ d) A + D ^ d * mmA D p d A n (B / D ^ d)

theorem mvA_spec {D Dd : ℕ} (hD : 0 < D) (hDd : 0 < Dd) :
    ∀ (n : ℕ) (vs cs : List ℕ) (acc : ℕ), vs.length = n → cs.length = n → (∀ x ∈ vs, x < D) →
      (∀ y ∈ cs, y < Dd) →
      mvA D Dd n (codeL D vs) (codeL Dd cs) acc = acc + (List.zipWith (· * ·) vs cs).sum
  | 0, vs, cs, acc, h1, h2, _, _ => by
    obtain rfl := List.length_eq_zero_iff.1 h1
    obtain rfl := List.length_eq_zero_iff.1 h2
    simp [mvA]
  | n + 1, vs, cs, acc, h1, h2, hv, hc => by
    match vs, cs, h1, h2 with
    | x :: vs, y :: cs, h1, h2 =>
      have hx := hv x (by simp)
      have hy := hc y (by simp)
      rw [mvA, codeL_mod _ hx, codeL_mod _ hy, codeL_div _ hD hx, codeL_div _ hDd hy,
        mvA_spec hD hDd n vs cs _ (by simpa using h1) (by simpa using h2)
          (fun z hz => hv z (by simp [hz])) (fun z hz => hc z (by simp [hz]))]
      simp [List.zipWith_cons_cons]
      ring

theorem redA_spec {D : ℕ} (p : ℕ) (hD : 0 < D) :
    ∀ (n : ℕ) (l : List ℕ), l.length = n → (∀ x ∈ l, x < D) →
      redA D p n (codeL D l) = codeL D (l.map (· % p))
  | 0, l, h1, _ => by
    obtain rfl := List.length_eq_zero_iff.1 h1
    simp [redA, codeL]
  | n + 1, l, h1, hv => by
    match l, h1 with
    | x :: l, h1 =>
      have hx := hv x (by simp)
      rw [redA, codeL_mod _ hx, codeL_div _ hD hx,
        redA_spec p hD n l (by simpa using h1) (fun z hz => hv z (by simp [hz])),
        List.map_cons, codeL_cons]


/-! ### Matrices over `ZMod p` -/

section Mat

variable (D : ℕ) {p d : ℕ}

/-- Pack a vector. -/
@[expose] def cV (v : Fin d → ZMod p) : ℕ := codeL D (List.ofFn fun i => (v i).val)

/-- Pack a matrix by columns. -/
@[expose] def cM (M : Matrix (Fin d) (Fin d) (ZMod p)) : ℕ :=
  codeL (D ^ d) (List.ofFn fun k => cV D (fun i => M i k))

variable [NeZero p]

theorem cV_lt (hp : p ≤ D) (hD : 0 < D) (v : Fin d → ZMod p) : cV D v < D ^ d := by
  have := codeL_lt hD (List.ofFn fun i => (v i).val) (by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact lt_of_lt_of_le (ZMod.val_lt _) hp)
  simpa [cV] using this

theorem lin_comb (a : Fin d → ℕ) (f : Fin d → Fin d → ℕ) :
    ∑ k : Fin d, a k * codeL D (List.ofFn (f k)) =
      codeL D (List.ofFn fun i => ∑ k : Fin d, a k * f k i) := by
  simp only [codeL_ofFn_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

theorem zipWith_ofFn_sum (n : ℕ) (f g : Fin n → ℕ) :
    (List.zipWith (· * ·) (List.ofFn f) (List.ofFn g)).sum = ∑ k : Fin n, f k * g k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.zipWith_cons_cons, List.sum_cons,
      ih (fun i => f i.succ) (fun i => g i.succ), Fin.sum_univ_succ]

theorem mvr_spec (hp : p ≤ D) (hD : d * (p * p) < D) (M : Matrix (Fin d) (Fin d) (ZMod p))
    (v : Fin d → ZMod p) : mvr D p d (cV D v) (cM D M) = cV D (M.mulVec v) := by
  have hD0 : 0 < D := lt_of_le_of_lt (Nat.zero_le _) hD
  have hDd : 0 < D ^ d := pow_pos hD0 d
  have hcol : ∀ k, cV D (fun i => M i k) < D ^ d := fun k => cV_lt D hp hD0 _
  unfold mvr cM cV
  rw [mvA_spec hD0 hDd d _ _ 0 (by simp) (by simp)
    (by
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact lt_of_lt_of_le (ZMod.val_lt _) hp)
    (by
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact hcol i)]
  rw [zero_add, zipWith_ofFn_sum]
  have := lin_comb D (fun k => (v k).val) (fun k i => (M i k).val)
  unfold cV at hcol
  simp only [cV] at this ⊢
  rw [this]
  have hb : ∀ i, ∑ k : Fin d, (v k).val * (M i k).val < D := by
    intro i
    calc ∑ k : Fin d, (v k).val * (M i k).val ≤ ∑ _k : Fin d, p * p := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact Nat.mul_le_mul (ZMod.val_lt _).le (ZMod.val_lt _).le
      _ = d * (p * p) := by simp
      _ < D := hD
  rw [redA_spec p hD0 d _ (by simp) (by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact hb i)]
  rw [List.map_ofFn]
  congr 1
  refine congrArg List.ofFn (funext fun i => ?_)
  simp only [Function.comp_apply]
  have : M.mulVec v i = ((∑ k : Fin d, (v k).val * (M i k).val : ℕ) : ZMod p) := by
    simp only [Matrix.mulVec, dotProduct, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [this, ZMod.val_natCast]



theorem cM_lt (hp : p ≤ D) (hD : 0 < D) (M : Matrix (Fin d) (Fin d) (ZMod p)) :
    cM D M < (D ^ d) ^ d := by
  have hDd : 0 < D ^ d := pow_pos hD d
  have := codeL_lt hDd (List.ofFn fun k => cV D (fun i => M i k)) (by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact cV_lt D hp hD _)
  simpa [cM] using this

theorem mmA_list {D : ℕ} (p d : ℕ) (A : ℕ) (hDd : 0 < D ^ d) :
    ∀ (cols : List ℕ), (∀ y ∈ cols, y < D ^ d) →
      mmA D p d A cols.length (codeL (D ^ d) cols) =
        codeL (D ^ d) (cols.map fun c => mvr D p d c A)
  | [], _ => by simp [mmA, codeL]
  | y :: cols, h => by
    have hy := h y (by simp)
    rw [List.length_cons, mmA, codeL_mod _ hy, codeL_div _ hDd hy,
      mmA_list p d A hDd cols (fun z hz => h z (by simp [hz])), List.map_cons, codeL_cons]

theorem mmA_spec (hp : p ≤ D) (hD : d * (p * p) < D) (A B : Matrix (Fin d) (Fin d) (ZMod p)) :
    mmA D p d (cM D A) d (cM D B) = cM D (A * B) := by
  have hD0 : 0 < D := lt_of_le_of_lt (Nat.zero_le _) hD
  have hDd : 0 < D ^ d := pow_pos hD0 d
  have h := mmA_list (D := D) p d (cM D A) hDd (List.ofFn fun k => cV D (fun i => B i k)) (by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact cV_lt D hp hD0 _)
  rw [List.length_ofFn] at h
  rw [show cM D B = codeL (D ^ d) (List.ofFn fun k => cV D (fun i => B i k)) from rfl, h,
    List.map_ofFn]
  show _ = codeL (D ^ d) (List.ofFn fun k => cV D (fun i => (A * B) i k))
  congr 1
  refine congrArg List.ofFn (funext fun k => ?_)
  simp only [Function.comp_apply]
  rw [mvr_spec D hp hD A (fun i => B i k)]
  congr 1


/-! ### Tables of group elements -/

@[expose] def build (D p d : ℕ) (letM par lab : List ℕ) (idc v0 : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 0, 0)
  | n + 1 =>
    let t := build D p d letM par lab idc v0 n
    if n = 0 then (idc, idc, v0) else
    (t.1 + ((D ^ d) ^ d) ^ n * mmA D p d (digit ((D ^ d) ^ d) t.1 (par.getD n 0)) d
        (letM.getD (lab.getD n 0) 0),
     t.2.1 + ((D ^ d) ^ d) ^ n * mmA D p d (letM.getD (lab.getD n 0 ^^^ 1) 0) d
        (digit ((D ^ d) ^ d) t.2.1 (par.getD n 0)),
     t.2.2 + (D ^ d) ^ n * mvr D p d (digit (D ^ d) t.2.2 (par.getD n 0))
        (letM.getD (lab.getD n 0 ^^^ 1) 0))

variable {G : Type*} [Group G] (ρ : G →* Matrix (Fin d) (Fin d) (ZMod p))

/-- The group elements described by the tree `par`, `lab`. -/
@[expose] def semElts (lt : ℕ → G) (par lab : List ℕ) : ℕ → List G
  | 0 => []
  | n + 1 => semElts lt par lab n ++
      [if n = 0 then 1 else (semElts lt par lab n).getD (par.getD n 0) 1 * lt (lab.getD n 0)]

theorem semElts_length (lt : ℕ → G) (par lab : List ℕ) :
    ∀ n, (semElts lt par lab n).length = n
  | 0 => rfl
  | n + 1 => by simp [semElts, semElts_length lt par lab n]

theorem build_spec (hp : p ≤ D) (hD : d * (p * p) < D) (lt : ℕ → G)
    (hlt : ∀ k < 4, lt (k ^^^ 1) = (lt k)⁻¹) (letM par lab : List ℕ)
    (hlet : ∀ k < 4, letM.getD k 0 = cM D (ρ (lt k))) (s : ℕ)
    (hpar : ∀ k < s, 0 < k → par.getD k 0 < k) (hlab : ∀ k < s, lab.getD k 0 < 4)
    (v0 : Fin d → ZMod p) :
    ∀ n ≤ s, build D p d letM par lab (cM D (1 : Matrix (Fin d) (Fin d) (ZMod p))) (cV D v0) n =
      (codeL ((D ^ d) ^ d) ((semElts lt par lab n).map fun g => cM D (ρ g)),
       codeL ((D ^ d) ^ d) ((semElts lt par lab n).map fun g => cM D (ρ g⁻¹)),
       codeL (D ^ d) ((semElts lt par lab n).map fun g => cV D (ρ g⁻¹ *ᵥ v0))) := by
  have hD0 : 0 < D := lt_of_le_of_lt (Nat.zero_le _) hD
  have hDd : 0 < D ^ d := pow_pos hD0 d
  have hDm : 0 < (D ^ d) ^ d := pow_pos hDd d
  intro n
  induction n with
  | zero => intro _; simp [build, semElts, codeL]
  | succ n ih =>
    intro hn
    have ih := ih (by omega)
    by_cases h0 : n = 0
    · subst h0
      simp [build, semElts, codeL]
    · have hq : par.getD n 0 < n := hpar n (by omega) (by omega)
      have hl : lab.getD n 0 < 4 := hlab n (by omega)
      have hl1 : lab.getD n 0 ^^^ 1 < 4 := by
        have : ∀ x : ℕ, x < 4 → x ^^^ 1 < 4 := by decide
        exact this _ hl
      set L := semElts lt par lab n with hL
      have hLlen : L.length = n := semElts_length lt par lab n
      set q := par.getD n 0 with hqdef
      set l := lab.getD n 0 with hldef
      have hqL : q < L.length := by omega
      have e1 : digit ((D ^ d) ^ d) (codeL ((D ^ d) ^ d) (L.map fun g => cM D (ρ g))) q =
          cM D (ρ L[q]) := by
        rw [digit_codeL _ _ q (fun x hx => by
          obtain ⟨g, _, rfl⟩ := List.mem_map.1 hx
          exact cM_lt D hp hD0 _) (by simpa using hqL)]
        simp
      have e2 : digit ((D ^ d) ^ d) (codeL ((D ^ d) ^ d) (L.map fun g => cM D (ρ g⁻¹))) q =
          cM D (ρ L[q]⁻¹) := by
        rw [digit_codeL _ _ q (fun x hx => by
          obtain ⟨g, _, rfl⟩ := List.mem_map.1 hx
          exact cM_lt D hp hD0 _) (by simpa using hqL)]
        simp
      have e3 : digit (D ^ d) (codeL (D ^ d) (L.map fun g => cV D (ρ g⁻¹ *ᵥ v0))) q =
          cV D (ρ L[q]⁻¹ *ᵥ v0) := by
        rw [digit_codeL _ _ q (fun x hx => by
          obtain ⟨g, _, rfl⟩ := List.mem_map.1 hx
          exact cV_lt D hp hD0 _) (by simpa using hqL)]
        simp
      have hgetD : L.getD q 1 = L[q] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hqL]
      have hinv : lt (l ^^^ 1) = (lt l)⁻¹ := hlt l hl
      rw [build, if_neg h0, ih, e1, e2, e3, hlet l hl, hlet _ hl1,
        mmA_spec D hp hD, mmA_spec D hp hD, mvr_spec D hp hD, hinv]
      simp only [semElts, if_neg h0, ← hL, hgetD, List.map_append, List.map_cons, List.map_nil,
        codeL_append_single, List.length_map, hLlen, map_mul, mul_inv_rev, map_inv, ← Matrix.mulVec_mulVec]
      simp only [← hqdef, ← hldef, hgetD]


/-! ### Items -/

/-- Key of the commutator `[s_i, s_j]`: its image of the base vector, packed. -/
@[expose] def itemKey (D p d S T W i j : ℕ) : ℕ :=
  mvr D p d (mvr D p d (mvr D p d (digit (D ^ d) W j) (digit ((D ^ d) ^ d) T i))
    (digit ((D ^ d) ^ d) S j)) (digit ((D ^ d) ^ d) S i)

/-- Process `n` packed items (26 bits each, `i * 8192 + j`); `0` signals failure, otherwise the
result is one more than the last key. -/
@[expose] def itemsA (D p d s S T W : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, lo => lo
  | n + 1, X, lo =>
    if X % 67108864 / 8192 < s ∧ X % 67108864 % 8192 < s then
      if lo ≤ itemKey D p d S T W (X % 67108864 / 8192) (X % 67108864 % 8192) then
        itemsA D p d s S T W n (X / 67108864)
          (itemKey D p d S T W (X % 67108864 / 8192) (X % 67108864 % 8192) + 1)
      else 0
    else 0

@[expose] def peelL : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, X => X % 67108864 :: peelL n (X / 67108864)

@[expose] def ChainFrom : ℕ → List ℕ → Prop
  | _, [] => True
  | lo, k :: t => lo ≤ k ∧ ChainFrom (k + 1) t

@[expose] def lastOf : ℕ → List ℕ → ℕ
  | lo, [] => lo
  | _, k :: t => lastOf (k + 1) t

theorem ChainFrom_append : ∀ (lo : ℕ) (l1 l2 : List ℕ), ChainFrom lo l1 →
    ChainFrom (lastOf lo l1) l2 → ChainFrom lo (l1 ++ l2)
  | _, [], _, _, h => h
  | lo, k :: t, l2, h1, h2 => ⟨h1.1, ChainFrom_append (k + 1) t l2 h1.2 h2⟩

theorem lastOf_append : ∀ (lo : ℕ) (l1 l2 : List ℕ),
    lastOf lo (l1 ++ l2) = lastOf (lastOf lo l1) l2
  | _, [], _ => rfl
  | lo, k :: t, l2 => lastOf_append (k + 1) t l2

theorem ChainFrom_isChain : ∀ (lo : ℕ) (l : List ℕ), ChainFrom lo l → l.IsChain (· < ·)
  | _, [], _ => List.isChain_nil
  | _, [_], _ => List.isChain_singleton _
  | lo, a :: b :: t, h => by
    have h2 := ChainFrom_isChain (a + 1) (b :: t) h.2
    refine List.isChain_cons_cons.2 ⟨?_, h2⟩
    have := h.2.1
    omega

theorem itemKey_spec (hp : p ≤ D) (hD : d * (p * p) < D) (v0 : Fin d → ZMod p)
    (L : List G) (s : ℕ) (hL : L.length = s)
    {S T W : ℕ}
    (hS : S = codeL ((D ^ d) ^ d) (L.map fun g => cM D (ρ g)))
    (hT : T = codeL ((D ^ d) ^ d) (L.map fun g => cM D (ρ g⁻¹)))
    (hW : W = codeL (D ^ d) (L.map fun g => cV D (ρ g⁻¹ *ᵥ v0)))
    (i j : ℕ) (hi : i < s) (hj : j < s) :
    itemKey D p d S T W i j = cV D (ρ ⁅L.getD i 1, L.getD j 1⁆ *ᵥ v0) := by
  have hD0 : 0 < D := lt_of_le_of_lt (Nat.zero_le _) hD
  have hi' : i < L.length := by omega
  have hj' : j < L.length := by omega
  have dm : ∀ (f : G → Matrix (Fin d) (Fin d) (ZMod p)) (k : ℕ) (hk : k < L.length),
      digit ((D ^ d) ^ d) (codeL ((D ^ d) ^ d) (L.map fun g => cM D (f g))) k =
        cM D (f L[k]) := by
    intro f k hk
    rw [digit_codeL _ _ k (fun x hx => by
      obtain ⟨g, _, rfl⟩ := List.mem_map.1 hx
      exact cM_lt D hp hD0 _) (by simpa using hk)]
    simp
  have dw : digit (D ^ d) W j = cV D (ρ L[j]⁻¹ *ᵥ v0) := by
    rw [hW, digit_codeL _ _ j (fun x hx => by
      obtain ⟨g, _, rfl⟩ := List.mem_map.1 hx
      exact cV_lt D hp hD0 _) (by simpa using hj')]
    simp
  have gi : L.getD i 1 = L[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
  have gj : L.getD j 1 = L[j] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
  unfold itemKey
  rw [dw, hT, hS, dm (fun g => ρ g⁻¹) i hi', dm (fun g => ρ g) j hj', dm (fun g => ρ g) i hi']
  rw [mvr_spec D hp hD, mvr_spec D hp hD, mvr_spec D hp hD, gi, gj]
  simp only [Matrix.mulVec_mulVec, commutatorElement_def, map_mul, map_inv, mul_assoc]


theorem itemsA_spec (hp : p ≤ D) (hD : d * (p * p) < D) (v0 : Fin d → ZMod p)
    (L : List G) (s : ℕ) (hL : L.length = s)
    {S T W : ℕ}
    (hS : S = codeL ((D ^ d) ^ d) (L.map fun g => cM D (ρ g)))
    (hT : T = codeL ((D ^ d) ^ d) (L.map fun g => cM D (ρ g⁻¹)))
    (hW : W = codeL (D ^ d) (L.map fun g => cV D (ρ g⁻¹ *ᵥ v0))) :
    ∀ (n X lo : ℕ), itemsA D p d s S T W n X lo ≠ 0 →
      (∀ m ∈ peelL n X, m / 8192 < s ∧ m % 8192 < s) ∧
      ChainFrom lo ((peelL n X).map fun m =>
        cV D (ρ ⁅L.getD (m / 8192) 1, L.getD (m % 8192) 1⁆ *ᵥ v0)) ∧
      lastOf lo ((peelL n X).map fun m =>
        cV D (ρ ⁅L.getD (m / 8192) 1, L.getD (m % 8192) 1⁆ *ᵥ v0)) = itemsA D p d s S T W n X lo
  | 0, X, lo, h => by simp [itemsA, peelL, ChainFrom, lastOf]
  | n + 1, X, lo, h => by
    unfold itemsA at h ⊢
    by_cases hij : X % 67108864 / 8192 < s ∧ X % 67108864 % 8192 < s
    · rw [if_pos hij] at h ⊢
      by_cases hk : lo ≤ itemKey D p d S T W (X % 67108864 / 8192) (X % 67108864 % 8192)
      · rw [if_pos hk] at h ⊢
        have ih := itemsA_spec hp hD v0 L s hL hS hT hW n (X / 67108864)
          (itemKey D p d S T W (X % 67108864 / 8192) (X % 67108864 % 8192) + 1) h
        have hkey := itemKey_spec D ρ hp hD v0 L s hL hS hT hW _ _ hij.1 hij.2
        rw [peelL]
        simp only [List.map_cons, List.mem_cons, forall_eq_or_imp, ChainFrom, lastOf, ← hkey]
        refine ⟨⟨hij, ih.1⟩, ⟨hk, ih.2.1⟩, ih.2.2⟩
      · rw [if_neg hk] at h; exact absurd rfl h
    · rw [if_neg hij] at h; exact absurd rfl h


@[expose] def ChunksValid (f : ℕ → ℕ → ℕ → ℕ) : List (ℕ × ℕ × ℕ) → ℕ → Prop
  | [], _ => True
  | (cnt, X, lo') :: cs, lo => f cnt X lo = lo' ∧ lo' ≠ 0 ∧ ChunksValid f cs lo'

@[expose] def allItems (chunks : List (ℕ × ℕ × ℕ)) : List ℕ :=
  chunks.flatMap fun c => peelL c.1 c.2.1

theorem length_peelL : ∀ (n X : ℕ), (peelL n X).length = n
  | 0, _ => rfl
  | n + 1, X => by simp [peelL, length_peelL n]

theorem length_allItems : ∀ chunks : List (ℕ × ℕ × ℕ),
    (allItems chunks).length = (chunks.map (·.1)).sum
  | [] => rfl
  | c :: cs => by
    have := length_allItems cs
    simp only [allItems, List.flatMap_cons, List.length_append, length_peelL, List.map_cons,
      List.sum_cons] at this ⊢
    omega

theorem chunks_spec (hp : p ≤ D) (hD : d * (p * p) < D) (v0 : Fin d → ZMod p)
    (L : List G) (s : ℕ) (hL : L.length = s)
    {S T W : ℕ}
    (hS : S = codeL ((D ^ d) ^ d) (L.map fun g => cM D (ρ g)))
    (hT : T = codeL ((D ^ d) ^ d) (L.map fun g => cM D (ρ g⁻¹)))
    (hW : W = codeL (D ^ d) (L.map fun g => cV D (ρ g⁻¹ *ᵥ v0))) :
    ∀ (chunks : List (ℕ × ℕ × ℕ)) (lo : ℕ), ChunksValid (itemsA D p d s S T W) chunks lo →
      (∀ m ∈ allItems chunks, m / 8192 < s ∧ m % 8192 < s) ∧
      ChainFrom lo ((allItems chunks).map fun m =>
        cV D (ρ ⁅L.getD (m / 8192) 1, L.getD (m % 8192) 1⁆ *ᵥ v0))
  | [], lo, _ => by simp [allItems, ChainFrom]
  | (cnt, X, lo') :: cs, lo, h => by
    obtain ⟨h1, h2, h3⟩ := h
    have ih := chunks_spec hp hD v0 L s hL hS hT hW cs lo' h3
    have hsp := itemsA_spec D ρ hp hD v0 L s hL hS hT hW cnt X lo (by rw [h1]; exact h2)
    rw [h1] at hsp
    have hall : allItems ((cnt, X, lo') :: cs) = peelL cnt X ++ allItems cs := by
      simp [allItems]
    rw [hall]
    refine ⟨?_, ?_⟩
    · intro m hm
      rcases List.mem_append.1 hm with hm | hm
      · exact hsp.1 m hm
      · exact ih.1 m hm
    · rw [List.map_append]
      exact ChainFrom_append _ _ _ hsp.2.1 (by rw [hsp.2.2]; exact ih.2)

end Mat

theorem ore_gen {G : Type*} [Group G] [Finite G] (N : ℕ) (hcard : Nat.card G ≤ N)
    (P : List (G × G)) (hlen : P.length = N) (c : G → ℕ)
    (hchain : (P.map fun q => c ⁅q.1, q.2⁆).IsChain (· < ·)) :
    commutatorSet G = Set.univ := by
  classical
  have hnd : (P.map fun q => c ⁅q.1, q.2⁆).Nodup :=
    (List.isChain_iff_pairwise.mp hchain).imp (fun h => h.ne)
  have hnd2 : (P.map fun q => ⁅q.1, q.2⁆).Nodup := by
    have : (P.map fun q => c ⁅q.1, q.2⁆) = (P.map fun q => ⁅q.1, q.2⁆).map c := by
      simp [Function.comp_def]
    rw [this] at hnd
    exact List.Nodup.of_map _ hnd
  haveI := Fintype.ofFinite G
  set S : Finset G := (P.map fun q => ⁅q.1, q.2⁆).toFinset with hS
  have hScard : S.card = N := by
    rw [hS, List.toFinset_card_of_nodup hnd2, List.length_map, hlen]
  have hGcard : Fintype.card G ≤ N := by
    rw [← Nat.card_eq_fintype_card]; exact hcard
  have hEq : S = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ S) (by rw [hScard, Finset.card_univ]; exact hGcard)
  refine Set.eq_univ_of_forall fun g => ?_
  have hg : g ∈ S := hEq ▸ Finset.mem_univ g
  rw [hS, List.mem_toFinset, List.mem_map] at hg
  obtain ⟨q, _, hq⟩ := hg
  exact mem_commutatorSet_iff.2 ⟨q.1, q.2, hq⟩

section Final

variable {D p d : ℕ} [NeZero p] {G : Type*} [Group G] (ρ : G →* Matrix (Fin d) (Fin d) (ZMod p))

theorem ore_of_matcert [Finite G] (hp : p ≤ D) (hD : d * (p * p) < D) (lt : ℕ → G)
    (hlt : ∀ k < 4, lt (k ^^^ 1) = (lt k)⁻¹) (letM par lab : List ℕ)
    (hlet : ∀ k < 4, letM.getD k 0 = cM D (ρ (lt k))) (s : ℕ)
    (hpar : ∀ k < s, 0 < k → par.getD k 0 < k) (hlab : ∀ k < s, lab.getD k 0 < 4)
    (v0 : Fin d → ZMod p) {S T W : ℕ}
    (hbuild : build D p d letM par lab (cM D (1 : Matrix (Fin d) (Fin d) (ZMod p))) (cV D v0) s =
      (S, T, W))
    (N : ℕ) (hcard : Nat.card G ≤ N) (chunks : List (ℕ × ℕ × ℕ))
    (hch : ChunksValid (itemsA D p d s S T W) chunks 0)
    (hN : (chunks.map (·.1)).sum = N) :
    commutatorSet G = Set.univ := by
  have hb := build_spec D ρ hp hD lt hlt letM par lab hlet s hpar hlab v0 s le_rfl
  rw [hbuild] at hb
  simp only [Prod.mk.injEq] at hb
  obtain ⟨hS, hT, hW⟩ := hb
  have hL := semElts_length lt par lab s
  have hsp := chunks_spec D ρ hp hD v0 _ s hL hS hT hW chunks 0 hch
  refine ore_gen N hcard
    ((allItems chunks).map fun m =>
      ((semElts lt par lab s).getD (m / 8192) 1, (semElts lt par lab s).getD (m % 8192) 1))
    (by rw [List.length_map, length_allItems, hN]) (fun g => cV D (ρ g *ᵥ v0)) ?_
  rw [List.map_map]
  exact ChainFrom_isChain _ _ hsp.2

end Final

end CFSG.LeanEval.Ore.Sporadic
