module

public import LeanEval.Ore.Sporadic.HN5b.Defs
public import CFSG.Certificates.Kernel.BenesSound
public import CFSG.Certificates.Kernel.YModel.NetSem
public import CFSG.Certificates.Kernel.BenesSound
import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Intervals

/-! Soundness of the bit-sliced `F_5` arithmetic of `Defs.lean` (lane count `L` arbitrary). -/

public section

namespace Om

open CFSG.KC CFSG.KC.Loop CFSG.KC.Benes

/-- the Nat `X` is the bitset `{q < L | f q}` -/
@[expose] def Bits (L X : Nat) (f : Nat → Bool) : Prop := ∀ q, X.testBit q = (decide (q < L) && f q)

theorem testBit_ONE (L q : Nat) : (ONE L).testBit q = decide (q < L) := by
  unfold ONE
  have : Nat.sub (Nat.shiftLeft 1 L) 1 = 2 ^ L - 1 := by
    show (1 <<< L) - 1 = 2 ^ L - 1
    rw [Nat.one_shiftLeft]
  rw [this]
  exact Nat.testBit_two_pow_sub_one L q

theorem bits_ONE (L : Nat) : Bits L (ONE L) (fun _ => true) := fun q => by
  rw [testBit_ONE]; simp

theorem bits_pln (L S s : Nat) : Bits L (pln L S s) (fun q => S.testBit (s * L + q)) := fun q => by
  unfold pln
  show ((S >>> (s * L)) &&& ONE L).testBit q = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_ONE, Bool.and_comm]

theorem bits_nt {L X : Nat} {f : Nat → Bool} (h : Bits L X f) : Bits L (nt L X) (fun q => !f q) := fun q => by
  unfold nt
  show (ONE L ^^^ X).testBit q = _
  rw [Nat.testBit_xor, testBit_ONE, h q]
  by_cases hq : q < L <;> simp [hq]

theorem bits_and {L X Y : Nat} {f g : Nat → Bool} (hx : Bits L X f) (hy : Bits L Y g) :
    Bits L (Nat.land X Y) (fun q => f q && g q) := fun q => by
  show (X &&& Y).testBit q = _
  rw [Nat.testBit_and, hx q, hy q]
  by_cases hq : q < L <;> simp [hq]

theorem bits_or {L X Y : Nat} {f g : Nat → Bool} (hx : Bits L X f) (hy : Bits L Y g) :
    Bits L (Nat.lor X Y) (fun q => f q || g q) := fun q => by
  show (X ||| Y).testBit q = _
  rw [Nat.testBit_or, hx q, hy q]
  by_cases hq : q < L <;> simp [hq]

theorem bits_congr {L X : Nat} {f g : Nat → Bool} (h : Bits L X f) (hfg : ∀ q, q < L → f q = g q) :
    Bits L X g := fun q => by
  rw [h q]
  by_cases hq : q < L
  · simp [hq, hfg q hq]
  · simp [hq]

/-- two bitsets with the same description are equal -/
theorem eq_of_bits {L X Y : Nat} {f : Nat → Bool} (hx : Bits L X f) (hy : Bits L Y f) : X = Y :=
  Nat.eq_of_testBit_eq fun q => by rw [hx q, hy q]

theorem bits_sel {L c b : Nat} {f : Nat → Bool} (h : Bits L b f) (hc : c < 2) :
    Bits L (sel L c b) (fun q => if c = 1 then f q else !f q) := by
  unfold sel
  rcases Nat.lt_or_ge c 1 with h0 | h1
  · obtain rfl : c = 0 := by omega
    simpa using bits_nt h
  · obtain rfl : c = 1 := by omega
    simpa using h


/-! ### one-hot stacks -/

/-- the stack `S` is the one-hot encoding of the value function `x` -/
@[expose] def Rep5 (L S : Nat) (x : Nat → Nat) : Prop :=
  ∀ s, s < 5 → Bits L (pln L S s) (fun r => decide (x r = s))

/-- `x` takes values `< 5` on the lanes -/
@[expose] def V5 (L : Nat) (x : Nat → Nat) : Prop := ∀ r, r < L → x r < 5

/-- binary coding: bit `b` of `x r` is plane `b` of `X` -/
@[expose] def Bin3 (L X : Nat) (x : Nat → Nat) : Prop :=
  ∀ b, b < 3 → Bits L (pln L X b) (fun r => decide (x r / 2 ^ b % 2 = 1))

theorem testBit_shl_blk {L Y : Nat} {g : Nat → Bool} (hY : Bits L Y g) (t s q : Nat) (hq : q < L)
    (hts : t = s) : (Nat.shiftLeft Y (t * L)).testBit (s * L + q) = g q := by
  subst hts
  rw [show Nat.shiftLeft Y (t * L) = Y <<< (t * L) from rfl, Nat.testBit_shiftLeft,
    show t * L + q - t * L = q by omega, hY q]
  simp [hq]

theorem testBit_shl_off {L Y : Nat} {g : Nat → Bool} (hY : Bits L Y g) (t s q : Nat) (hq : q < L)
    (hts : t ≠ s) (h5 : t < 5) (h5' : s < 5) : (Nat.shiftLeft Y (t * L)).testBit (s * L + q) = false := by
  rw [show Nat.shiftLeft Y (t * L) = Y <<< (t * L) from rfl, Nat.testBit_shiftLeft]
  rcases Nat.lt_or_gt_of_ne hts with h | h
  · have : s * L + q - t * L ≥ L := by
      have : (t + 1) * L ≤ s * L := Nat.mul_le_mul_right L h
      rw [Nat.succ_mul] at this
      omega
    rw [hY]
    have : ¬ (s * L + q - t * L < L) := by omega
    simp [this]
  · have : ¬ (t * L ≤ s * L + q) := by
      have : (s + 1) * L ≤ t * L := Nat.mul_le_mul_right L h
      rw [Nat.succ_mul] at this
      omega
    simp [this]


theorem testBit_blk {L Y : Nat} {g : Nat → Bool} (hY : Bits L Y g) (t s q : Nat) (hq : q < L)
    (h5 : t < 5) (h5' : s < 5) :
    (Nat.shiftLeft Y (t * L)).testBit (s * L + q) = if t = s then g q else false := by
  by_cases hts : t = s
  · rw [if_pos hts]; exact testBit_shl_blk hY t s q hq hts
  · rw [if_neg hts]; exact testBit_shl_off hY t s q hq hts h5 h5'

theorem testBit_stack5 {L : Nat} {F : Nat → Nat} {g : Nat → Nat → Bool}
    (hF : ∀ t, t < 5 → Bits L (F t) (g t)) {s q : Nat} (hs : s < 5) (hq : q < L) :
    (stack5 L F).testBit (s * L + q) = g s q := by
  have b0 := testBit_blk (hF 0 (by omega)) 0 s q hq (by omega) hs
  have b1 := testBit_blk (hF 1 (by omega)) 1 s q hq (by omega) hs
  have b2 := testBit_blk (hF 2 (by omega)) 2 s q hq (by omega) hs
  have b3 := testBit_blk (hF 3 (by omega)) 3 s q hq (by omega) hs
  have b4 := testBit_blk (hF 4 (by omega)) 4 s q hq (by omega) hs
  unfold stack5
  show ((((F 0 ||| (F 1 <<< L)) ||| (F 2 <<< (2 * L))) ||| (F 3 <<< (3 * L))) ||| (F 4 <<< (4 * L))).testBit
    (s * L + q) = g s q
  simp only [Nat.testBit_or]
  have e0 : (F 0).testBit (s * L + q) = (Nat.shiftLeft (F 0) (0 * L)).testBit (s * L + q) := by
    rw [Nat.zero_mul]; rfl
  have e1 : (F 1 <<< L).testBit (s * L + q) = (Nat.shiftLeft (F 1) (1 * L)).testBit (s * L + q) := by
    rw [Nat.one_mul]; rfl
  rw [e0, e1, show (F 2 <<< (2 * L)) = Nat.shiftLeft (F 2) (2 * L) from rfl,
    show (F 3 <<< (3 * L)) = Nat.shiftLeft (F 3) (3 * L) from rfl,
    show (F 4 <<< (4 * L)) = Nat.shiftLeft (F 4) (4 * L) from rfl]
  rw [b0, b1, b2, b3, b4]
  interval_cases s <;> simp


theorem bits_plane_stack5 {L : Nat} {F : Nat → Nat} {g : Nat → Nat → Bool}
    (hF : ∀ t, t < 5 → Bits L (F t) (g t)) {s : Nat} (hs : s < 5) :
    Bits L (pln L (stack5 L F) s) (g s) :=
  bits_congr (bits_pln L (stack5 L F) s) fun q hq => testBit_stack5 hF hs hq

theorem ind_finite : ∀ a, a < 5 → ∀ v, v < 5 →
    (((if a % 2 = 1 then decide (v / 2 ^ 0 % 2 = 1) else !decide (v / 2 ^ 0 % 2 = 1)) &&
      (if a / 2 % 2 = 1 then decide (v / 2 ^ 1 % 2 = 1) else !decide (v / 2 ^ 1 % 2 = 1))) &&
      (if a / 4 = 1 then decide (v / 2 ^ 2 % 2 = 1) else !decide (v / 2 ^ 2 % 2 = 1))) =
      decide (v = a) := by decide

theorem bits_ind {L X : Nat} {x : Nat → Nat} (hv : V5 L x) (hX : Bin3 L X x) {a : Nat} (ha : a < 5) :
    Bits L (ind L X a) (fun r => decide (x r = a)) := by
  unfold ind
  have h0 := bits_sel (c := a % 2) (hX 0 (by omega)) (Nat.mod_lt _ (by omega))
  have h1 := bits_sel (c := a / 2 % 2) (hX 1 (by omega)) (Nat.mod_lt _ (by omega))
  have h2 := bits_sel (c := a / 4) (hX 2 (by omega)) (by omega)
  refine bits_congr (bits_and (bits_and h0 h1) h2) fun r hr => ?_
  exact ind_finite a ha (x r) (hv r hr)

theorem rep5_oh {L X : Nat} {x : Nat → Nat} (hv : V5 L x) (hX : Bin3 L X x) : Rep5 L (oh L X) x :=
  fun s hs => bits_plane_stack5 (F := ind L X) (g := fun t r => decide (x r = t))
    (fun t ht => bits_ind hv hX ht) hs

theorem rep5_zer (L : Nat) : Rep5 L (zer L) (fun _ => 0) := by
  intro s hs
  unfold zer
  refine bits_plane_stack5 (F := fun s => Nat.rec (motive := fun _ => Nat) (ONE L) (fun _ _ => 0) s)
    (g := fun t r => decide (0 = t)) (fun t ht => ?_) hs
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · exact bits_congr (bits_ONE L) fun q _ => rfl
  · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    intro q
    show (0 : Nat).testBit q = _
    simp [show ¬ (0 = t' + 1) by omega]


theorem rep5_congr {L S : Nat} {x y : Nat → Nat} (h : Rep5 L S x) (hxy : ∀ r, r < L → x r = y r) :
    Rep5 L S y := fun s hs =>
  bits_congr (h s hs) fun r hr => by rw [hxy r hr]

theorem scl_finite : ∀ c, c < 5 → 0 < c → ∀ s, s < 5 → ∀ v, v < 5 →
    decide (v = inv5 c * s % 5) = decide (c * v % 5 = s) := by decide

theorem rep5_scl {L S : Nat} {x : Nat → Nat} {c : Nat} (hc : c < 5) (hv : V5 L x) (h : Rep5 L S x) :
    Rep5 L (scl L c S) (fun r => c * x r % 5) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc0
  · exact rep5_congr (rep5_zer L) fun r _ => by simp
  · obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    intro s hs
    show Bits L (pln L (stack5 L fun s => pln L S (inv5 (c' + 1) * s % 5)) s) _
    refine bits_plane_stack5 (F := fun s => pln L S (inv5 (c' + 1) * s % 5))
      (g := fun t r => decide ((c' + 1) * x r % 5 = t)) (fun t ht => ?_) hs
    exact bits_congr (h (inv5 (c' + 1) * t % 5) (Nat.mod_lt _ (by omega))) fun r hr =>
      scl_finite (c' + 1) hc (by omega) t ht (x r) (hv r hr)

theorem cnv_finite : ∀ s, s < 5 → ∀ u, u < 5 → ∀ v, v < 5 →
    (((((decide (u = 0) && decide (v = s % 5)) || (decide (u = 1) && decide (v = (s + 4) % 5))) ||
      (decide (u = 2) && decide (v = (s + 3) % 5))) || (decide (u = 3) && decide (v = (s + 2) % 5))) ||
      (decide (u = 4) && decide (v = (s + 1) % 5))) = decide ((u + v) % 5 = s) := by decide

theorem rep5_cnv {L S T : Nat} {x y : Nat → Nat} (hx : V5 L x) (hy : V5 L y) (hS : Rep5 L S x)
    (hT : Rep5 L T y) : Rep5 L (cnv L S T) (fun r => (x r + y r) % 5) := by
  intro s hs
  unfold cnv
  refine bits_plane_stack5 (g := fun t r => decide ((x r + y r) % 5 = t)) (fun t ht => ?_) hs
  have a0 := bits_and (hS 0 (by omega)) (hT (t % 5) (Nat.mod_lt _ (by omega)))
  have a1 := bits_and (hS 1 (by omega)) (hT ((t + 4) % 5) (Nat.mod_lt _ (by omega)))
  have a2 := bits_and (hS 2 (by omega)) (hT ((t + 3) % 5) (Nat.mod_lt _ (by omega)))
  have a3 := bits_and (hS 3 (by omega)) (hT ((t + 2) % 5) (Nat.mod_lt _ (by omega)))
  have a4 := bits_and (hS 4 (by omega)) (hT ((t + 1) % 5) (Nat.mod_lt _ (by omega)))
  refine bits_congr (bits_or (bits_or (bits_or (bits_or a0 a1) a2) a3) a4) fun r hr => ?_
  exact cnv_finite t ht (x r) (hx r hr) (y r) (hy r hr)

theorem strictN_eq' (y : Nat) (k : Nat → Nat) : strictN y k = k y := by cases y <;> rfl

/-- the row sum is the one-hot stack of `∑ c_i x_i mod 5` -/
theorem rep5_rowSum {L : Nat} {c : Nat → Nat} {X : Nat → Nat} {x : Nat → Nat → Nat} (m : Nat)
    (hc : ∀ i, i < m → c i < 5) (hv : ∀ i, i < m → V5 L (x i)) (hX : ∀ i, i < m → Bin3 L (X i) (x i)) :
    Rep5 L (rowSum L c X m) (fun r => (∑ i ∈ Finset.range m, c i * x i r) % 5) := by
  induction m with
  | zero => exact rep5_congr (rep5_zer L) fun r _ => by simp
  | succ m ih =>
    have ih' := ih (fun i hi => hc i (by omega)) (fun i hi => hv i (by omega)) (fun i hi => hX i (by omega))
    unfold rowSum
    show Rep5 L (strictN (rowSum L c X m) fun a => cnv L a (scl L (c m) (oh L (X m)))) _
    rw [strictN_eq']
    have hsum : V5 L fun r => (∑ i ∈ Finset.range m, c i * x i r) % 5 := fun r _ => Nat.mod_lt _ (by omega)
    have hm : V5 L fun r => c m * x m r % 5 := fun r _ => Nat.mod_lt _ (by omega)
    refine rep5_congr (rep5_cnv hsum hm ih' (rep5_scl (hc m (by omega)) (hv m (by omega))
      (rep5_oh (hv m (by omega)) (hX m (by omega))))) fun r _ => ?_
    rw [Finset.sum_range_succ]
    exact (Nat.add_mod _ _ 5).symm


theorem rep5_unique {L S : Nat} {f g : Nat → Nat} (hf : V5 L f) (hg : V5 L g) (h1 : Rep5 L S f)
    (h2 : Rep5 L S g) : ∀ r, r < L → f r = g r := by
  intro r hr
  have a := h1 (f r) (hf r hr) r
  have b := h2 (f r) (hf r hr) r
  rw [a] at b
  simp only [hr, decide_true, Bool.true_and, decide_true] at b
  exact (of_decide_eq_true b.symm).symm

/-- the permuted coordinate (net applied to the three-plane stack) is binary coding of `x ∘ σ` -/
theorem bin3_netApply {k N : Nat} (hv : StagesValid k N) {x : Nat → Nat} {X0 : Nat}
    (h : Bin3 (2 ^ k) X0 x) :
    Bin3 (2 ^ k) (CFSG.KC.MonsterConv.Perm.netApply k (2 ^ k) (CFSG.KC.MonsterConv.Perm.repU (2 ^ k) 3) N X0)
      (fun r => x (benesPerm k N r)) := by
  intro b hb q
  have e1 := bits_pln (2 ^ k) (CFSG.KC.MonsterConv.Perm.netApply k (2 ^ k)
    (CFSG.KC.MonsterConv.Perm.repU (2 ^ k) 3) N X0) b q
  have hnet := (testBit_netApply (k := k) (W := 2 ^ k) (P := 3) rfl hv X0).1 b hb
  beta_reduce at e1 ⊢
  rw [e1]
  by_cases hq : q < 2 ^ k
  · have hp := benesPerm_lt hv hq
    have e3 := h b hb (benesPerm k N q)
    have e4 := bits_pln (2 ^ k) X0 b (benesPerm k N q)
    beta_reduce at e3 e4
    rw [e4] at e3
    simp only [hp, decide_true, Bool.true_and] at e3
    have e2 : b * 2 ^ k + q = 2 ^ k * b + q := by rw [Nat.mul_comm]
    have e5 : b * 2 ^ k + benesPerm k N q = 2 ^ k * b + benesPerm k N q := by rw [Nat.mul_comm]
    rw [e2, hnet q hq, ← e5, e3]
  · simp [hq]

theorem rowOK_sound {L k N : Nat} (hL : L = 2 ^ k) (hv : StagesValid k N) {c : Nat → Nat → Nat}
    {X : Nat → Nat} {x : Nat → Nat → Nat} {m j : Nat} (hjm : j < m)
    (hc : ∀ i, i < m → c j i < 5) (hvx : ∀ i, i < m → V5 L (x i)) (hX : ∀ i, i < m → Bin3 L (X i) (x i))
    (h : rowOK L k N c X m j = true) :
    ∀ r, r < L → (∑ i ∈ Finset.range m, c j i * x i r) % 5 = x j (benesPerm k N r) := by
  subst hL
  have h1 := rep5_rowSum (L := 2 ^ k) (c := c j) (X := X) (x := x) m hc hvx hX
  have h2 := rep5_oh (L := 2 ^ k) (x := fun r => x j (benesPerm k N r))
    (fun r hr => hvx j hjm _ (benesPerm_lt hv hr)) (bin3_netApply hv (hX j hjm))
  unfold rowOK at h
  have e := Nat.eq_of_beq_eq_true h
  rw [e] at h1
  exact rep5_unique (fun r _ => Nat.mod_lt _ (by omega))
    (fun r hr => hvx j hjm _ (benesPerm_lt hv hr)) h1 h2

end Om
