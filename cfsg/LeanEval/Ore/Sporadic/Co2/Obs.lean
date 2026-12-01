module

public import LeanEval.Ore.Sporadic.Co2.Model

/-!
# Obstruction tests (kernel-checkable necessary conditions)

If `c ∈ J D` commutes (resp. intertwines) with `r` and sends `b_j ↦ p_j`, then
`c : r^m b_j ↦ r2^m p_j` is a linear map preserving the invariant bilinear form.  We detect
violations by explicit linear-dependency witnesses and Gram mismatches.
-/

public section

namespace CFSG.LeanEval.Ore.Co2M

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native Matrix

variable {D : VecData}

/-! ### bit helpers -/

@[expose] def zeroD (d x : ℕ) : Bool := (List.range d).all fun j => !x.testBit j
@[expose] def nzD (d x : ℕ) : Bool := (List.range d).any fun j => x.testBit j

theorem zeroD_sound {d x : ℕ} (h : zeroD d x = true) : toVecD d x = 0 := by
  funext j
  simp only [zeroD, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  rw [toVecD_apply, if_neg (by simp [h j.1 j.2])]
  rfl

theorem nzD_sound {d x : ℕ} (h : nzD d x = true) : toVecD d x ≠ 0 := by
  simp only [nzD, List.any_eq_true, List.mem_range] at h
  obtain ⟨j, hj, hx⟩ := h
  intro e
  have := congrFun e ⟨j, hj⟩
  rw [toVecD_apply, if_pos hx] at this
  exact one_ne_zero this

/-! ### xor sums over index masks -/

@[expose] def xsumAux (lam : ℕ) : ℕ → List ℕ → ℕ → ℕ
  | _, [], acc => acc
  | i, x :: L, acc => xsumAux lam (i + 1) L (if lam.testBit i then acc ^^^ x else acc)

@[expose] def xsum (lam : ℕ) (L : List ℕ) : ℕ := xsumAux lam 0 L 0

theorem xsumAux_lin {d : ℕ} (f : (Fin d → ZMod 2) → (Fin d → ZMod 2)) (hf : ∀ u v, f (u + v) = f u + f v)
    (hf0 : f 0 = 0) (lam : ℕ) :
    ∀ (U U' : List ℕ), List.Forall₂ (fun x x' => f (toVecD d x) = toVecD d x') U U' →
      ∀ (i acc acc' : ℕ), f (toVecD d acc) = toVecD d acc' →
        f (toVecD d (xsumAux lam i U acc)) = toVecD d (xsumAux lam i U' acc') := by
  intro U U' h
  induction h with
  | nil => intro i acc acc' hacc; simpa [xsumAux] using hacc
  | cons hxy _ ih =>
    intro i acc acc' hacc
    simp only [xsumAux]
    apply ih
    split_ifs
    · rw [toVecD_xor, toVecD_xor, hf, hacc, hxy]
    · exact hacc

theorem xsum_lin {d : ℕ} (f : (Fin d → ZMod 2) → (Fin d → ZMod 2)) (hf : ∀ u v, f (u + v) = f u + f v)
    (hf0 : f 0 = 0) (lam : ℕ) (U U' : List ℕ)
    (h : List.Forall₂ (fun x x' => f (toVecD d x) = toVecD d x') U U') :
    f (toVecD d (xsum lam U)) = toVecD d (xsum lam U') :=
  xsumAux_lin f hf hf0 lam U U' h 0 0 0 (by simp [toVecD_zero, hf0])

/-! ### the bilinear form on bitmasks -/

@[expose] def dotBold (d x y : ℕ) : Bool :=
  (List.range d).foldl (fun acc j => xor acc (x.testBit j && y.testBit j)) false

theorem dotBold_sound (d x y : ℕ) :
    (if dotBold d x y then (1 : ZMod 2) else 0) = toVecD d x ⬝ᵥ toVecD d y := by
  have key : ∀ n : ℕ, n ≤ d → ∀ acc : Bool,
      (if (List.range n).foldl (fun acc j => xor acc (x.testBit j && y.testBit j)) acc then (1 : ZMod 2) else 0)
        = (if acc then 1 else 0) +
          ∑ j ∈ Finset.range n, (if x.testBit j then (1 : ZMod 2) else 0) * (if y.testBit j then 1 else 0) := by
    intro n
    induction n with
    | zero => intro _ acc; cases acc <;> simp
    | succ n ih =>
      intro hn acc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ, ← add_assoc, ← ih (by omega) acc]
      generalize (List.range n).foldl (fun acc j => xor acc (x.testBit j && y.testBit j)) acc = ac
      cases ac <;> cases hx : x.testBit n <;> cases hy : y.testBit n <;> simp [hx, hy] <;> decide
  unfold dotBold
  rw [key d le_rfl false]
  simp only [Bool.false_eq_true, if_false, zero_add]
  rw [dotProduct, ← Fin.sum_univ_eq_sum_range (fun j => (if x.testBit j then (1 : ZMod 2) else 0) *
    (if y.testBit j then 1 else 0)) d]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [toVecD_apply, toVecD_apply]


/-! ### fast parity-based dot product -/

instance : Std.Associative (· ^^ · : Bool → Bool → Bool) := ⟨Bool.xor_assoc⟩
instance : Std.Commutative (· ^^ · : Bool → Bool → Bool) := ⟨Bool.xor_comm⟩

@[expose] def par64 (z : ℕ) : ℕ :=
  let a0 := z ^^^ (z >>> 32)
  let a := a0 ^^^ (a0 >>> 16)
  let b := a ^^^ (a >>> 8)
  let c := b ^^^ (b >>> 4)
  let d := c ^^^ (c >>> 2)
  let e := d ^^^ (d >>> 1)
  e % 2

theorem par64_bit (z : ℕ) :
    par64 z = ((List.range 64).foldl (fun acc j => xor acc (z.testBit j)) false).toNat := by
  unfold par64
  simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  have h : ∀ w : ℕ, w % 2 = (w.testBit 0).toNat := by
    intro w
    rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one w with h | h <;> simp [h]
  rw [h]
  simp only [Nat.testBit_xor, Nat.testBit_shiftRight]
  simp only [Nat.reduceAdd]
  congr 1
  simp only [Bool.xor_assoc, Bool.xor_false, Bool.false_xor]
  ac_rfl

@[expose] def dotB (d x y : ℕ) : Bool := par64 ((x &&& y) % 2 ^ d) == 1

theorem fold_trunc (g : ℕ → Bool) (d : ℕ) : ∀ n, n ≤ d →
    (List.range n).foldl (fun acc j => xor acc (decide (j < d) && g j)) false =
      (List.range n).foldl (fun acc j => xor acc (g j)) false := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    rw [List.range_succ, List.foldl_append, List.foldl_append, ih (by omega)]
    simp [show n < d by omega]

theorem fold_extend (g : ℕ → Bool) (d : ℕ) : ∀ m, d ≤ m →
    (List.range m).foldl (fun acc j => xor acc (decide (j < d) && g j)) false =
      (List.range d).foldl (fun acc j => xor acc (g j)) false := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact fold_trunc g d d le_rfl
  | succ m hm ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp [show ¬ m < d by omega]

theorem dotB_eq_old (d x y : ℕ) (hd : d ≤ 64) : dotB d x y = dotBold d x y := by
  unfold dotB dotBold
  rw [par64_bit]
  have hz : ∀ j, ((x &&& y) % 2 ^ d).testBit j = (decide (j < d) && (x.testBit j && y.testBit j)) := by
    intro j
    rw [Nat.testBit_mod_two_pow, Nat.testBit_and]
  simp only [hz]
  have := fold_extend (fun j => x.testBit j && y.testBit j) d 64 hd
  rw [this]
  cases ((List.range d).foldl (fun acc j => xor acc (x.testBit j && y.testBit j)) false) <;> simp

theorem dotB_sound (d x y : ℕ) (hd : d ≤ 64) :
    (if dotB d x y then (1 : ZMod 2) else 0) = toVecD d x ⬝ᵥ toVecD d y := by
  rw [dotB_eq_old d x y hd, dotBold_sound]

/-! ### iterates -/

@[expose] def itV (R : List ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => x
  | m + 1 => vm R (itV R x m)

@[expose] def powList (R : List ℕ) (x n : ℕ) : List ℕ := (List.range n).map (itV R x)

@[expose] def lst (R : List ℕ) (xs : List ℕ) (n : ℕ) : List ℕ :=
  xs.flatMap fun x => powList R x n

theorem itV_act {R : List ℕ} {r : J D} (hr : RepL D R r) (x m : ℕ) :
    toVecD D.d (itV R x m) = (r ^ m) • toVecD D.d x := by
  induction m with
  | zero => simp [itV]
  | succ m ih =>
    rw [itV, ← hr.act, ih, pow_succ', mul_smul]

theorem comm_pow {c r r2 : J D} (hc : c * r = r2 * c) (m : ℕ) : c * r ^ m = r2 ^ m * c := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, ← mul_assoc, ih, mul_assoc, mul_assoc, ← hc]

theorem powList_forall₂ {R R2 : List ℕ} {r r2 c : J D} (hr : RepL D R r) (hr2 : RepL D R2 r2)
    (hc : c * r = r2 * c) {x p : ℕ} (hx : c • toVecD D.d x = toVecD D.d p) (n : ℕ) :
    List.Forall₂ (fun u u' => c • toVecD D.d u = toVecD D.d u') (powList R x n)
      (powList R2 p n) := by
  unfold powList
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.forall₂_same.2 fun m _ => ?_
  rw [itV_act hr, itV_act hr2, ← hx, ← mul_smul, ← mul_smul, comm_pow hc m]

theorem lst_forall₂ {R R2 : List ℕ} {r r2 c : J D} (hr : RepL D R r) (hr2 : RepL D R2 r2)
    (hc : c * r = r2 * c) {xs ps : List ℕ}
    (h : List.Forall₂ (fun x p => c • toVecD D.d x = toVecD D.d p) xs ps) (n : ℕ) :
    List.Forall₂ (fun u u' => c • toVecD D.d u = toVecD D.d u') (lst R xs n) (lst R2 ps n) := by
  induction h with
  | nil => simp [lst]
  | cons hxp _ ih =>
    simp only [lst, List.flatMap_cons] at ih ⊢
    exact List.rel_append (powList_forall₂ hr hr2 hc hxp n) ih

/-! ### witness search (unverified), verification (verified) -/

@[expose] def reduceV (basis : List (ℕ × ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, u, u', m => (u, u', m)
  | f + 1, u, u', m =>
    if u = 0 then (u, u', m) else
      match basis.find? (fun e => e.1 == Nat.log2 u) with
      | some (_, bu, bu', bm) => reduceV basis f (u ^^^ bu) (u' ^^^ bu') (m ^^^ bm)
      | none => (u, u', m)

@[expose] def findWAux (d : ℕ) : List ℕ → List ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ) → Option ℕ
  | x :: U, x' :: U', i, basis =>
    match reduceV basis (d + 1) x x' (1 <<< i) with
    | (u, u', m) =>
      if u = 0 then (if nzD d u' then some m else findWAux d U U' (i + 1) basis)
      else findWAux d U U' (i + 1) ((Nat.log2 u, u, u', m) :: basis)
  | _, _, _, _ => none

@[expose] def wit (d : ℕ) (U U' : List ℕ) : Bool :=
  match findWAux d U U' 0 [] with
  | some lam => zeroD d (xsum lam U) && nzD d (xsum lam U')
  | none => false

@[expose] def gramMis (d : ℕ) (Mt : List ℕ) (U U' : List ℕ) : Bool :=
  let W := U.map (vm Mt)
  let W' := U'.map (vm Mt)
  (List.range U.length).any fun a => (List.range (a + 1)).any fun b =>
    dotB d (U.getD a 0) (W.getD b 0) != dotB d (U'.getD a 0) (W'.getD b 0)

/-- The obstruction test for `c r = r2 c`, `c b_j = p_j`. -/
@[expose] def obsAt (d : ℕ) (Mt R R2 : List ℕ) (xs ps : List ℕ) (n : ℕ) : Bool :=
  gramMis d Mt (lst R xs 3) (lst R2 ps 3) ||
  (wit d (lst R xs n) (lst R2 ps n) || wit d (lst R2 ps n) (lst R xs n) ||
    gramMis d Mt (lst R xs n) (lst R2 ps n))

section Sound

variable (hB : BaseFacts D)

/-- The invariant form. -/
def Bsem (D : VecData) (Mr : Array ℕ) (u v : Fin D.d → ZMod 2) : ZMod 2 :=
  u ⬝ᵥ (rowsMatrix D.d Mr *ᵥ v)

theorem smul_add' (c : J D) (u v : Fin D.d → ZMod 2) : c • (u + v) = c • u + c • v := by
  simp only [smul_vec, Matrix.mulVec_add]

theorem smul_zero' (c : J D) : c • (0 : Fin D.d → ZMod 2) = 0 := by
  simp only [smul_vec, Matrix.mulVec_zero]

theorem mulVec_dot {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (u w : Fin n → ZMod 2) :
    (A *ᵥ u) ⬝ᵥ w = u ⬝ᵥ (Aᵀ *ᵥ w) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem Bsem_smul {Mr : Array ℕ}
    (hM : ∀ g : J D, (mat D g)ᵀ * rowsMatrix D.d Mr * mat D g = rowsMatrix D.d Mr)
    (c : J D) (u v : Fin D.d → ZMod 2) : Bsem D Mr (c • u) (c • v) = Bsem D Mr u v := by
  have h := hM c
  simp only [mat] at h
  simp only [Bsem, smul_vec]
  rw [mulVec_dot, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h]

theorem wit_sound {U U' : List ℕ} {c : J D}
    (h : List.Forall₂ (fun u u' => c • toVecD D.d u = toVecD D.d u') U U')
    (hw : wit D.d U U' = true) : False := by
  unfold wit at hw
  split at hw
  · rename_i lam hlam
    simp only [Bool.and_eq_true] at hw
    have h1 := xsum_lin (fun v => c • v) (smul_add' c) (smul_zero' c) lam U U' h
    rw [zeroD_sound hw.1, smul_zero'] at h1
    exact nzD_sound hw.2 h1.symm
  · simp at hw

theorem wit_sound' {U U' : List ℕ} {c : J D}
    (h : List.Forall₂ (fun u u' => c • toVecD D.d u = toVecD D.d u') U U')
    (hw : wit D.d U' U = true) : False := by
  unfold wit at hw
  split at hw
  · rename_i lam hlam
    simp only [Bool.and_eq_true] at hw
    have h1 := xsum_lin (fun v => c • v) (smul_add' c) (smul_zero' c) lam U U' h
    have h2 := zeroD_sound hw.1
    rw [← h1] at h2
    have h3 : toVecD D.d (xsum lam U) = 0 := by
      have := congrArg (fun v => c⁻¹ • v) h2
      simpa [inv_smul_smul, smul_zero'] using this
    exact nzD_sound hw.2 h3
  · simp at hw

theorem Bn_sem (hd : D.d ≤ 64) (Mr : Array ℕ) {Mt : List ℕ} (hMt : Mt.toArray = transposeRows D.d Mr)
    (hl : Mt.length = D.d) (x y : ℕ) :
    (if dotB D.d x (vm Mt y) then (1 : ZMod 2) else 0) =
      Bsem D Mr (toVecD D.d x) (toVecD D.d y) := by
  rw [dotB_sound _ _ _ hd, Bsem, rowsMatrix_mulVec, vm_eq, hl, hMt]

theorem gramMis_sound (hd : D.d ≤ 64) {Mr : Array ℕ} {Mt : List ℕ} (hMt : Mt.toArray = transposeRows D.d Mr)
    (hMl : Mt.length = D.d)
    (hM : ∀ g : J D, (mat D g)ᵀ * rowsMatrix D.d Mr * mat D g = rowsMatrix D.d Mr)
    {U U' : List ℕ} {c : J D}
    (h : List.Forall₂ (fun u u' => c • toVecD D.d u = toVecD D.d u') U U')
    (hg : gramMis D.d Mt U U' = true) : False := by
  have hl := h.length_eq
  rw [List.forall₂_iff_get] at h
  obtain ⟨-, h⟩ := h
  unfold gramMis at hg
  simp only [List.any_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hg
  obtain ⟨a, ha, b, hb, hne⟩ := hg
  have hb' : b < U.length := by omega
  have ha' : a < U'.length := by omega
  have hb'' : b < U'.length := by omega
  have e1 := h a ha ha'
  have e2 := h b hb' hb''
  simp only [List.get_eq_getElem] at e1 e2
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem ha,
    List.getElem?_eq_getElem ha', List.getElem?_eq_getElem hb', List.getElem?_eq_getElem hb'',
    Option.map_some, Option.getD_some] at hne
  apply hne
  have k1 := Bn_sem (D := D) hd Mr hMt hMl U[a] U[b]
  have k2 := Bn_sem (D := D) hd Mr hMt hMl U'[a] U'[b]
  rw [← e1, ← e2, Bsem_smul hM] at k2
  rw [← k1] at k2
  by_cases p : dotB D.d U[a] (vm Mt U[b]) = true <;>
    by_cases q : dotB D.d U'[a] (vm Mt U'[b]) = true <;>
    simp_all
  all_goals first | exact one_ne_zero (k1.trans k2.symm) | exact zero_ne_one (k1.trans k2.symm)

theorem obsAt_sound (hd : D.d ≤ 64) {Mr : Array ℕ} {Mt : List ℕ} (hMt : Mt.toArray = transposeRows D.d Mr)
    (hMl : Mt.length = D.d)
    (hM : ∀ g : J D, (mat D g)ᵀ * rowsMatrix D.d Mr * mat D g = rowsMatrix D.d Mr)
    {R R2 : List ℕ} {r r2 c : J D} (hr : RepL D R r) (hr2 : RepL D R2 r2) (hc : c * r = r2 * c)
    {xs ps : List ℕ}
    (h : List.Forall₂ (fun x p => c • toVecD D.d x = toVecD D.d p) xs ps) (n : ℕ) :
    obsAt D.d Mt R R2 xs ps n = false := by
  have hU := lst_forall₂ hr hr2 hc h n
  have hU3 := lst_forall₂ hr hr2 hc h 3
  by_contra hne
  simp only [obsAt, Bool.or_eq_true, Bool.not_eq_false] at hne
  rcases hne with h0 | (h1 | h2) | h3
  · exact gramMis_sound hd hMt hMl hM hU3 h0
  · exact wit_sound hU h1
  · exact wit_sound' hU h2
  · exact gramMis_sound hd hMt hMl hM hU h3

end Sound

end CFSG.LeanEval.Ore.Co2M
