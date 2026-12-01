module

public import LeanEval.Ore.Sporadic.Local.BA.Theta2
public import LeanEval.Ore.Sporadic.B.C23.Cyc
public import LeanEval.Ore.Sporadic.B.C23.Abs

/-!
# B, 23: the element `w0` of order 23 of `Co2` in its `22`-dimensional `F₂`-module

`w0 = eps (evalWord W0)` has order 23, `w0 - 1` is invertible (no non-zero fixed vector) and `w0` has a
cyclic vector (the Krylov rows of `e₀` form an invertible matrix); all checked by kernel evaluation on row
bitmasks.
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.B23

open CFSG.LeanEval.Ore.Sporadic.Local.BA Matrix

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

local notation "Mt" => Matrix (Fin 22) (Fin 22) (ZMod 2)

/-- a word in `A, B` (letters `0 = A, 1 = A⁻¹, 2 = B, 3 = B⁻¹`) of order 23 in `Co2` -/
@[expose] def W0 : List ℕ := [3, 0, 3, 3, 3, 2, 0, 2, 2, 2, 2, 3, 2, 0, 2, 2, 3, 0, 0, 2, 0, 3, 2, 2, 0, 3, 2]

@[expose] def cL : List ℕ := wordL W0

@[expose] def addId (R : List ℕ) : List ℕ := (List.range 22).map fun i => R.getD i 0 ^^^ (1 <<< i)

@[expose] def dInv : List ℕ := [3756184, 2130330, 1862942, 2816047, 3956903, 2236554, 3812120, 2463319, 12202, 2828959, 2806661, 2530582, 2959377, 2031090, 2588007, 2895933, 2639918, 2454973, 91126, 539754, 1056258, 2557295]

@[expose] def kInv : List ℕ := [1, 2225280, 4167162, 2230692, 1906243, 1055859, 3235946, 210070, 462028, 3735462, 1213108, 3367760, 3255192, 2528862, 995061, 1123329, 1101202, 1549780, 1521104, 2198639, 909815, 1352892]

@[expose] def krL : List ℕ := (List.range 22).map fun i => (actL cL)^[i] 1

@[expose] def powL (R : List ℕ) : ℕ → List ℕ
  | 0 => idL
  | n + 1 => mulL (powL R n) R

theorem len_cL : cL.length = 22 := by decide +kernel
theorem len_dInv : dInv.length = 22 := by decide +kernel
theorem len_kInv : kInv.length = 22 := by decide +kernel
theorem len_krL : krL.length = 22 := by decide +kernel
theorem len_addId (R : List ℕ) : (addId R).length = 22 := by simp [addId]

theorem pow23 : powL cL 23 = idL := by decide +kernel
theorem dinv_ok : mulL (addId cL) dInv = idL := by decide +kernel
theorem kinv_ok : mulL krL kInv = idL := by decide +kernel
theorem cL_ne : cL ≠ idL := by decide +kernel

/-! ### transfer to matrices -/

theorem powL_spec (R : List ℕ) (hR : R.length = 22) :
    ∀ n, (powL R n).length = 22 ∧ bitM (powL R n) = bitM R ^ n
  | 0 => ⟨show idL.length = 22 by decide +kernel, by rw [pow_zero]; exact bitM_id⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := powL_spec R hR n
    refine ⟨by rw [powL, length_mulL, h1], ?_⟩
    rw [powL, bitM_mulL _ _ hR, h2, pow_succ]

theorem bitM_addId (R : List ℕ) : bitM (addId R) = bitM R + 1 := by
  ext i j
  have hi : (addId R).getD i 0 = R.getD i 0 ^^^ (1 <<< (i : ℕ)) := by
    simp [addId, List.getD_eq_getElem?_getD, i.2]
  have key : ∀ (a b : Bool), (if (a ^^ b) = true then (1 : ZMod 2) else 0) =
      (if a = true then 1 else 0) + (if b = true then 1 else 0) := by decide
  simp only [bitM, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, hi, Nat.testBit_xor,
    Nat.one_shiftLeft, Nat.testBit_two_pow]
  rw [key]
  congr 1
  by_cases h : (i : ℕ) = j
  · have : i = j := Fin.ext h
    simp [h, this]
  · have : i ≠ j := fun e => h (by rw [e])
    simp [h, this]

/-- the vector of bits of a natural number -/
@[expose] def bitvec (x : ℕ) : Fin 22 → ZMod 2 := fun j => if x.testBit j then 1 else 0

theorem vec_actL (B : List ℕ) (hB : B.length = 22) (x : ℕ) :
    bitvec (actL B x) = bitvec x ᵥ* bitM B := by
  ext j
  simp only [bitvec, Matrix.vecMul, dotProduct, bitM, Matrix.of_apply]
  rw [actL_bit, hB, Finset.sum_range]

theorem cM_pow23 : bitM cL ^ 23 = 1 := by
  rw [← (powL_spec cL len_cL 23).2, pow23, bitM_id]

theorem cM_pow2048 : bitM cL ^ (2 ^ 11) = bitM cL := by
  have : bitM cL ^ (2 ^ 11) = bitM cL ^ (23 * 89 + 1) := by norm_num
  rw [this, pow_succ, pow_mul, cM_pow23, one_pow, one_mul]

theorem vec_add_self (v : Fin 22 → ZMod 2) : v + v = 0 := by
  ext j
  simp [CharTwo.add_self_eq_zero]

theorem cM_fix (v : Fin 22 → ZMod 2) (hv : v ᵥ* bitM cL = v) : v = 0 := by
  have h1 : bitM (addId cL) * bitM dInv = 1 := by
    rw [← bitM_mulL _ _ len_dInv, dinv_ok, bitM_id]
  rw [bitM_addId] at h1
  have h2 : v ᵥ* (bitM cL + 1) = 0 := by
    rw [Matrix.vecMul_add, Matrix.vecMul_one, hv, vec_add_self]
  calc v = v ᵥ* ((bitM cL + 1) * bitM dInv) := by rw [h1, Matrix.vecMul_one]
    _ = (v ᵥ* (bitM cL + 1)) ᵥ* bitM dInv := by rw [Matrix.vecMul_vecMul]
    _ = 0 := by rw [h2]; simp

theorem kry_eq : kry (bitM cL) (bitvec 1) = bitM krL := by
  have hit : ∀ i : ℕ, bitvec ((actL cL)^[i] 1) = bitvec 1 ᵥ* bitM cL ^ i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply', vec_actL cL len_cL, ih, pow_succ, Matrix.vecMul_vecMul]
  ext i j
  have hi : krL.getD i 0 = (actL cL)^[(i : ℕ)] 1 := by
    unfold krL
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.2]
    rfl
  show (bitvec 1 ᵥ* bitM cL ^ (i : ℕ)) j = if (krL.getD i 0).testBit j then 1 else 0
  rw [← hit, hi]
  rfl

theorem kry_unit : IsUnit (kry (bitM cL) (bitvec 1)).det := by
  have : bitM krL * bitM kInv = 1 := by
    rw [← bitM_mulL _ _ len_kInv, kinv_ok, bitM_id]
  rw [kry_eq]
  exact Matrix.isUnit_det_of_right_inverse this

/-! ### the group-level statement -/

abbrev GL22 := GL (Fin 22) (ZMod 2)

/-- `w0 ∈ Co2 ≤ GL22(F₂)` -/
@[expose] noncomputable def w0 : GL22 := eps (evalWord W0)

theorem coe_w0 : (w0 : Mt) = bitM cL := coe_eps_eval W0

theorem w0_mem : w0 ∈ eps.range := ⟨_, rfl⟩

theorem w0_pow23 : w0 ^ 23 = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, coe_w0, cM_pow23]
  rfl

theorem w0_ne_one : w0 ≠ 1 := by
  intro h
  have h1 : (bitM cL : Mt) = 1 := by rw [← coe_w0, h]; rfl
  have := cM_fix (bitvec 1) (by rw [h1, Matrix.vecMul_one])
  have h2 := congrFun this 0
  simp [bitvec] at h2

theorem orderOf_w0 : orderOf w0 = 23 := by
  haveI : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  exact orderOf_eq_prime w0_pow23 w0_ne_one

theorem card_range_eps : Nat.card eps.range = 2 ^ 18 * 3 ^ 6 * 5 ^ 3 * 7 * 11 * 23 := by
  rw [natCard_eps_range]; norm_num

theorem factorization_23_eps : (Nat.card eps.range).factorization 23 = 1 := by
  rw [card_range_eps]
  have hp : Nat.Prime 23 := by norm_num
  have h1 : 23 ^ 1 ∣ 2 ^ 18 * 3 ^ 6 * 5 ^ 3 * 7 * 11 * 23 := by norm_num
  have h2 : ¬ 23 ^ 2 ∣ 2 ^ 18 * 3 ^ 6 * 5 ^ 3 * 7 * 11 * 23 := by norm_num
  have a := (hp.pow_dvd_iff_le_factorization (by norm_num)).1 h1
  have b : ¬ 2 ≤ (2 ^ 18 * 3 ^ 6 * 5 ^ 3 * 7 * 11 * 23 : ℕ).factorization 23 :=
    fun h => h2 ((hp.pow_dvd_iff_le_factorization (by norm_num)).2 h)
  omega

/-- every element of order 23 of `Co2` is conjugate to a power of `w0` -/
theorem conj_w0 (c : GL22) (hc : c ∈ eps.range) (hoc : orderOf c = 23) :
    ∃ g : GL22, ∃ j : ℕ, ¬ 23 ∣ j ∧ c = g * w0 ^ j * g⁻¹ := by
  haveI : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  haveI : Finite eps.range := inferInstance
  let a : eps.range := ⟨w0, w0_mem⟩
  let b : eps.range := ⟨c, hc⟩
  have ha : orderOf a = 23 := by rw [Subgroup.orderOf_mk]; exact orderOf_w0
  have hb : orderOf b = 23 := by rw [Subgroup.orderOf_mk]; exact hoc
  have hP : ∀ x : eps.range, orderOf x = 23 →
      Nat.card (Subgroup.zpowers x) = 23 ^ (Nat.card eps.range).factorization 23 := by
    intro x hx
    rw [Nat.card_zpowers, hx, factorization_23_eps]; norm_num
  let S1 : Sylow 23 eps.range := Sylow.ofCard (Subgroup.zpowers a) (hP a ha)
  let S2 : Sylow 23 eps.range := Sylow.ofCard (Subgroup.zpowers b) (hP b hb)
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq eps.range S1 S2
  have hbS2 : b ∈ (S2 : Subgroup eps.range) := Subgroup.mem_zpowers b
  rw [← hh, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hbS2
  have hbS1 : (MulAut.conj h)⁻¹ • b ∈ Subgroup.zpowers a := hbS2
  have e : (MulAut.conj h)⁻¹ • b = h⁻¹ * b * h⁻¹⁻¹ := by
    simp [MulAut.smul_def, MulAut.conj_symm_apply]
  rw [e] at hbS1
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hbS1
  have hk' : w0 ^ k = (h : GL22)⁻¹ * c * (h : GL22) := by
    have := congrArg Subtype.val hk
    simpa using this
  have h3 : (w0 : GL22) ^ (23 : ℤ) = 1 := by simpa using w0_pow23
  have hmod : w0 ^ k = w0 ^ ((k % 23).toNat) := by
    have h0 : 0 ≤ k % (23 : ℤ) := Int.emod_nonneg _ (by norm_num)
    rw [zpow_eq_zpow_emod k h3, ← zpow_natCast, Int.toNat_of_nonneg h0]
  refine ⟨(h : GL22), (k % 23).toNat, ?_, ?_⟩
  · intro hd
    have h1 : w0 ^ ((k % 23).toNat) = 1 := by
      obtain ⟨m, hm⟩ := hd
      rw [hm, pow_mul, w0_pow23, one_pow]
    have : (h : GL22)⁻¹ * c * (h : GL22) = 1 := by rw [← hk', hmod, h1]
    have hc1 : c = 1 := by
      have := congrArg (fun x => (h : GL22) * x * (h : GL22)⁻¹) this
      simpa [mul_assoc] using this
    rw [hc1, orderOf_one] at hoc
    omega
  · rw [← hmod, hk']
    group

theorem frob_w0 (s : GL22) (hs : s * w0 = w0 * s) : s ^ (2 ^ 11) = s := by
  have h3 : (s : Mt) * bitM cL = bitM cL * (s : Mt) := by
    have := congrArg Units.val hs
    rwa [Units.val_mul, Units.val_mul, coe_w0] at this
  have h4 := commutant_frob (bitM cL) (bitvec 1) kry_unit 11 cM_pow2048 (s : Mt) h3
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  exact h4

/-- an element of order 23 of `Co2` has no non-zero fixed vector in the module `F₂²²` -/
theorem fix_of_order23 (c : GL22) (hc : c ∈ eps.range) (hoc : orderOf c = 23)
    (v : Fin 22 → ZMod 2) (hv : v ᵥ* (c : Mt) = v) : v = 0 := by
  obtain ⟨g, j, hj, hcg⟩ := conj_w0 c hc hoc
  refine fix_abs (fun (v : Fin 22 → ZMod 2) (g : GL22) => v ᵥ* (g : Mt)) 0 ?_ ?_ ?_ w0_pow23 ?_ hj hcg hv
  · intro v g h
    show (v ᵥ* (g : Mt)) ᵥ* (h : Mt) = v ᵥ* ((g * h : GL22) : Mt)
    rw [Matrix.vecMul_vecMul]; rfl
  · intro v
    show v ᵥ* (1 : Mt) = v
    exact Matrix.vecMul_one v
  · intro g
    exact Matrix.zero_vecMul _
  · intro u hu
    have : u ᵥ* bitM cL = u := by rw [← coe_w0]; exact hu
    exact cM_fix u this

/-- the commutant of an element of order 23 of `Co2` in `GL22(F₂)` is fixed by the `2^11`-power map -/
theorem frob_of_order23 (c : GL22) (hc : c ∈ eps.range) (hoc : orderOf c = 23)
    (s : GL22) (hs : s * c = c * s) : s ^ (2 ^ 11) = s := by
  obtain ⟨g, j, hj, hcg⟩ := conj_w0 c hc hoc
  exact frob_abs w0_pow23 (2 ^ 11) frob_w0 hj hcg s hs

/-- a `2`-element commuting with an element of order 23 of `Co2` is trivial -/
theorem two_elt_trivial (c : GL22) (hc : c ∈ eps.range) (hoc : orderOf c = 23)
    (s : GL22) (hs : s * c = c * s) (m : ℕ) (h2 : s ^ (2 ^ m) = 1) : s = 1 :=
  trivial_of_frob (frob_of_order23 c hc hoc s hs) m h2

end CFSG.LeanEval.Ore.B23
