module

public import LeanEval.Ore.Sporadic.B.P7K.Final
public import LeanEval.Ore.Sporadic.B.P7.D4
public import CFSG.Monster.GMS.BabyCover
public import LeanEval.Ore.Sporadic.B.P7K.LinkGlue
public import LeanEval.Ore.Sporadic.B.P7K.GGen
public import LeanEval.Ore.Sporadic.B.P7K.Rk3F
public import LeanEval.Ore.Sporadic.B.P7K.Rk5F
public import LeanEval.Ore.Sporadic.B.P7K.Rk6F
public import LeanEval.Ore.Sporadic.B.P7K.Rk7F
public import LeanEval.Ore.Sporadic.B.P7K.Rk8F
public import LeanEval.Ore.Sporadic.B.P7K.Rk10F
public import LeanEval.Ore.Sporadic.B.P7K.Rk11F
public import LeanEval.Ore.Sporadic.B.P7K.OrbFinal
public import LeanEval.Ore.Sporadic.B.P7K.CheckNC
public import LeanEval.Ore.Sporadic.B.P7K.Wit0
public import LeanEval.Ore.Sporadic.B.P7K.Wit1
public import LeanEval.Ore.Sporadic.B.P7K.Wit2
public import LeanEval.Ore.Sporadic.B.P7K.Wit4
public import LeanEval.Ore.Sporadic.B.P7K.Wit9
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSevenLocalElems
public import CFSG.HardMathSupport.Dickson.BMRows.CensusB7

/-!
# P7K: link of `C_B(xSeven) = 7 × K` to the permutation side

`P7Link` packages the five generator permutations `s` of `P7K` (tables `LtN`, `|⟨s⟩| ≤ 80640`)
together with an embedding `f : ⟨s⟩ →* B` onto a complement of `⟨xSeven⟩` in `C_B(xSeven)`.
`P7Link.Wit` is the D4 commutator-witness property for the images of the 12 class representatives.
`p7_data` (sorried; tasks) provides both; `H_P7D4_of_data` derives `H_P7D4 xSeven` from them.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.P7K

open CFSG.LeanEval.Ore.CertKitBig CFSG.Blueprint CFSG.Monster.GMS Subgroup
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSeven
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSevenLocal
open CFSG.Monster.B

/-- The link of `C_B(xSeven)` with the permutation group `⟨s⟩` of `P7K`. -/
structure P7Link where
  s : Fin 5 → P 80640
  hs : ∀ i : Fin 5, ∀ x < 80640, app (s i) x = LtN i x
  hle : Nat.card (GpS s) ≤ 80640
  f : GpS s →* NativeSporadic.B
  inj : Function.Injective f
  cent : ∀ h, f h ∈ centralizer ({xSeven} : Set NativeSporadic.B)
  disj : ∀ h, f h ∈ zpowers xSeven → h = 1
  gen : ∀ k ∈ centralizer ({xSeven} : Set NativeSporadic.B), ∃ (b : ℕ) (h : GpS s), k = xSeven ^ b * f h
  /-- `f` sends the permutation `s i` to the generator `gGen i` -/
  hf : ∀ i : Fin 5, f ⟨s i, Subgroup.subset_closure ⟨i, rfl⟩⟩ = gGen i

/-- D4 witnesses: for every family of class representatives, `xSeven^a · f (r j)` is a commutator
whenever it satisfies the side conditions of `H_P7D4`. -/
def P7Link.Wit (D : P7Link) : Prop :=
  ∀ r : Fin 12 → GpS D.s, (∀ j, app (r j : P 80640) 0 = WPTS.getD j 0) →
    ∀ (j : Fin 12) (a : ℕ), ¬ 7 ∣ a → orderOf (D.f (r j)) ≠ 1 → (∃ n, orderOf (D.f (r j)) = 2 ^ n) →
      ¬ BabyInv 1 (D.f (r j) ^ (orderOf (D.f (r j)) / 2)) →
        xSeven ^ a * D.f (r j) ∈ commutatorSet NativeSporadic.B

/-- The letter tables are mutually inverse permutations of the `80640` points. -/
theorem letter_facts (i : Fin 5) (x : ℕ) (hx : x < 80640) :
    LtN (i.1 + 5) x < 80640 ∧ LtN i.1 x < 80640 ∧ LtN (i.1 + 5) (LtN i.1 x) = x ∧
      LtN i.1 (LtN (i.1 + 5) x) = x := by
  have h := chk_all.let_ x hx
  unfold chkLet at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h i.1 i.2
  exact ⟨h2, h1, h3, h4⟩

/-- the permutation `s i` of the table `LtN i` -/
@[expose] def sP (i : Fin 5) : P 80640 where
  toFun k := ⟨LtN i.1 k.1, (letter_facts i k.1 k.2).2.1⟩
  invFun k := ⟨LtN (i.1 + 5) k.1, (letter_facts i k.1 k.2).1⟩
  left_inv k := Fin.ext (letter_facts i k.1 k.2).2.2.1
  right_inv k := Fin.ext (letter_facts i k.1 k.2).2.2.2

theorem sP_app (i : Fin 5) : ∀ x < 80640, app (sP i) x = LtN i.1 x := by
  intro x hx
  simp [app, hx, sP]

theorem sP_inv (i : Fin 5) (k : Fin 80640) :
    ((sP i)⁻¹ k).1 = LtN (i.1 + 5) k.1 := rfl

set_option maxRecDepth 100000 in
/-- `B` acts on the right on row vectors of the `4370`-dimensional module. -/
@[expose] noncomputable def bAct : RAct NativeSporadic.B (Fin 4370 → ZMod 2) where
  act v b := Matrix.vecMul v (bMat b)
  mul v a b := by simp [map_mul, Matrix.vecMul_vecMul]
  one v := by simp

theorem bAct_act (v : Fin 4370 → ZMod 2) (b : NativeSporadic.B) :
    bAct.act v b = Matrix.vecMul v (bMat b) := by
  simp [bAct]

/-- **Orbit data** (task): the regular orbit of a vector of the `4370`-dimensional module under
`⟨gGen⟩` is the set of `80640` points, with the letter tables `LtN`: `φ j · gGen i = φ (LtN (i+5) j)`,
`φ` injective on the points and `xSeven` moves `φ 0`.  (Found by `tools/bm`; the tables are the
Cayley graph of `⟨sThree, sFour, fSeven, uOne, uTwo⟩ ≅ K`, BFS-labelled.) -/
theorem p7_orbit : ∃ φ : ℕ → (Fin 4370 → ZMod 2),
    (∀ j k, j < 80640 → k < 80640 → φ j = φ k → j = k) ∧
    (∀ i : Fin 5, ∀ j < 80640, Matrix.vecMul (φ j) (bMat (gGen i)) = φ (LtN (i.1 + 5) j)) ∧
    Matrix.vecMul (φ 0) (bMat xSeven) ≠ φ 0 := orbit_data

theorem gGen_comm (i : Fin 5) : gGen i * xSeven = xSeven * gGen i := by
  have L := localParts_of_certificate
  fin_cases i
  · exact L.s3_x
  · exact L.s4_x
  · exact L.f_x
  · exact L.u1_x
  · exact L.u2_x

/-- **The link** `C_B(xSeven) = ⟨xSeven⟩ × K`, `K = ⟨s⟩`, from the orbit data. -/
theorem p7_link : Nonempty P7Link := by
  obtain ⟨φ, hinj, hact, hmove⟩ := p7_orbit
  haveI : Finite NativeSporadic.B := CFSG.Monster.B.Pinned.finite_B
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hx7 : xSeven ^ 7 = 1 := bSevenElem_parts.x_pow
  have hx1 : xSeven ≠ 1 := bSevenElem_parts.x_ne
  have hle : Nat.card (GpS sP) ≤ 80640 := card_gps_le chk_all sP_app
  have hge : 80640 ≤ Nat.card (GpS sP) := card_gps_ge chk_all sP_app
  have hcen : ∀ z ∈ GpS sP, (∀ i, sP i * z = z * sP i) → z ^ 7 = 1 → z = 1 :=
    fun z hz hc h7 => p7K_central chk_all nc_all sP_app hle z hz hc h7
  have hCle : Nat.card (centralizer ({xSeven} : Set NativeSporadic.B)) ≤ 564480 :=
    Nat.le_of_dvd (by norm_num)
      (CFSG.HardMathSupport.Dickson.BMRows.card_centralizer_seven_B_dvd xSeven
        (orderOf_eq_prime hx7 hx1))
  have hactP : ∀ (i : Fin 5) (k : Fin 80640),
      bAct.act (φ k.1) (gGen i) = φ ((sP i)⁻¹ k).1 := by
    intro i k
    rw [sP_inv, bAct_act]
    exact hact i k.1 k.2
  have hmove' : bAct.act (φ (0 : Fin 80640).1) xSeven ≠ φ (0 : Fin 80640).1 := by
    rw [bAct_act]
    exact hmove
  obtain ⟨f, finj, fcomm, fdisj, fgen, fhf⟩ := link_abstract bAct xSeven hx7 hx1 gGen
    gGen_comm sP (fun k => φ k.1)
    (fun a b hab => Fin.ext (hinj a.1 b.1 a.2 b.2 hab)) hactP hmove' hle hge hcen hCle
  exact ⟨⟨sP, sP_app, hle, f, finj,
    fun h => mem_centralizer_singleton_iff.2 (fcomm h).eq, fdisj,
    fun k hk => fgen k (mem_centralizer_singleton_iff.1 hk), fhf⟩⟩

/-- The link (chosen). -/
noncomputable def p7Link : P7Link := Classical.choice p7_link

/-- letter `l` (`< 5`: the generator `s l`, `5 ≤ l < 10`: the inverse of `s (l - 5)`) as an element of `⟨s⟩` -/
noncomputable def pl (D : P7Link) (l : ℕ) : GpS D.s :=
  if h : l < 5 then ⟨D.s ⟨l, h⟩, Subgroup.subset_closure ⟨_, rfl⟩⟩
  else (⟨D.s ⟨(l - 5) % 5, Nat.mod_lt _ (by norm_num)⟩, Subgroup.subset_closure ⟨_, rfl⟩⟩ : GpS D.s)⁻¹

/-- the product of the letters of a word, in `⟨s⟩` -/
noncomputable def pword (D : P7Link) (w : List ℕ) : GpS D.s := (w.map (pl D)).prod

/-- the image of a letter under `f` is the corresponding letter `gl` of `B` -/
theorem f_pl (D : P7Link) (l : ℕ) : D.f (pl D l) = gl l := by
  unfold pl gl
  split_ifs with h
  · exact D.hf ⟨l, h⟩
  · rw [map_inv, D.hf]

theorem f_pword (D : P7Link) (w : List ℕ) : D.f (pword D w) = gword w := by
  unfold pword gword
  rw [map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro l _
  exact f_pl D l

/-- the point reached from `k` by the letters of `w` (the last letter acts first) -/
def evalLt : List ℕ → ℕ → ℕ
  | [], k => k
  | l :: w, k => LtN l (evalLt w k)

theorem LtN_lt (l : ℕ) (hl : l < 10) (x : ℕ) (hx : x < 80640) : LtN l x < 80640 := by
  by_cases h : l < 5
  · exact (letter_facts ⟨l, h⟩ x hx).2.1
  · have := (letter_facts ⟨l - 5, by omega⟩ x hx).1
    simpa [show l - 5 + 5 = l by omega] using this

theorem app_pl (D : P7Link) (l : ℕ) (hl : l < 10) (x : ℕ) (hx : x < 80640) :
    app (pl D l : P 80640) x = LtN l x := by
  unfold pl
  split_ifs with h
  · exact D.hs ⟨l, h⟩ x hx
  · have hm : (l - 5) % 5 = l - 5 := Nat.mod_eq_of_lt (by omega)
    have hf := letter_facts ⟨(l - 5) % 5, Nat.mod_lt _ (by norm_num)⟩ x hx
    simp only [hm, show l - 5 + 5 = l by omega] at hf
    have key : app (D.s ⟨(l - 5) % 5, Nat.mod_lt _ (by norm_num)⟩) (LtN l x) = x := by
      rw [D.hs _ _ hf.1]
      simpa [hm] using hf.2.2.2
    rw [Subgroup.coe_inv]
    conv_lhs => rw [← key]
    exact app_inv_app _ _

theorem app_pword (D : P7Link) (w : List ℕ) (hw : ∀ l ∈ w, l < 10) (k : ℕ) (hk : k < 80640) :
    app (pword D w : P 80640) k = evalLt w k ∧ evalLt w k < 80640 := by
  induction w with
  | nil => simp [pword, evalLt, app_one, hk]
  | cons l w ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun l' hl' => hw l' (List.mem_cons_of_mem _ hl'))
    have hl := hw l (List.mem_cons_self ..)
    have e : (pword D (l :: w) : P 80640) = (pl D l : P 80640) * (pword D w : P 80640) := rfl
    rw [e, app_mul, ih1, app_pl D l hl _ ih2]
    exact ⟨rfl, LtN_lt l hl _ ih2⟩

/-- A class representative `r j` of the regular action is the word `w` as soon as `w` reaches `WPTS j`. -/
theorem r_eq_pword (D : P7Link) (r : Fin 12 → GpS D.s)
    (hr : ∀ j, app (r j : P 80640) 0 = WPTS.getD j 0) (j : Fin 12) (w : List ℕ)
    (hw : ∀ l ∈ w, l < 10) (hev : evalLt w 0 = WPTS.getD j 0) : r j = pword D w := by
  have h1 := (app_pword D w hw 0 (by norm_num)).1
  have hg : ((r j : P 80640)⁻¹ * (pword D w : P 80640)) = 1 := by
    apply semiregular chk_all D.hs
    · exact mul_mem (inv_mem (r j).2) (pword D w).2
    · rw [app_mul, h1, hev, ← hr j, app_inv_app]
  exact Subtype.ext (inv_mul_eq_one.1 hg)

theorem vac_of_word (D : P7Link) (r : Fin 12 → GpS D.s)
    (hr : ∀ j, app (r j : P 80640) 0 = WPTS.getD j 0) (j : Fin 12) (w : List ℕ)
    (hw : ∀ l ∈ w, l < 10) (hev : evalLt w 0 = WPTS.getD j 0)
    (hv : BabyInv 1 (gword w ^ (orderOf (gword w) / 2))) :
    BabyInv 1 (D.f (r j) ^ (orderOf (D.f (r j)) / 2)) := by
  rw [r_eq_pword D r hr j w hw hev, f_pword]
  exact hv

/-- Classes `j ∈ {3,5,6,7,8,10,11}` of the 2-element representatives: the involution power of `f (r j)`
has `rank (· - 1) = 2048`, i.e. is `2B = BabyInv 1`, so `Wit` is vacuous.  -/
theorem p7_wit_vac (D : P7Link) (r : Fin 12 → GpS D.s)
    (hr : ∀ j, app (r j : P 80640) 0 = WPTS.getD j 0) (j : Fin 12)
    (hj : j.1 = 3 ∨ j.1 = 5 ∨ j.1 = 6 ∨ j.1 = 7 ∨ j.1 = 8 ∨ j.1 = 10 ∨ j.1 = 11) :
    BabyInv 1 (D.f (r j) ^ (orderOf (D.f (r j)) / 2)) := by
  rcases hj with h | h | h | h | h | h | h
  · obtain rfl : j = ⟨3, by norm_num⟩ := Fin.ext h
    exact vac_of_word D r hr _ _ (by decide) (by decide +kernel) vac_word3
  · obtain rfl : j = ⟨5, by norm_num⟩ := Fin.ext h
    exact vac_of_word D r hr _ _ (by decide) (by decide +kernel) vac_word5
  · obtain rfl : j = ⟨6, by norm_num⟩ := Fin.ext h
    exact vac_of_word D r hr _ _ (by decide) (by decide +kernel) vac_word6
  · obtain rfl : j = ⟨7, by norm_num⟩ := Fin.ext h
    exact vac_of_word D r hr _ _ (by decide) (by decide +kernel) vac_word7
  · obtain rfl : j = ⟨8, by norm_num⟩ := Fin.ext h
    exact vac_of_word D r hr _ _ (by decide) (by decide +kernel) vac_word8
  · obtain rfl : j = ⟨10, by norm_num⟩ := Fin.ext h
    exact vac_of_word D r hr _ _ (by decide) (by decide +kernel) vac_word10
  · obtain rfl : j = ⟨11, by norm_num⟩ := Fin.ext h
    exact vac_of_word D r hr _ _ (by decide) (by decide +kernel) vac_word11

/-- The substantive classes `j ∈ {0,1,2,4,9}` (`f (r j)` of order `2,2,2,2,4` with involution power
in `2A,2A,2C,2D,2D`): `xSeven ^ a * f (r j)` (order `14` or `28`) is a commutator. -/
theorem p7_wit_main (D : P7Link) (r : Fin 12 → GpS D.s)
    (hr : ∀ j, app (r j : P 80640) 0 = WPTS.getD j 0) (j : Fin 12)
    (hj : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 4 ∨ j.1 = 9) (a : ℕ) (ha : ¬ 7 ∣ a) :
    xSeven ^ a * D.f (r j) ∈ commutatorSet NativeSporadic.B := by
  have hx7 : xSeven ^ 7 = 1 := bSevenElem_parts.x_pow
  have hxa : xSeven ^ a = xSeven ^ (a % 7) := by
    conv_lhs => rw [← Nat.div_add_mod a 7, pow_add, pow_mul, hx7, one_pow, one_mul]
  have ha0 : 0 < a % 7 := Nat.pos_of_ne_zero (fun h => ha (Nat.dvd_of_mod_eq_zero h))
  have ha7 : a % 7 < 7 := Nat.mod_lt _ (by norm_num)
  rw [hxa]
  rcases hj with h | h | h | h | h
  · obtain rfl : j = ⟨0, by norm_num⟩ := Fin.ext h
    rw [r_eq_pword D r hr _ wordR0 (by decide) (by decide +kernel), f_pword]
    exact wit_j0 _ ha0 ha7
  · obtain rfl : j = ⟨1, by norm_num⟩ := Fin.ext h
    rw [r_eq_pword D r hr _ wordR1 (by decide) (by decide +kernel), f_pword]
    exact wit_j1 _ ha0 ha7
  · obtain rfl : j = ⟨2, by norm_num⟩ := Fin.ext h
    rw [r_eq_pword D r hr _ wordR2 (by decide) (by decide +kernel), f_pword]
    exact wit_j2 _ ha0 ha7
  · obtain rfl : j = ⟨4, by norm_num⟩ := Fin.ext h
    rw [r_eq_pword D r hr _ wordR4 (by decide) (by decide +kernel), f_pword]
    exact wit_j4 _ ha0 ha7
  · obtain rfl : j = ⟨9, by norm_num⟩ := Fin.ext h
    rw [r_eq_pword D r hr _ wordR9 (by decide) (by decide +kernel), f_pword]
    exact wit_j9 _ ha0 ha7

/-- D4 witnesses for any link (task; sorried sub-lemmas `p7_wit_vac`, `p7_wit_main`). -/
theorem P7Link.wit (D : P7Link) : D.Wit := by
  intro r hr j a ha _ _ hB
  by_cases hj : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 4 ∨ j.1 = 9
  · exact p7_wit_main D r hr j hj a ha
  · exact absurd (p7_wit_vac D r hr j (by omega)) hB

/-- D4 witnesses for the link `p7Link`. -/
theorem p7_wit : p7Link.Wit := p7Link.wit

/-- Existence of the link together with the witnesses. -/
theorem p7_data : ∃ D : P7Link, D.Wit := ⟨p7Link, p7_wit⟩

theorem conj_mem_commutatorSet {G : Type*} [Group G] (c z : G) (hz : z ∈ commutatorSet G) :
    c * z * c⁻¹ ∈ commutatorSet G := by
  obtain ⟨u, v, rfl⟩ := hz
  exact ⟨c * u * c⁻¹, c * v * c⁻¹, by simp [commutatorElement_def, mul_assoc]⟩

/-- Abstract form of the D4 reduction. -/
theorem d4_abstract {G H ι : Type*} [Group G] [Group H] (x : G) (hx7 : x ^ 7 = 1) (hx1 : x ≠ 1)
    (f : H →* G) (inj : Function.Injective f) (cent : ∀ h, Commute (f h) x)
    (disj : ∀ h, f h ∈ zpowers x → h = 1) (gen : ∀ k, Commute k x → ∃ (b : ℕ) (h : H), k = x ^ b * f h)
    (Q : G → Prop) (hQ : ∀ u v, Q u → IsConj u v → Q v) (r : ι → H)
    (cover : ∀ h : H, h ≠ 1 → (∃ n, orderOf h = 2 ^ n) → ∃ j, ∃ y : H, y * h * y⁻¹ = r j)
    (wit : ∀ (j : ι) (a : ℕ), ¬ 7 ∣ a → orderOf (f (r j)) ≠ 1 → (∃ n, orderOf (f (r j)) = 2 ^ n) →
      ¬ Q (f (r j) ^ (orderOf (f (r j)) / 2)) → x ^ a * f (r j) ∈ commutatorSet G)
    (a : ℕ) (ha : ¬ 7 ∣ a) (k : G) (hk : Commute k x) (hk1 : orderOf k ≠ 1)
    (hn2 : ∃ n, orderOf k = 2 ^ n) (hB : ¬ Q (k ^ (orderOf k / 2))) :
    x ^ a * k ∈ commutatorSet G := by
  obtain ⟨n, hn⟩ := hn2
  obtain ⟨b, h, rfl⟩ := gen k hk
  have hc : Commute (x ^ b) (f h) := (cent h).symm.pow_left b
  have hx : orderOf x = 7 := orderOf_eq_prime hx7 hx1
  have hk2 : (x ^ b * f h) ^ (2 ^ n) = 1 := by rw [← hn]; exact pow_orderOf_eq_one _
  rw [hc.mul_pow] at hk2
  have hmem : f (h ^ (2 ^ n)) ∈ zpowers x := by
    have e : f (h ^ (2 ^ n)) = ((x ^ b) ^ (2 ^ n))⁻¹ := by
      rw [map_pow]; exact eq_inv_of_mul_eq_one_right hk2
    rw [e]
    exact inv_mem (pow_mem (pow_mem (mem_zpowers x) _) _)
  have hh : h ^ (2 ^ n) = 1 := disj _ hmem
  have hxb : (x ^ b) ^ (2 ^ n) = 1 := by
    have : f h ^ (2 ^ n) = 1 := by rw [← map_pow, hh, map_one]
    rw [this, mul_one] at hk2; exact hk2
  have h7b : 7 ∣ b := by
    rw [← pow_mul] at hxb
    have := orderOf_dvd_of_pow_eq_one hxb
    rw [hx] at this
    rcases (Nat.Prime.dvd_mul (by norm_num)).1 this with h | h
    · exact h
    · exact absurd (Nat.Prime.dvd_of_dvd_pow (by norm_num) h) (by norm_num)
  obtain ⟨b', rfl⟩ := h7b
  have hxb1 : x ^ (7 * b') = 1 := by rw [pow_mul, hx7, one_pow]
  rw [hxb1, one_mul] at hk1 hn hB ⊢
  have hord : orderOf h = 2 ^ n := by
    rw [← hn]; exact (orderOf_injective f inj h).symm
  have hh1 : h ≠ 1 := by
    rintro rfl; simp at hk1
  obtain ⟨j, y, hyh⟩ := cover h hh1 ⟨n, hord⟩
  have hfr : f (r j) = f y * f h * (f y)⁻¹ := by rw [← hyh]; simp
  have hord2 : orderOf (f (r j)) = orderOf (f h) := by
    rw [hfr]
    exact (orderOf_injective (MulAut.conj (f y)).toMonoidHom (MulAut.conj (f y)).injective _)
  have hpow : f (r j) ^ (orderOf (f (r j)) / 2) =
      f y * (f h ^ (orderOf (f h) / 2)) * (f y)⁻¹ := by
    rw [hord2, hfr, conj_pow]
  have hW' := wit j a ha (by rw [hord2]; exact hk1) (by rw [hord2]; exact ⟨n, hn⟩)
    (fun hb => hB (by
      rw [hpow] at hb
      exact hQ _ _ hb (isConj_iff.2 ⟨(f y)⁻¹, by simp [mul_assoc]⟩)))
  have := conj_mem_commutatorSet (f y)⁻¹ _ hW'
  have e : (f y)⁻¹ * (x ^ a * f (r j)) * (f y)⁻¹⁻¹ = x ^ a * f h := by
    rw [hfr]
    have : (f y)⁻¹ * x ^ a = x ^ a * (f y)⁻¹ := (((cent y).pow_right a).inv_left).symm.eq.symm
    simp only [inv_inv, ← mul_assoc]
    rw [this]; group
  rwa [e] at this

set_option maxRecDepth 100000 in
theorem H_P7D4_of_data (D : P7Link) (hW : D.Wit) : P7.H_P7D4 xSeven := by
  obtain ⟨r, hr0, hr1, hcov⟩ := p7K_two_cover_final D.hs D.hle
  let r' : Fin 12 → GpS D.s := fun j => ⟨r j, hr0 j⟩
  intro a ha k hk hk1 hn2 hB
  refine d4_abstract xSeven bSevenElem_parts.x_pow bSevenElem_parts.x_ne D.f D.inj
    (fun h => mem_centralizer_singleton_iff.mp (D.cent h))
    D.disj (fun k hk => D.gen k (mem_centralizer_singleton_iff.mpr hk)) (BabyInv 1) (fun u v hu hc => hu.of_isConj hc) r' ?_ ?_ a ha k
    (mem_centralizer_singleton_iff.mp hk) hk1 hn2 hB
  · intro h hh1 ⟨n, hn⟩
    obtain ⟨j, y, hy, hyg⟩ := hcov (h : P 80640) h.2 (by simpa using hh1)
      ⟨n, by rw [Subgroup.orderOf_coe]; exact hn⟩
    exact ⟨j, ⟨y, hy⟩, Subtype.ext hyg⟩
  · intro j a ha h1 h2 h3
    exact hW r' (fun j => hr1 j) j a ha h1 h2 h3

end CFSG.LeanEval.Ore.P7K
