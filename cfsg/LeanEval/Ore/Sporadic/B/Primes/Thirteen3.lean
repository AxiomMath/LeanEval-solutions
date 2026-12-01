module

public import LeanEval.Ore.Sporadic.Fi22b.Classes
public import LeanEval.Ore.Sporadic.Fi22b.OuterCent
public import LeanEval.Ore.Sporadic.BD.P3A.Card
public import LeanEval.Ore.Sporadic.BD.P3A.Psi
public import LeanEval.Ore.Sporadic.B.Primes.Not47Three
public import LeanEval.Ore.Sporadic.BD.B3BInput

/-!
# `Fi22:2`: centralisers of elements of order 13 have order 13 or 26

From the class partition of `Fi22` (65 classes, `Fi22b.Classes`): the class sum is exactly `|Fi22|`,
hence the centraliser orders are determined, and the only classes with `13 ∣ |C|` have `|C| = 13`.
-/

public section

namespace CFSG.LeanEval.Ore

open Subgroup

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- Class cover with the class-sum inequality forces `|C(r i)| · ⌊|G| / c i⌋ = |G|`. -/
theorem card_centralizer_mul_div_of_class_cover {G : Type*} [Group G] [Finite G] {k : ℕ}
    (r : Fin k → G) (c : Fin k → ℕ)
    (hcent : ∀ i, Nat.card (Subgroup.centralizer {r i}) ≤ c i)
    (hne : ∀ i j, i ≠ j → ¬ IsConj (r i) (r j))
    (hsum : Nat.card G ≤ ∑ i, Nat.card G / c i) (i : Fin k) :
    Nat.card (Subgroup.centralizer {r i}) * (Nat.card G / c i) = Nat.card G := by
  classical
  haveI := Fintype.ofFinite G
  set S : Fin k → Finset G := fun i => Finset.univ.filter (fun x => IsConj (r i) x) with hS
  have h1 : ∀ i, Nat.card {x : G // IsConj (r i) x} = (S i).card := by
    intro i
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcard : ∀ i, Nat.card G / c i ≤ (S i).card := by
    intro i
    apply Nat.div_le_of_le_mul
    have h := card_conj_class_mul (r i)
    rw [h1 i] at h
    calc Nat.card G = (S i).card * Nat.card (Subgroup.centralizer {r i}) := h.symm
      _ ≤ (S i).card * c i := Nat.mul_le_mul_left _ (hcent i)
      _ = c i * (S i).card := mul_comm _ _
  have hdisj : (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint S := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
    exact hne i j hij (hxi.trans hxj.symm)
  have hU : (Finset.univ.biUnion S).card = ∑ i, (S i).card := Finset.card_biUnion hdisj
  have hle : ∑ i, (S i).card ≤ Nat.card G := by
    rw [← hU, Nat.card_eq_fintype_card]; exact Finset.card_le_univ _
  have hsumeq : ∑ i, Nat.card G / c i = ∑ i, (S i).card :=
    le_antisymm (Finset.sum_le_sum fun i _ => hcard i) (hle.trans hsum)
  have := (Finset.sum_eq_sum_iff_of_le (fun i _ => hcard i)).1 hsumeq i (Finset.mem_univ _)
  have h := card_conj_class_mul (r i)
  rw [h1 i, ← this] at h
  rw [mul_comm]; exact h

/-- Conjugate elements have centralisers of equal order (primed copy). -/
theorem natCard_centralizer_eq_of_isConj' {G : Type*} [Group G] [Finite G] {x y : G}
    (h : IsConj x y) :
    Nat.card (Subgroup.centralizer ({x} : Set G)) = Nat.card (Subgroup.centralizer ({y} : Set G)) := by
  have h1 := card_conj_class_mul x
  have h2 := card_conj_class_mul y
  have e : Nat.card {g : G // IsConj x g} = Nat.card {g : G // IsConj y g} := by
    exact Nat.card_congr (Equiv.subtypeEquivRight fun g => ⟨fun hg => h.symm.trans hg, fun hg => h.trans hg⟩)
  rw [← h2, e] at h1
  haveI : Nonempty {g : G // IsConj y g} := ⟨⟨y, IsConj.refl y⟩⟩
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h1

namespace Fi22S13

open CFSG.Monster.B.Fischer CFSG.LeanEval.Ore.Fi22S CFSG.LeanEval.Ore.Fi22

/-- Arithmetic check on the class-centraliser table of `Fi22`. -/
theorem div_arith : ∀ i : Fin 65, 13 ∣ 64561751654400 / (64561751654400 / clsCent.getD i 0) →
    64561751654400 / (64561751654400 / clsCent.getD i 0) = 13 ∨
      64561751654400 / (64561751654400 / clsCent.getD i 0) = 64561751654400 := by
  decide +kernel

/-- An element of order 13 in the simple group `fi22P` is not central, i.e. its centraliser is proper. -/
theorem no_central13 (y : fi22P) (hy : orderOf y = 13)
    (h : Nat.card (centralizer ({y} : Set fi22P)) = Nat.card fi22P) : False := by
  haveI := isSimpleGroup_fi22P
  have htop : centralizer ({y} : Set fi22P) = ⊤ := Subgroup.card_eq_iff_eq_top _ |>.1 h
  have hc : ∀ g : fi22P, g * y = y * g := fun g => by
    have : g ∈ centralizer ({y} : Set fi22P) := htop ▸ Subgroup.mem_top g
    exact mem_centralizer_singleton_iff.1 this
  haveI : (Subgroup.zpowers y).Normal := ⟨fun n hn g => by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
    have : g * y ^ k * g⁻¹ = y ^ k := by
      rw [mul_inv_eq_iff_eq_mul]
      exact (Commute.zpow_right (Commute.symm (hc g).symm) k).eq
    rw [this]; exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers y) k⟩
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.zpowers y) with h1 | h1
  · rw [Subgroup.zpowers_eq_bot] at h1
    rw [h1, orderOf_one] at hy; omega
  · have := Nat.card_zpowers y
    rw [h1, Subgroup.card_top, hy, card_fi22P] at this
    omega

/-- In `fi22P` the centraliser of an element of order 13 has order prime to 3. -/
theorem fi22P_cent_13 (y : fi22P) (hy : orderOf y = 13) :
    Nat.card (centralizer ({y} : Set fi22P)) = 13 := by
  haveI : Finite fi22P := inferInstance
  obtain ⟨i, hi⟩ := exists_isConj_of_class_cover rep (fun i => clsCent.getD i 0) cent_pos cent_le
    not_isConj (by
      rw [card_fi22P]
      have := sum_cover
      norm_num at this ⊢
      exact this) y
  have hmul := card_centralizer_mul_div_of_class_cover rep (fun i => clsCent.getD i 0) cent_le
    not_isConj (by
      rw [card_fi22P]
      have := sum_cover
      norm_num at this ⊢
      exact this) i
  rw [card_fi22P] at hmul
  have hq : 64561751654400 / clsCent.getD i 0 ≠ 0 := by
    intro h0; rw [h0] at hmul; omega
  have hn : Nat.card (centralizer ({rep i} : Set fi22P)) =
      64561751654400 / (64561751654400 / clsCent.getD i 0) :=
    Nat.eq_div_of_mul_eq_left hq hmul
  have hc : Nat.card (centralizer ({y} : Set fi22P)) = Nat.card (centralizer ({rep i} : Set fi22P)) :=
    (natCard_centralizer_eq_of_isConj' hi).symm
  have h13 : 13 ∣ Nat.card (centralizer ({y} : Set fi22P)) := by
    have := Subgroup.orderOf_dvd_natCard (centralizer ({y} : Set fi22P))
      (mem_centralizer_singleton_iff.2 (rfl : y * y = y * y))
    rwa [hy] at this
  rw [hc, hn] at h13 ⊢
  rcases div_arith i h13 with h | h
  · exact h
  · exact (no_central13 y hy (by rw [hc, hn, h, card_fi22P])).elim

/-- Elements of order 13 of `Fi22:2` lie in `Fi22`. -/
theorem mem_fi22P_of_order_13 (y : ↥fi22R) (hy : orderOf y = 13) : y.1 ∈ fi22P := by
  haveI : (fi22P.subgroupOf fi22R).Normal := fi22R_semidirect.1
  have h2 : (QuotientGroup.mk y : ↥fi22R ⧸ fi22P.subgroupOf fi22R) ^ 2 = 1 := by
    have := pow_card_eq_one' (G := ↥fi22R ⧸ fi22P.subgroupOf fi22R) (x := QuotientGroup.mk y)
    rwa [card_quot_fi22R] at this
  have h13 : (QuotientGroup.mk y : ↥fi22R ⧸ fi22P.subgroupOf fi22R) ^ 13 = 1 := by
    rw [← QuotientGroup.mk_pow, ← hy, pow_orderOf_eq_one]; rfl
  have h1 : (QuotientGroup.mk y : ↥fi22R ⧸ fi22P.subgroupOf fi22R) = 1 := by
    have : (QuotientGroup.mk y : ↥fi22R ⧸ fi22P.subgroupOf fi22R) ^ 13 =
        QuotientGroup.mk y := by
      rw [show 13 = 2 * 6 + 1 by rfl, pow_succ, pow_mul, h2, one_pow, one_mul]
    rw [← this, h13]
  exact Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq_one_iff y).1 h1)

/-- In `Fi22:2` the centraliser of an element of order 13 has order prime to 3. -/
theorem fi22R_cent_13 (y : ↥fi22R) (hy : orderOf y = 13) :
    ¬ 3 ∣ Nat.card (centralizer ({y} : Set ↥fi22R)) := by
  have hm := mem_fi22P_of_order_13 y hy
  set y' : fi22P := ⟨y.1, hm⟩ with hy'
  have ho : orderOf y' = 13 := by
    rw [← hy, ← Subgroup.orderOf_coe y, ← Subgroup.orderOf_coe y']
  have hle := cent_le_fi22R y (B := 13) (by
    have := fi22P_cent_13 y' ho
    rw [← this]
    refine le_of_eq (Nat.card_congr (Equiv.subtypeEquivRight fun h => ?_))
    rw [mem_centralizer_singleton_iff]
    simp only [Subtype.ext_iff, Subgroup.coe_mul]
    exact Iff.rfl)
  have h13 : 13 ∣ Nat.card (centralizer ({y} : Set ↥fi22R)) := by
    have := Subgroup.orderOf_dvd_natCard (centralizer ({y} : Set ↥fi22R))
      (mem_centralizer_singleton_iff.2 (rfl : y * y = y * y))
    rwa [hy] at this
  have hpos : 0 < Nat.card (centralizer ({y} : Set ↥fi22R)) := Nat.card_pos
  generalize Nat.card (centralizer ({y} : Set ↥fi22R)) = n at hle h13 hpos ⊢
  omega

end Fi22S13

/-- Centraliser orders are preserved by a group isomorphism. -/
theorem natCard_centralizer_mulEquiv' {G H : Type*} [Group G] [Group H] (e : G ≃* H) (a : G) :
    Nat.card (centralizer ({e a} : Set H)) = Nat.card (centralizer ({a} : Set G)) := by
  refine Nat.card_congr (Equiv.symm (Equiv.subtypeEquiv e.toEquiv fun y => ?_))
  rw [mem_centralizer_singleton_iff, mem_centralizer_singleton_iff]
  change y * a = a * y ↔ e y * e a = e a * e y
  rw [← map_mul, ← map_mul]
  exact ⟨fun h => by rw [h], fun h => e.injective h⟩

end CFSG.LeanEval.Ore

namespace CFSG.HardMathSupport.Dickson.I271

open Subgroup CFSG.Monster.B CFSG.Monster.B.TwoA CFSG.Monster.B.TwoA.Amalgam CFSG.Blueprint
  CFSG.Monster.GMS CFSG.Monster.Existence CFSG.Monster.B.Fischer

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000 in
/-- In the `3A` centraliser `C(s) = ⟨s⟩ × Q`, `Q ≃* Fi22:2`: for `z` of order 13 commuting with `s`,
`|C(s) ∩ C(z)| = 3 · |C_{Fi22:2}(y)|` with `y` of order 13, and the latter is prime to 3. -/
theorem shat_cent_s_z {v w : CVert} (hw : w ∈ sphereThree v) (z : Shat) (hz : orderOf z = 13)
    (hzs : z * (clabelS v * clabelS w) = (clabelS v * clabelS w) * z) :
    ∃ n, ¬ 3 ∣ n ∧ Nat.card ↥(centralizer ({clabelS v * clabelS w} : Set Shat) ⊓
      centralizer ({z} : Set Shat)) = 3 * n := by
  obtain ⟨hs, hv, hQ, hdec⟩ := tabBThree_decomp hw
  set s := clabelS v * clabelS w with hsdef
  set Q := vStab v ⊓ vStab w with hQdef
  have hs3 : s ^ 3 = 1 := by rw [← hs]; exact pow_orderOf_eq_one s
  have hsn : s ∉ Q := by
    intro hm
    have hc := ((hQ _ hm).1).eq
    have hv' : clabelS v * s * (clabelS v)⁻¹ = s⁻¹ := hv
    have h3 : s = s⁻¹ := by
      have : s * clabelS v = clabelS v * s := hc
      rw [← hv', ← this]; group
    have h2 : s ^ 2 = 1 := by
      rw [pow_two]; nth_rewrite 2 [h3]; exact mul_inv_cancel _
    have := orderOf_dvd_of_pow_eq_one h2
    rw [hs] at this; omega
  have hzC : z ∈ centralizer ({s} : Set Shat) := mem_centralizer_singleton_iff.2 hzs
  have hzQ : z ∈ Q := by
    obtain ⟨k, q, hqQ, hzk⟩ := hdec z hzC
    have hcom : Commute (s ^ k) q := ((hQ q hqQ).2).symm.pow_left k
    have h3 : z ^ 3 = q ^ 3 := by
      rw [hzk, hcom.mul_pow, ← pow_mul, mul_comm, pow_mul, hs3, one_pow, one_mul]
    have h13 : z ^ 13 = 1 := by rw [← hz]; exact pow_orderOf_eq_one z
    have h27 : z ^ 27 = z := by
      rw [show 27 = 13 * 2 + 1 from rfl, pow_succ, pow_mul, h13, one_pow, one_mul]
    have : z = (q ^ 3) ^ 9 := by
      calc z = z ^ 27 := h27.symm
        _ = (z ^ 3) ^ 9 := by rw [← pow_mul]
        _ = (q ^ 3) ^ 9 := by rw [h3]
    rw [this]; exact Subgroup.pow_mem _ (Subgroup.pow_mem _ hqQ 3) 9
  obtain ⟨Ψ, -⟩ := exists_Psi hw
  let zQ : ↥Q := ⟨z, hzQ⟩
  have hy : orderOf (Ψ zQ) = 13 := by
    rw [MulEquiv.orderOf_eq, ← Subgroup.orderOf_coe zQ]; exact hz
  refine ⟨Nat.card (centralizer ({Ψ zQ} : Set ↥fi22R)), CFSG.LeanEval.Ore.Fi22S13.fi22R_cent_13 _ hy, ?_⟩
  -- the subgroup `G' = C(z)`, with `t = s`
  let G' : Subgroup Shat := centralizer ({z} : Set Shat)
  have hsG : s ∈ G' := mem_centralizer_singleton_iff.2 hzs.symm
  let t : ↥G' := ⟨s, hsG⟩
  have ht : orderOf t = 3 := by rw [← hs, ← Subgroup.orderOf_coe t]
  let E : Subgroup ↥G' := Q.comap G'.subtype
  have hQC : ∀ q ∈ E, t * q = q * t := by
    intro q hq
    exact Subtype.ext ((hQ q.1 hq).2).symm.eq
  have htn : t ∉ E := hsn
  have hdec' : ∀ g ∈ centralizer ({t} : Set ↥G'), ∃ k : ℕ, ∃ q ∈ E, g = t ^ k * q := by
    intro g hg
    have hg' : (g : Shat) ∈ centralizer ({s} : Set Shat) := by
      have := mem_centralizer_singleton_iff.1 hg
      exact mem_centralizer_singleton_iff.2 (congrArg Subtype.val this)
    obtain ⟨k, q, hqQ, hgk⟩ := hdec g hg'
    have hqz : q ∈ G' := by
      have hgz : (g : Shat) ∈ G' := g.2
      have hsk : s ^ k ∈ G' := Subgroup.pow_mem _ hsG k
      have : q = (s ^ k)⁻¹ * g := by rw [hgk]; group
      rw [this]; exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hsk) hgz
    refine ⟨k, ⟨q, hqz⟩, hqQ, Subtype.ext ?_⟩
    simpa using hgk
  have h3 := CFSG.LeanEval.Ore.P3A.card_centralizer_eq_three_mul ht E hQC htn hdec'
  have hD : Nat.card ↥(centralizer ({s} : Set Shat) ⊓ centralizer ({z} : Set Shat)) =
      Nat.card (centralizer ({t} : Set ↥G')) := by
    refine Nat.card_congr
      { toFun := fun g => ⟨⟨g.1, g.2.2⟩, ?_⟩
        invFun := fun h => ⟨h.1.1, ?_, h.1.2⟩
        left_inv := fun g => rfl
        right_inv := fun h => rfl }
    · have := mem_centralizer_singleton_iff.1 g.2.1
      exact mem_centralizer_singleton_iff.2 (Subtype.ext this)
    · have := mem_centralizer_singleton_iff.1 h.2
      exact mem_centralizer_singleton_iff.2 (congrArg Subtype.val this)
  have hE : Nat.card E = Nat.card (centralizer ({zQ} : Set ↥Q)) := by
    refine Nat.card_congr
      { toFun := fun e => ⟨⟨e.1.1, e.2⟩, ?_⟩
        invFun := fun c => ⟨⟨c.1.1, ?_⟩, c.1.2⟩
        left_inv := fun e => rfl
        right_inv := fun c => rfl }
    · have := mem_centralizer_singleton_iff.1 e.1.2
      exact mem_centralizer_singleton_iff.2 (Subtype.ext this)
    · have := mem_centralizer_singleton_iff.1 c.2
      exact mem_centralizer_singleton_iff.2 (congrArg Subtype.val this)
  rw [hD, h3, hE, CFSG.LeanEval.Ore.natCard_centralizer_mulEquiv' Ψ zQ]

end CFSG.HardMathSupport.Dickson.I271

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.NativeSporadic Subgroup CFSG.Monster.Existence CFSG.Monster.B.TwoA
  CFSG.Monster.B.TwoA.Amalgam

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- Orders of `C(a) ⊓ C(b)` are preserved by a group isomorphism. -/
theorem natCard_centralizer_inf_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) (a b : G) :
    Nat.card ↥(centralizer ({e a} : Set H) ⊓ centralizer ({e b} : Set H)) =
      Nat.card ↥(centralizer ({a} : Set G) ⊓ centralizer ({b} : Set G)) := by
  refine Nat.card_congr (Equiv.symm (Equiv.subtypeEquiv e.toEquiv fun y => ?_))
  simp only [Subgroup.mem_inf, mem_centralizer_singleton_iff]
  change (y * a = a * y ∧ y * b = b * y) ↔ (e y * e a = e a * e y ∧ e y * e b = e b * e y)
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact and_congr ⟨fun h => by rw [h], fun h => e.injective h⟩
    ⟨fun h => by rw [h], fun h => e.injective h⟩

set_option maxHeartbeats 400000 in
set_option maxRecDepth 100000 in
/-- `9 ∤ |C(u) ∩ C(z)|` for `u` of order 3 and `z` of order 13 commuting with `u` in `B`. -/
theorem B_three_thirteen_inf (u z : B) (hu : orderOf u = 3) (hz : orderOf z = 13)
    (huz : u * z = z * u) :
    ¬ 3 ^ 2 ∣ Nat.card ↥(centralizer ({u} : Set B) ⊓ centralizer ({z} : Set B)) := by
  intro h9
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  by_cases hA : BD.B3B.InvA' u
  · obtain ⟨d, hd, hinv⟩ := hA
    obtain ⟨v, w, hw, hvw⟩ := CFSG.HardMathSupport.Dickson.I271.tabBThree_typeThree_of_inverted hu hd hinv
    have hz' : orderOf (babyToShat z) = 13 := by
      rw [← hz]; with_reducible_and_instances exact MulEquiv.orderOf_eq babyToShat z
    have hc : babyToShat z * (CFSG.Monster.B.TwoA.Amalgam.clabelS v * CFSG.Monster.B.TwoA.Amalgam.clabelS w) =
        (CFSG.Monster.B.TwoA.Amalgam.clabelS v * CFSG.Monster.B.TwoA.Amalgam.clabelS w) * babyToShat z := by
      rw [← hvw, ← map_mul, ← map_mul, huz.symm]
    obtain ⟨n, hn3, hn⟩ := CFSG.HardMathSupport.Dickson.I271.shat_cent_s_z hw _ hz' hc
    rw [← hvw] at hn
    have key : Nat.card ↥(centralizer ({babyToShat u} : Set Shat) ⊓
        centralizer ({babyToShat z} : Set Shat)) =
        Nat.card ↥(centralizer ({u} : Set B) ⊓ centralizer ({z} : Set B)) := by
      with_reducible_and_instances exact natCard_centralizer_inf_mulEquiv babyToShat u z
    have := key
    rw [hn] at this
    rw [← this] at h9
    omega
  · obtain ⟨tB, htB, hcard⟩ := BD.B3B.B3B_hcard
    have hconj := BD.B3B.hlink_B tB htB hcard u hu hA
    have hC : Nat.card (centralizer ({u} : Set B)) = 65303470080 := by
      obtain ⟨c, hc⟩ := isConj_iff.1 hconj
      have h := CFSG.HardMathSupport.Timmesfeld.SporadicBalance.natCard_centralizer_mulEquiv
        (MulAut.conj c) tB
      rw [← hcard]
      simpa [MulAut.conj_apply, hc] using h
    have hzC : z ∈ centralizer ({u} : Set B) := mem_centralizer_singleton_iff.2 huz.symm
    have := Subgroup.orderOf_dvd_natCard _ hzC
    rw [hz, hC] at this
    omega

/-- Generic: if no order-3 `u` commuting with order-13 `z` has `9 ∣ |C(u) ∩ C(z)|`, then
`9 ∤ |C(z)|`. -/
theorem three_sq_not_dvd_cent {G : Type*} [Group G] [Finite G] (z : G) (hz : orderOf z = 13)
    (H : ∀ u : G, orderOf u = 3 → u * z = z * u →
      ¬ 3 ^ 2 ∣ Nat.card ↥(centralizer ({u} : Set G) ⊓ centralizer ({z} : Set G))) :
    ¬ 3 ^ 2 ∣ Nat.card (centralizer ({z} : Set G)) := by
  intro h
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime (G := centralizer ({z} : Set G)) 3 h
  haveI := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hK
  have h3K : 3 ∣ Nat.card K := by rw [hK]; exact dvd_pow_self 3 (by norm_num)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := K) 3 h3K
  set c : centralizer ({z} : Set G) := x.1 with hcdef
  have hu : orderOf (c : G) = 3 := by
    rw [Subgroup.orderOf_coe c, hcdef, Subgroup.orderOf_coe x, hx]
  have huz : (c : G) * z = z * (c : G) := by
    have := mem_centralizer_singleton_iff.1 c.2
    exact this
  set K' : Subgroup G := K.map (centralizer ({z} : Set G)).subtype with hK'
  have hK'card : Nat.card K' = 3 ^ 2 := by
    rw [hK', Subgroup.card_map_of_injective (Subgroup.subtype_injective _), hK]
  have hle : K' ≤ centralizer ({(c : G)} : Set G) ⊓ centralizer ({z} : Set G) := by
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨?_, k.2⟩
    show (k : G) ∈ centralizer ({(c : G)} : Set G)
    rw [mem_centralizer_singleton_iff]
    have hcomm : (⟨k, hk⟩ : K) * x = x * ⟨k, hk⟩ := by
      exact IsMulCommutative.is_comm.comm _ _
    have := congrArg (fun a : K => ((a : centralizer ({z} : Set G)) : G)) hcomm
    simpa using this
  have hd := Subgroup.card_dvd_of_le hle
  rw [hK'card] at hd
  exact H c hu huz hd

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`3^2 ∤ |C_B(z)|` for `z` of order 13** (true value `|C| = 312 = 2^3·3·13`). -/
theorem B13_three_part (z : B) (hz : orderOf z = 13) :
    ¬ 3 ^ 2 ∣ Nat.card (centralizer ({z} : Set B)) := by
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  exact three_sq_not_dvd_cent z hz fun u hu huz => B_three_thirteen_inf u z hu hz huz

/-- The form used by `Chain.part13` (`qa = (3, 3)`). -/
theorem B13_three_part_four (z : B) (hz : orderOf z = 13) :
    ¬ 3 ^ (3 + 1) ∣ Nat.card (centralizer ({z} : Set B)) := fun h =>
  B13_three_part z hz ((pow_dvd_pow 3 (by norm_num)).trans h)

end CFSG.LeanEval.Ore
