module

public import LeanEval.Ore.Sporadic.MLoc.CgCommon
public import LeanEval.Ore.Sporadic.MLoc.BigPairGrp
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThreeBWit

/-!
# `C_M(y_p)` contains no element of prime order `q ≥ 7` for `p ∈ {31, 47}`

`y` of order `p ∈ {31,47}` in the Monster `Gmat`.  Its centraliser `K` has a unique class of involutions (2A: a 2B
involution would put `p` into `|Hmat|`), `C_K(t) = C(t) ⊓ C(y)` has order `2p` (B-level input), so the Sylow
2-subgroup of `K` has order 2.  `inverting_involution` (Burnside + Frattini) then gives a conjugate `t'` of `t`
inverting a `q`-element `z'` of `K`, and `t' · (z' t' z'⁻¹) = z'⁻²` is a product of two 2A involutions of order `q ≥ 7`,
contradicting the 2A·2A order bound (`IsTwoAGraphData`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Tri CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Blueprint
open Subgroup CFSG.Open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

/-- the centraliser of a conjugate of `tGmat` meets `C(y)` in a group of order at most `2p` -/
theorem card_cent_inf_le_conj [Finite NativeSporadic.B] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hB : ∀ s : NativeSporadic.B, orderOf s = p →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ p)
    {y t' : Gmat} (hy : orderOf y = p) (ht' : IsConj tGmat t') (hc : y * t' = t' * y) :
    Nat.card ↥(Subgroup.centralizer ({t'} : Set Gmat) ⊓ Subgroup.centralizer ({y} : Set Gmat) :
      Subgroup Gmat) ≤ 2 * p := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  obtain ⟨w, hw⟩ := isConj_iff.1 ht'
  -- hw : w * tGmat * w⁻¹ = t'
  set Y : Gmat := w⁻¹ * y * w with hY
  have hYo : orderOf Y = p := by
    have := orderOf_injective (MulAut.conj w⁻¹).toMonoidHom (MulAut.conj w⁻¹).injective y
    simpa [MulAut.conj_apply, hY, hy] using this
  have hYt : Y * tGmat = tGmat * Y := by
    have h1 : y * (w * tGmat * w⁻¹) = (w * tGmat * w⁻¹) * y := by rw [hw]; exact hc
    calc Y * tGmat = w⁻¹ * (y * (w * tGmat * w⁻¹)) * w := by simp only [hY]; group
      _ = w⁻¹ * ((w * tGmat * w⁻¹) * y) * w := by rw [h1]
      _ = tGmat * Y := by simp only [hY]; group
  have hbound := card_cent_inf_le hp hp2 hB hYo hYt
  have hmap : (Subgroup.centralizer ({tGmat} : Set Gmat) ⊓ Subgroup.centralizer ({Y} : Set Gmat)).map
      (MulAut.conj w).toMonoidHom =
      Subgroup.centralizer ({t'} : Set Gmat) ⊓ Subgroup.centralizer ({y} : Set Gmat) := by
    ext x
    simp only [Subgroup.mem_map, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]
    constructor
    · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      constructor
      · rw [← hw]
        calc w * a * w⁻¹ * (w * tGmat * w⁻¹) = w * (a * tGmat) * w⁻¹ := by group
          _ = w * (tGmat * a) * w⁻¹ := by rw [ha1]
          _ = w * tGmat * w⁻¹ * (w * a * w⁻¹) := by group
      · calc w * a * w⁻¹ * y = w * (a * Y) * w⁻¹ := by simp only [hY]; group
          _ = w * (Y * a) * w⁻¹ := by rw [ha2]
          _ = y * (w * a * w⁻¹) := by simp only [hY]; group
    · rintro ⟨h1, h2⟩
      refine ⟨w⁻¹ * x * w, ⟨?_, ?_⟩, ?_⟩
      · rw [← hw] at h1
        calc w⁻¹ * x * w * tGmat = w⁻¹ * (x * (w * tGmat * w⁻¹)) * w := by group
          _ = w⁻¹ * ((w * tGmat * w⁻¹) * x) * w := by rw [h1]
          _ = tGmat * (w⁻¹ * x * w) := by group
      · calc w⁻¹ * x * w * Y = w⁻¹ * (x * y) * w := by simp only [hY]; group
          _ = w⁻¹ * (y * x) * w := by rw [h2]
          _ = Y * (w⁻¹ * x * w) := by simp only [hY]; group
      · show w * (w⁻¹ * x * w) * w⁻¹ = x
        group
  rw [← hmap, Subgroup.card_map_of_injective (MulAut.conj w).injective]
  exact hbound


/-- an element of order `p` (`p ∣ |B|`, `p² ∤ |M|`) commutes with a conjugate of `tGmat` -/
theorem exists_conj_tGmat_comm {p : ℕ} (hp : p.Prime) (hB : p ∣ 2 * monsterBabyOrder)
    (hnd : ¬ p ^ 2 ∣ Nat.card Gmat) {y : Gmat} (hy : orderOf y = p) :
    ∃ t' : Gmat, IsConj tGmat t' ∧ y * t' = t' * y := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  haveI : Fact p.Prime := ⟨hp⟩
  set C := Subgroup.centralizer ({tGmat} : Set Gmat) with hC
  have hcard : Nat.card C = 2 * monsterBabyOrder := natCard_centralizer_tStar
  obtain ⟨y0, hy0⟩ := exists_prime_orderOf_dvd_card' (G := ↥C) p (by rw [hcard]; exact hB)
  have hy0' : orderOf (y0 : Gmat) = p := by rw [← hy0]; exact Subgroup.orderOf_coe y0
  have hdvdM : p ∣ Nat.card Gmat := by
    have : p ∣ Nat.card C := by rw [hcard]; exact hB
    exact this.trans (Subgroup.card_subgroup_dvd_card C)
  obtain ⟨x, k, -, -, hx⟩ := CFSG.LeanEval.Ore.exists_conj_eq_pow hp hdvdM hnd hy0' hy
  have hyk : (y0 : Gmat) ^ k ∈ C := Subgroup.pow_mem C y0.2 k
  have hcomm := Subgroup.mem_centralizer_singleton_iff.1 hyk
  rw [← hx] at hcomm
  refine ⟨x⁻¹ * tGmat * x, ?_, ?_⟩
  · exact isConj_iff.2 ⟨x⁻¹, by simp⟩
  · calc y * (x⁻¹ * tGmat * x) = x⁻¹ * ((x * y * x⁻¹) * tGmat) * x := by group
      _ = x⁻¹ * (tGmat * (x * y * x⁻¹)) * x := by rw [hcomm]
      _ = (x⁻¹ * tGmat * x) * y := by group


/-- `C(t') ⊓ C(y)` has order exactly `2p` -/
theorem card_cent_inf_eq [Finite NativeSporadic.B] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hB : ∀ s : NativeSporadic.B, orderOf s = p →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ p)
    {y t' : Gmat} (hy : orderOf y = p) (ht' : IsConj tGmat t') (hc : y * t' = t' * y) :
    Nat.card ↥(Subgroup.centralizer ({t'} : Set Gmat) ⊓ Subgroup.centralizer ({y} : Set Gmat) :
      Subgroup Gmat) = 2 * p := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have hle := card_cent_inf_le_conj hp hp2 hB hy ht' hc
  set H : Subgroup Gmat := Subgroup.centralizer ({t'} : Set Gmat) ⊓ Subgroup.centralizer ({y} : Set Gmat)
  have ht'o : orderOf t' = 2 := by
    obtain ⟨w, hw⟩ := isConj_iff.1 ht'
    rw [← hw]
    have := orderOf_injective (MulAut.conj w).toMonoidHom (MulAut.conj w).injective tGmat
    simpa [MulAut.conj_apply, CFSG.Monster.Tri.orderOf_tGmat] using this
  have hyH : y ∈ H := Subgroup.mem_inf.2 ⟨Subgroup.mem_centralizer_singleton_iff.2 hc,
    Subgroup.mem_centralizer_singleton_iff.2 rfl⟩
  have ht'H : t' ∈ H := Subgroup.mem_inf.2 ⟨Subgroup.mem_centralizer_singleton_iff.2 rfl,
    Subgroup.mem_centralizer_singleton_iff.2 hc.symm⟩
  have h1 : p ∣ Nat.card H := by rw [← hy]; exact Subgroup.orderOf_dvd_natCard H hyH
  have h2 : 2 ∣ Nat.card H := by rw [← ht'o]; exact Subgroup.orderOf_dvd_natCard H ht'H
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2)
  have h3 : 2 * p ∣ Nat.card H := hcop.mul_dvd_of_dvd_of_dvd h2 h1
  have hpos : 0 < Nat.card H := Nat.card_pos
  exact le_antisymm hle (Nat.le_of_dvd hpos h3)

/-- no element of prime order `q ∉ {2, p}` lies in `C(t') ⊓ C(y)` -/
theorem not_mem_cent_inf [Finite NativeSporadic.B] {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime)
    (hq2 : q ≠ 2) (hqp : q ≠ p)
    (hB : ∀ s : NativeSporadic.B, orderOf s = p →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ p)
    {y t' x : Gmat} (hy : orderOf y = p) (ht' : IsConj tGmat t') (hc : y * t' = t' * y)
    (hxo : orderOf x = q) (hx1 : x * t' = t' * x) (hx2 : x * y = y * x) : False := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have hcard := card_cent_inf_eq hp hp2 hB hy ht' hc
  have hxH : x ∈ (Subgroup.centralizer ({t'} : Set Gmat) ⊓ Subgroup.centralizer ({y} : Set Gmat)) :=
    Subgroup.mem_inf.2 ⟨Subgroup.mem_centralizer_singleton_iff.2 hx1,
      Subgroup.mem_centralizer_singleton_iff.2 hx2⟩
  have hd : q ∣ 2 * p := by
    rw [← hcard, ← hxo]; exact Subgroup.orderOf_dvd_natCard _ hxH
  rcases (Nat.Prime.dvd_mul hq).1 hd with h | h
  · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h)
  · exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).1 h)


/-- the centraliser `K` of `y` has Sylow 2-subgroup of order two, generated by a 2A involution -/
theorem K_two_part [Finite NativeSporadic.B] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hBo : p ∣ 2 * monsterBabyOrder) (hnd : ¬ p ^ 2 ∣ Nat.card Gmat)
    (hB : ∀ s : NativeSporadic.B, orderOf s = p →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ p)
    (hcls : ∀ t : Gmat, orderOf t = 2 → IsConj tGmat t ∨ IsConj xGmat t)
    (h2B : ∀ t : Gmat, IsConj xGmat t → ¬ p ∣ Nat.card ↥(Subgroup.centralizer ({t} : Set Gmat)))
    {y : Gmat} (hy : orderOf y = p) :
    ∃ (t : Gmat) (m : ℕ), orderOf t = 2 ∧ IsConj tGmat t ∧ y * t = t * y ∧
      Nat.card ↥(Subgroup.centralizer ({y} : Set Gmat)) = 2 * m ∧ Odd m := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set K : Subgroup Gmat := Subgroup.centralizer ({y} : Set Gmat) with hK
  obtain ⟨t1, ht1c, ht1comm⟩ := exists_conj_tGmat_comm hp hBo hnd hy
  have ht1o : orderOf t1 = 2 := by
    obtain ⟨w, hw⟩ := isConj_iff.1 ht1c
    rw [← hw]
    have := orderOf_injective (MulAut.conj w).toMonoidHom (MulAut.conj w).injective tGmat
    simpa [MulAut.conj_apply, CFSG.Monster.Tri.orderOf_tGmat] using this
  have ht1K : t1 ∈ K := Subgroup.mem_centralizer_singleton_iff.2 ht1comm.symm
  have h2K : 2 ∣ Nat.card K := by rw [← ht1o]; exact Subgroup.orderOf_dvd_natCard K ht1K
  -- a Sylow 2-subgroup of `K`
  obtain ⟨S⟩ : Nonempty (Sylow 2 K) := inferInstance
  have hScard : Nat.card S = 2 ^ (Nat.card K).factorization 2 := Sylow.card_eq_multiplicity S
  have hfac : 1 ≤ (Nat.card K).factorization 2 := by
    have hK0 : Nat.card K ≠ 0 := Nat.card_pos.ne'
    exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hK0).1 h2K
  haveI : Nontrivial (S : Subgroup K) := by
    rw [← Finite.one_lt_card_iff_nontrivial]
    show 1 < Nat.card S
    rw [hScard]
    exact Nat.one_lt_pow (by omega) (by norm_num)
  -- a central involution `t2` of `S`
  have hcen : Nontrivial (Subgroup.center (S : Subgroup K)) := IsPGroup.center_nontrivial S.isPGroup'
  obtain ⟨⟨c, hcZ⟩, hcne⟩ := exists_ne (1 : Subgroup.center (S : Subgroup K))
  have hc1 : c ≠ 1 := fun h => hcne (Subtype.ext h)
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf (G := (S : Subgroup K)) (p := 2)).1 S.isPGroup' c
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, orderOf_eq_one_iff] at hk
    exact hc1 hk
  set t2 : (S : Subgroup K) := c ^ (2 ^ (k - 1)) with ht2def
  have ht2o : orderOf t2 = 2 := by
    have hd : 2 ^ (k - 1) ∣ orderOf c := by rw [hk]; exact pow_dvd_pow 2 (Nat.sub_le k 1)
    rw [ht2def, orderOf_pow_of_dvd (pow_ne_zero _ (by norm_num)) hd, hk, Nat.pow_div (Nat.sub_le k 1) (by norm_num)]
    have : k - (k - 1) = 1 := by omega
    rw [this, pow_one]
  have ht2Z : t2 ∈ Subgroup.center (S : Subgroup K) := Subgroup.pow_mem _ hcZ _
  set t : Gmat := (((t2 : (S : Subgroup K)) : K) : Gmat) with htdef
  have hto : orderOf t = 2 := by
    rw [htdef, Subgroup.orderOf_coe, Subgroup.orderOf_coe, ht2o]
  have htK : t ∈ K := (t2 : K).2
  have hyt : y * t = t * y := (Subgroup.mem_centralizer_singleton_iff.1 htK).symm
  have ht2A : IsConj tGmat t := by
    rcases hcls t hto with h | h
    · exact h
    · exfalso
      refine h2B t h ?_
      rw [← hy]
      exact Subgroup.orderOf_dvd_natCard _ (Subgroup.mem_centralizer_singleton_iff.2 hyt)
  have hH := card_cent_inf_eq hp hp2 hB hy ht2A hyt
  -- `S ≤ C(t) ⊓ C(y)`
  set S' : Subgroup Gmat := (S : Subgroup K).map K.subtype with hS'
  have hS'le : S' ≤ Subgroup.centralizer ({t} : Set Gmat) ⊓ Subgroup.centralizer ({y} : Set Gmat) := by
    intro g hg
    obtain ⟨s, hs, rfl⟩ := Subgroup.mem_map.1 hg
    refine Subgroup.mem_inf.2 ⟨Subgroup.mem_centralizer_singleton_iff.2 ?_,
      Subgroup.mem_centralizer_singleton_iff.2 (Subgroup.mem_centralizer_singleton_iff.1 s.2)⟩
    have := Subgroup.mem_center_iff.1 ht2Z ⟨s, hs⟩
    have h2 := congrArg (fun z : (S : Subgroup K) => ((z : K) : Gmat)) this
    simpa [htdef] using h2
  have hS'card : Nat.card S' = 2 ^ (Nat.card K).factorization 2 := by
    rw [hS', Subgroup.card_map_of_injective K.subtype_injective]; exact hScard
  have hdvd : 2 ^ (Nat.card K).factorization 2 ∣ 2 * p := by
    rw [← hH, ← hS'card]; exact Subgroup.card_dvd_of_le hS'le
  have hcop : Nat.Coprime (2 ^ (Nat.card K).factorization 2) p :=
    Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2))
  have hdvd2 : 2 ^ (Nat.card K).factorization 2 ∣ 2 := hcop.dvd_of_dvd_mul_right hdvd
  have hfac1 : (Nat.card K).factorization 2 = 1 := by
    have := Nat.le_of_dvd (by norm_num) hdvd2
    by_contra hne
    have h2le : 2 ≤ (Nat.card K).factorization 2 := by omega
    have : 2 ^ 2 ≤ 2 ^ (Nat.card K).factorization 2 := Nat.pow_le_pow_right (by norm_num) h2le
    omega
  refine ⟨t, S.index, hto, ht2A, hyt, ?_, ?_⟩
  · have h := Subgroup.card_mul_index (S : Subgroup K)
    rw [hScard, hfac1] at h
    simpa using h.symm
  · exact Nat.odd_iff.2 (by
      have := S.not_dvd_index
      omega)


/-- **`C_M(y_p)` has no element of prime order `q ≥ 7`** (`p ∈ {31, 47}`, i.e. `|C_B| = p`).  Stated for
`p ∣ o(g)`, `q ∣ o(g)`, so it plugs into `HBigPair` directly. -/
theorem bigpair_of_cent [Finite NativeSporadic.B] {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime)
    (hq7 : 7 ≤ q) (hqp : q ≠ p)
    (hBo : p ∣ 2 * monsterBabyOrder) (hnd : ¬ p ^ 2 ∣ Nat.card Gmat)
    (hB : ∀ s : NativeSporadic.B, orderOf s = p →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ p)
    (hcls : ∀ t : Gmat, orderOf t = 2 → IsConj tGmat t ∨ IsConj xGmat t)
    (h2B : ∀ t : Gmat, IsConj xGmat t → ¬ p ∣ Nat.card ↥(Subgroup.centralizer ({t} : Set Gmat)))
    (h6 : ∀ α β : Gmat, IsConj tGmat α → IsConj tGmat β → orderOf (α * β) ≤ 6)
    {g : Gmat} (hgp : p ∣ orderOf g) (hgq : q ∣ orderOf g) : False := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have hq2 : q ≠ 2 := by omega
  have ho0 : orderOf g ≠ 0 := (orderOf_pos g).ne'
  have hord : ∀ {r : ℕ}, r.Prime → r ∣ orderOf g → orderOf (g ^ (orderOf g / r)) = r := by
    intro r hr hdv
    have hpos : 0 < orderOf g / r := Nat.div_pos (Nat.le_of_dvd (orderOf_pos g) hdv) hr.pos
    rw [orderOf_pow_of_dvd hpos.ne' (Nat.div_dvd_of_dvd hdv), Nat.div_div_self hdv ho0]
  set y : Gmat := g ^ (orderOf g / p) with hydef
  set z : Gmat := g ^ (orderOf g / q) with hzdef
  have hy : orderOf y = p := hord hp hgp
  have hz : orderOf z = q := hord hq hgq
  have hyz : y * z = z * y := (Commute.pow_pow_self g _ _).eq
  obtain ⟨t, m, hto, ht2A, hyt, hKcard, hm⟩ := K_two_part hp hp2 hBo hnd hB hcls h2B hy
  set K : Subgroup Gmat := Subgroup.centralizer ({y} : Set Gmat) with hK
  have htK : t ∈ K := Subgroup.mem_centralizer_singleton_iff.2 hyt.symm
  have hzK : z ∈ K := Subgroup.mem_centralizer_singleton_iff.2 hyz.symm
  let tK : K := ⟨t, htK⟩
  let zK : K := ⟨z, hzK⟩
  have htKo : orderOf tK = 2 := by rw [← Subgroup.orderOf_coe]; exact hto
  have hzKo : orderOf zK = q := by rw [← Subgroup.orderOf_coe]; exact hz
  -- conjugates of `t` by elements of `K` are 2A involutions commuting with `y`
  have hconj : ∀ k : K, IsConj tGmat ((k : Gmat) * t * (k : Gmat)⁻¹) := fun k =>
    ht2A.trans (isConj_iff.2 ⟨k, rfl⟩)
  have hcomm_y : ∀ k : K, y * ((k : Gmat) * t * (k : Gmat)⁻¹) = ((k : Gmat) * t * (k : Gmat)⁻¹) * y := by
    intro k
    have c1 : Commute y (k : Gmat) := (Subgroup.mem_centralizer_singleton_iff.1 k.2).symm
    have c2 : Commute y t := hyt
    exact ((c1.mul_right c2).mul_right c1.inv_right).eq
  have hfix : ∀ k x : K, orderOf x = q → x * (k * tK * k⁻¹) ≠ (k * tK * k⁻¹) * x := by
    intro k x hxo hcomm
    have hxo' : orderOf (x : Gmat) = q := by rw [Subgroup.orderOf_coe]; exact hxo
    have h1 : (x : Gmat) * ((k : Gmat) * t * (k : Gmat)⁻¹) = ((k : Gmat) * t * (k : Gmat)⁻¹) * (x : Gmat) := by
      have := congrArg (fun w : K => (w : Gmat)) hcomm
      simpa using this
    have h2 : (x : Gmat) * y = y * (x : Gmat) := Subgroup.mem_centralizer_singleton_iff.1 x.2
    exact not_mem_cent_inf hp hp2 hq hq2 hqp hB hy (hconj k) (hcomm_y k) hxo' h1 h2
  obtain ⟨k, z', hz'o, hinv⟩ := inverting_involution hq hq2 htKo hKcard hm hfix hzKo
  -- `t' = k t k⁻¹` inverts `z'`, and `t' (z' t' z'⁻¹) = z'⁻²`
  set t' : Gmat := (k : Gmat) * t * (k : Gmat)⁻¹ with ht'def
  have ht'sq : t' * t' = 1 := by
    have : t * t = 1 := by
      have := pow_orderOf_eq_one t; rwa [hto, sq] at this
    calc t' * t' = (k : Gmat) * (t * t) * (k : Gmat)⁻¹ := by simp only [ht'def]; group
      _ = 1 := by rw [this]; group
  have hinv' : t' * (z' : Gmat) * t'⁻¹ = (z' : Gmat)⁻¹ := by
    have := congrArg (fun w : K => (w : Gmat)) hinv
    simpa [ht'def] using this
  have ht'i : t'⁻¹ = t' := inv_eq_of_mul_eq_one_right ht'sq
  rw [ht'i] at hinv'
  have hz'Go : orderOf (z' : Gmat) = q := by rw [Subgroup.orderOf_coe]; exact hz'o
  have hprod : t' * ((z' : Gmat) * t' * (z' : Gmat)⁻¹) = ((z' : Gmat) * (z' : Gmat))⁻¹ := by
    calc t' * ((z' : Gmat) * t' * (z' : Gmat)⁻¹) = (t' * (z' : Gmat) * t') * (z' : Gmat)⁻¹ := by
          simp only [mul_assoc]
      _ = (z' : Gmat)⁻¹ * (z' : Gmat)⁻¹ := by rw [hinv']
      _ = ((z' : Gmat) * (z' : Gmat))⁻¹ := by rw [mul_inv_rev]
  have hconjβ : IsConj tGmat ((z' : Gmat) * t' * (z' : Gmat)⁻¹) :=
    (hconj k).trans (isConj_iff.2 ⟨(z' : Gmat), rfl⟩)
  have hle := h6 t' _ (hconj k) hconjβ
  rw [hprod, orderOf_inv] at hle
  have hord2 : orderOf ((z' : Gmat) * (z' : Gmat)) = q := by
    rw [← sq, Nat.Coprime.orderOf_pow]
    · exact hz'Go
    · rw [hz'Go]; exact (Nat.coprime_primes hq Nat.prime_two).2 hq2
  omega

end CFSG.LeanEval.Ore.M
