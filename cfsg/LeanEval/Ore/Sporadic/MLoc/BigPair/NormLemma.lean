module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# A normaliser element forces an `r`-element in `C(Q)`

Generic finite-group lemma.  `P = ⟨y⟩`, `Q` of prime orders `p ≠ q`, commuting, `q² ∤ |G|`.
-/

public section

namespace CFSG.LeanEval.Ore.M.BigPair

theorem conj_pow_pow {G : Type*} [Group G] {g y : G} {k : ℕ} (h : g * y * g⁻¹ = y ^ k) (j : ℕ) :
    g ^ j * y * (g ^ j)⁻¹ = y ^ (k ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have : g ^ (j + 1) * y * (g ^ (j + 1))⁻¹ = g * (g ^ j * y * (g ^ j)⁻¹) * g⁻¹ := by
      simp [pow_succ', mul_assoc]
    rw [this, ih, ← conj_pow, h, ← pow_mul, pow_succ']

theorem conj_pow_zpow {G : Type*} [Group G] {g z : G} {m : ℤ} (h : g * z * g⁻¹ = z ^ m) (j : ℕ) :
    g ^ j * z * (g ^ j)⁻¹ = z ^ (m ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have : g ^ (j + 1) * z * (g ^ (j + 1))⁻¹ = g * (g ^ j * z * (g ^ j)⁻¹) * g⁻¹ := by
      simp [pow_succ', mul_assoc]
    rw [this, ih, ← conj_zpow, h, ← zpow_mul, pow_succ']

/-- `g` normalising `⟨z⟩`, `z` of prime order `q`: `g^(q-1)` commutes with `z`. -/
theorem commute_pow_pred {G : Type*} [Group G] {g z : G} {q : ℕ} [Fact q.Prime]
    (hz : orderOf z = q) (hg : g * z * g⁻¹ ∈ Subgroup.zpowers z) :
    Commute (g ^ (q - 1)) z := by
  obtain ⟨m, hm0⟩ := hg
  have hm : g * z * g⁻¹ = z ^ m := hm0.symm
  have hz1 : z ≠ 1 := by
    intro h; rw [h, orderOf_one] at hz; exact (Fact.out : q.Prime).one_lt.ne' hz.symm
  have hmq : ¬ (q : ℤ) ∣ m := by
    intro hd
    apply hz1
    have h1 : z ^ m = 1 := orderOf_dvd_iff_zpow_eq_one.1 (by rw [hz]; exact hd)
    have h2 : g * z * g⁻¹ = 1 := by rw [hm]; exact h1
    calc z = g⁻¹ * (g * z * g⁻¹) * g := by group
      _ = 1 := by rw [h2]; simp
  have hf : ((m : ZMod q)) ^ (q - 1) = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one (m : ZMod q)
      (fun h0 => hmq ((ZMod.intCast_zmod_eq_zero_iff_dvd m q).1 h0))
    simpa [ZMod.card] using this
  have h1 : g ^ (q - 1) * z * (g ^ (q - 1))⁻¹ = z := by
    rw [conj_pow_zpow hm (q - 1)]
    have : (m ^ (q - 1)) ≡ 1 [ZMOD q] := by
      rw [← ZMod.intCast_eq_intCast_iff]; simpa using hf
    have this' : m ^ (q - 1) ≡ 1 [ZMOD (orderOf z : ℤ)] := by rw [hz]; exact this
    simpa using (zpow_eq_zpow_iff_modEq (x := z)).2 this'
  have := congrArg (· * g ^ (q - 1)) h1
  simp only [mul_assoc, inv_mul_cancel, mul_one] at this
  exact this


theorem inv_conj_mem_zpowers {G : Type*} [Group G] [Finite G] {g y : G} {k : ℕ}
    (hg : g * y * g⁻¹ = y ^ k) : g⁻¹ * y * g ∈ Subgroup.zpowers y := by
  set P := Subgroup.zpowers y
  have hle : P.map (MulAut.conj g).toMonoidHom ≤ P := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hw
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]
    rw [← conj_zpow, hg, ← zpow_natCast, ← zpow_mul]
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers y) _
  have heq : P.map (MulAut.conj g).toMonoidHom = P := by
    apply Subgroup.eq_of_le_of_card_ge hle
    rw [Subgroup.card_map_of_injective (MulAut.conj g).injective]
  have : y ∈ P.map (MulAut.conj g).toMonoidHom := by rw [heq]; exact Subgroup.mem_zpowers y
  obtain ⟨w, hw, hwy⟩ := this
  have : w = g⁻¹ * y * g := by
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply] at hwy
    rw [← hwy]; group
  rwa [← this]


/-- a subgroup of prime order `q` of `C`, with `q² ∤ |C|`, is a Sylow `q`-subgroup -/
theorem exists_sylow_eq {C : Type*} [Group C] [Finite C] {q : ℕ} [Fact q.Prime]
    (hC : ¬ q ^ 2 ∣ Nat.card C) (H : Subgroup C) (hH : Nat.card H = q) :
    ∃ S : Sylow q C, S.toSubgroup = H := by
  have hp : IsPGroup q H := IsPGroup.of_card (n := 1) (by rw [hH, pow_one])
  obtain ⟨S, hS⟩ := hp.exists_le_sylow
  refine ⟨S, ?_⟩
  have hle : H ≤ S.toSubgroup := hS
  have hdvd : q ∣ Nat.card S.toSubgroup := by
    have := Subgroup.card_dvd_of_le hle
    rwa [hH] at this
  have hcard := S.card_eq_multiplicity
  have hf : (Nat.card C).factorization q < 2 := by
    by_contra h
    exact hC ((Nat.Prime.pow_dvd_iff_le_factorization (Fact.out) Nat.card_pos.ne').2 (by omega))
  have h1 : Nat.card S.toSubgroup ≤ q := by
    rw [hcard]
    rcases (by omega : (Nat.card C).factorization q = 0 ∨ (Nat.card C).factorization q = 1) with h | h
    · rw [hcard, h] at hdvd
      exact absurd (Nat.le_of_dvd one_pos (by simpa using hdvd)) (by have := (Fact.out : q.Prime).two_le; omega)
    · rw [h]; simp
  exact (Subgroup.eq_of_le_of_card_ge hle (by rw [hH]; exact h1)).symm


/-- a `q`-subgroup of full `q`-part order is a Sylow subgroup -/
theorem exists_sylow_eq' {C : Type*} [Group C] [Finite C] {q : ℕ} [Fact q.Prime]
    (H : Subgroup C) (hH : Nat.card H = q ^ (Nat.card C).factorization q) :
    ∃ S : Sylow q C, S.toSubgroup = H := by
  have hp : IsPGroup q H := IsPGroup.of_card hH
  obtain ⟨S, hS⟩ := hp.exists_le_sylow
  refine ⟨S, ?_⟩
  have hle : H ≤ S.toSubgroup := hS
  exact (Subgroup.eq_of_le_of_card_ge hle (by rw [hH, S.card_eq_multiplicity])).symm

theorem exists_normalizing_elem_sylow {G : Type*} [Group G] [Finite G] {y : G} {Q : Subgroup G}
    {q : ℕ} [Fact q.Prime] (hQ : Nat.card Q = q ^ (Nat.card (Subgroup.centralizer ({y} : Set G))).factorization q)
    (hQC : ∀ x ∈ Q, Commute x y) {g : G} {k : ℕ} (hg : g * y * g⁻¹ = y ^ k) :
    ∃ g' : G, g' * y * g'⁻¹ = y ^ k ∧ ∀ x ∈ Q, g' * x * g'⁻¹ ∈ Q := by
  set C := Subgroup.centralizer ({y} : Set G) with hCdef
  have hmemC : ∀ z, z ∈ C ↔ z * y = y * z := by
    intro z; rw [hCdef, Subgroup.mem_centralizer_iff]; simp [eq_comm]
  set Q' := Q.map (MulAut.conj g).toMonoidHom with hQ'
  have hQC' : Q ≤ C := fun x hx => (hmemC x).2 (hQC x hx)
  have hw := inv_conj_mem_zpowers hg
  have hQ'C : Q' ≤ C := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hmemC]
    obtain ⟨j, hj⟩ := hw
    have hcomm : x * (g⁻¹ * y * g) = (g⁻¹ * y * g) * x := by
      rw [← hj]; exact ((hQC x hx).zpow_right j).eq
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]
    calc g * x * g⁻¹ * y = g * (x * (g⁻¹ * y * g)) * g⁻¹ := by group
      _ = g * ((g⁻¹ * y * g) * x) * g⁻¹ := by rw [hcomm]
      _ = y * (g * x * g⁻¹) := by group
  have hcardQ' : Nat.card Q' = q ^ (Nat.card C).factorization q := by
    rw [hQ', Subgroup.card_map_of_injective (MulAut.conj g).injective]; exact hQ
  have hcardH : ∀ H : Subgroup G, H ≤ C → Nat.card (H.subgroupOf C) = Nat.card H :=
    fun H h => Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv
  obtain ⟨S1, h1⟩ := exists_sylow_eq' (Q.subgroupOf C) (by rw [hcardH Q hQC', hQ])
  obtain ⟨S2, h2⟩ := exists_sylow_eq' (Q'.subgroupOf C) (by rw [hcardH Q' hQ'C, hcardQ'])
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq C S1 S2
  have key : ∀ x ∈ Q, ∃ x' ∈ Q, (c : G) * x' * (c : G)⁻¹ = g * x * g⁻¹ := by
    intro x hx
    have hm : (⟨g * x * g⁻¹, hQ'C ⟨x, hx, rfl⟩⟩ : C) ∈ S2.toSubgroup := by
      rw [h2]; exact ⟨x, hx, rfl⟩
    rw [← hc] at hm
    have hm2 : c⁻¹ * ⟨g * x * g⁻¹, hQ'C ⟨x, hx, rfl⟩⟩ * c ∈ S1.toSubgroup := by
      have := (Sylow.coe_subgroup_smul (g := c) (P := S1)) 
      rw [this] at hm
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hm
      simpa [MulAut.smul_def] using hm
    rw [h1] at hm2
    refine ⟨(c : G)⁻¹ * (g * x * g⁻¹) * c, hm2, ?_⟩
    group
  have hcy : (c : G) * y = y * c := (hmemC c).1 c.2
  refine ⟨(c : G)⁻¹ * g, ?_, ?_⟩
  · have hck : (c : G)⁻¹ * y ^ k * c = y ^ k := by
      have : Commute (c : G) (y ^ k) := (show Commute (c : G) y from hcy).pow_right k
      rw [mul_assoc, ← this.eq]; simp
    calc (c : G)⁻¹ * g * y * ((c : G)⁻¹ * g)⁻¹ = (c : G)⁻¹ * (g * y * g⁻¹) * c := by group
      _ = y ^ k := by rw [hg, hck]
  · intro x hx
    obtain ⟨x', hx', e⟩ := key x hx
    have : (c : G)⁻¹ * g * x * ((c : G)⁻¹ * g)⁻¹ = x' := by
      calc (c : G)⁻¹ * g * x * ((c : G)⁻¹ * g)⁻¹ = (c : G)⁻¹ * (g * x * g⁻¹) * c := by group
        _ = x' := by rw [← e]; group
    rw [this]; exact hx'


theorem exists_normalizing_elem {G : Type*} [Group G] [Finite G] {y : G} {Q : Subgroup G}
    {q : ℕ} [Fact q.Prime] (hQ : Nat.card Q = q) (hq2 : ¬ q ^ 2 ∣ Nat.card G)
    (hQC : ∀ x ∈ Q, Commute x y) {g : G} {k : ℕ} (hg : g * y * g⁻¹ = y ^ k) :
    ∃ g' : G, g' * y * g'⁻¹ = y ^ k ∧ ∀ x ∈ Q, g' * x * g'⁻¹ ∈ Q := by
  apply exists_normalizing_elem_sylow (q := q) _ hQC hg
  have hq := (Fact.out : q.Prime)
  have hdvd : q ∣ Nat.card (Subgroup.centralizer ({y} : Set G)) := by
    rw [← hQ]
    exact Subgroup.card_dvd_of_le (fun x hx => Subgroup.mem_centralizer_singleton_iff.2
      (hQC x hx).symm.eq.symm)
  have h1 : 1 ≤ (Nat.card (Subgroup.centralizer ({y} : Set G))).factorization q :=
    (hq.dvd_iff_one_le_factorization Nat.card_pos.ne').1 hdvd
  have h2 : (Nat.card (Subgroup.centralizer ({y} : Set G))).factorization q < 2 := by
    by_contra h
    have h3 : q ^ 2 ∣ Nat.card (Subgroup.centralizer ({y} : Set G)) :=
      (Nat.Prime.pow_dvd_iff_le_factorization hq Nat.card_pos.ne').2 (by omega)
    exact hq2 (h3.trans (Subgroup.card_subgroup_dvd_card (Subgroup.centralizer ({y} : Set G))))
  have : (Nat.card (Subgroup.centralizer ({y} : Set G))).factorization q = 1 := by omega
  rw [this, pow_one, hQ]

theorem dvd_orderOf_pow {n e r : ℕ} (hr : r.Prime)
    (hv : padicValNat r e < padicValNat r n) (hne : e ≠ 0) :
    r ∣ n / n.gcd e := by
  have hn : n ≠ 0 := by rintro rfl; simp at hv
  haveI := Fact.mk hr
  by_contra hnd
  have hg0 : n.gcd e ≠ 0 := Nat.gcd_ne_zero_right hne
  have hdiv : n.gcd e ∣ n := Nat.gcd_dvd_left n e
  have hq0 : n / n.gcd e ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv)
    (Nat.pos_of_ne_zero hg0)).ne'
  have hmul : n = n.gcd e * (n / n.gcd e) := (Nat.mul_div_cancel' hdiv).symm
  have h1 : padicValNat r n = padicValNat r (n.gcd e) + padicValNat r (n / n.gcd e) := by
    conv_lhs => rw [hmul]
    exact padicValNat.mul hg0 hq0
  have h2 : padicValNat r (n / n.gcd e) = 0 := padicValNat.eq_zero_of_not_dvd hnd
  have h3 : padicValNat r (n.gcd e) ≤ padicValNat r e := by
    rw [← padicValNat_dvd_iff_le hne]
    exact (pow_padicValNat_dvd).trans (Nat.gcd_dvd_right n e)
  omega


/-- the non-centralising `r`-power-order element of `C(Q)` -/
theorem exists_nonCommute_pow {G : Type*} [Group G] [Finite G] {y : G} {p q : ℕ} [Fact q.Prime]
    (hp : orderOf y = p) {Q : Subgroup G} (hQ : Nat.card Q = q)
    (hq2 : ¬ q ^ 2 ∣ Nat.card G) (hQC : ∀ x ∈ Q, Commute x y) {g : G} {k : ℕ}
    (hg : g * y * g⁻¹ = y ^ k) {r : ℕ} (hr : r.Prime)
    (hv : padicValNat r (q - 1) < padicValNat r (orderOf (k : ZMod p))) :
    ∃ h : G, (∀ x ∈ Q, Commute h x) ∧ ¬ Commute h y ∧ (∃ j : ℕ, orderOf h = r ^ j) ∧
      h * y * h⁻¹ ∈ Subgroup.zpowers y := by
  have hq : q.Prime := Fact.out
  obtain ⟨g', hg'y, hg'Q⟩ := exists_normalizing_elem hQ hq2 hQC hg
  -- a generator of `Q`
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : IsCyclic Q := isCyclic_of_prime_card hQ
  obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := Q)
  have hzo : orderOf (z : G) = q := by
    rw [Subgroup.orderOf_coe, orderOf_eq_card_of_forall_mem_zpowers hz, hQ]
  have hQz : ∀ x ∈ Q, x ∈ Subgroup.zpowers (z : G) := by
    intro x hx
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (hz ⟨x, hx⟩)
    exact Subgroup.mem_zpowers_iff.2 ⟨j, by simpa using congrArg Subtype.val hj⟩
  set a := g' ^ (q - 1) with ha
  have hcz : Commute a (z : G) := commute_pow_pred hzo (hQz _ (hg'Q _ z.2))
  have haQ : ∀ x ∈ Q, Commute a x := by
    intro x hx
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hQz x hx)
    exact hcz.zpow_right j
  have hay : ∀ j : ℕ, (a ^ j) * y * (a ^ j)⁻¹ = y ^ ((k ^ (q - 1)) ^ j) := by
    intro j
    rw [ha, ← pow_mul, conj_pow_pow hg'y, ← pow_mul, mul_comm]
  set m := orderOf a with hm
  have hm0 : m ≠ 0 := (orderOf_pos a).ne'
  set N := orderOf (((k ^ (q - 1) : ℕ)) : ZMod p) with hN
  have hNm : N ∣ m := by
    apply orderOf_dvd_of_pow_eq_one
    have h1 := hay m
    rw [hm, pow_orderOf_eq_one] at h1
    simp only [one_mul, inv_one, mul_one] at h1
    have h2 : y ^ 1 = y ^ ((k ^ (q - 1)) ^ m) := by rw [pow_one]; exact h1
    rw [pow_eq_pow_iff_modEq, hp] at h2
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 h2
    simpa using this.symm
  have hrN : r ∣ N := by
    have : N = orderOf ((k : ZMod p) ^ (q - 1)) := by rw [hN]; push_cast; rfl
    rw [this, orderOf_pow' _ (by have := hq.two_le; omega)]
    exact dvd_orderOf_pow hr hv (by have := hq.two_le; omega)
  obtain ⟨e, t, hrt, hmt⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 r hr.ne_one
  have hb : orderOf (a ^ t) = r ^ e := by
    rw [orderOf_pow' _ (by rintro rfl; simp at hmt; exact hm0 hmt), ← hm, hmt]
    have ht : t ≠ 0 := by rintro rfl; simp at hmt; exact hm0 hmt
    rw [Nat.gcd_eq_right (dvd_mul_left t _), Nat.mul_div_cancel _ (Nat.pos_of_ne_zero ht)]
  refine ⟨a ^ t, fun x hx => (haQ x hx).pow_left t, ?_, ⟨e, hb⟩, ?_⟩
  swap
  · rw [hay t, ← zpow_natCast]; exact Subgroup.zpow_mem_zpowers _ _
  intro hc
  have h1 := hay t
  have h2 : (a ^ t) * y * (a ^ t)⁻¹ = y := by rw [hc.eq]; simp
  rw [h2] at h1
  have h3 : y ^ 1 = y ^ ((k ^ (q - 1)) ^ t) := by rw [pow_one]; exact h1
  rw [pow_eq_pow_iff_modEq, hp] at h3
  have h4 := (ZMod.natCast_eq_natCast_iff _ _ _).2 h3
  have h5 : N ∣ t := by
    apply orderOf_dvd_of_pow_eq_one
    simpa using h4.symm
  exact hrt (hrN.trans h5)


/-- **Normaliser lemma.**  `P = ⟨y⟩` of order `p`, `Q` of prime order `q` centralising `y`,
`q² ∤ |G|`, `g y g⁻¹ = y^k`, `r` prime with `v_r(q-1) < v_r(ord k)`: then `C(Q)` contains an
element `h` of prime-power `r`-order that does not commute with `y`. -/
theorem exists_centralizer_rPower_not_commute {G : Type*} [Group G] [Finite G] {y : G}
    {p q : ℕ} (hq : q.Prime) (hp : orderOf y = p) {Q : Subgroup G} (hQ : Nat.card Q = q)
    (hq2 : ¬ q ^ 2 ∣ Nat.card G) (hQC : ∀ x ∈ Q, Commute x y) {g : G} {k : ℕ}
    (hg : g * y * g⁻¹ = y ^ k) {r : ℕ} (hr : r.Prime)
    (hv : padicValNat r (q - 1) < padicValNat r (orderOf (k : ZMod p))) :
    ∃ h : G, h ∈ Subgroup.centralizer (Q : Set G) ∧ ¬ Commute h y ∧ (∃ j : ℕ, orderOf h = r ^ j) ∧
      h * y * h⁻¹ ∈ Subgroup.zpowers y := by
  haveI : Fact q.Prime := ⟨hq⟩
  obtain ⟨h, h1, h2, ⟨j, hj⟩, h3⟩ := exists_nonCommute_pow hp hQ hq2 hQC hg hr hv
  exact ⟨h, Subgroup.mem_centralizer_iff.2 fun x hx => (h1 x hx).symm.eq, h2, ⟨j, hj⟩, h3⟩

/-- **Normaliser lemma, order exactly `r`** (the `h ∉ C(P)` part is not available at order `r`,
see `exists_centralizer_rPower_not_commute`). -/
theorem exists_orderOf_eq_prime_centralizer {G : Type*} [Group G] [Finite G] {y : G}
    {p q : ℕ} (hq : q.Prime) (hp : orderOf y = p) {Q : Subgroup G} (hQ : Nat.card Q = q)
    (hq2 : ¬ q ^ 2 ∣ Nat.card G) (hQC : ∀ x ∈ Q, Commute x y) {g : G} {k : ℕ}
    (hg : g * y * g⁻¹ = y ^ k) {r : ℕ} (hr : r.Prime)
    (hv : padicValNat r (q - 1) < padicValNat r (orderOf (k : ZMod p))) :
    ∃ h : G, orderOf h = r ∧ h ∈ Subgroup.centralizer (Q : Set G) := by
  obtain ⟨h, hC, hnc, ⟨j, hj⟩, -⟩ := exists_centralizer_rPower_not_commute hq hp hQ hq2 hQC hg hr hv
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact hnc (by rw [pow_zero, orderOf_eq_one_iff] at hj; rw [hj]; exact Commute.one_left y)
  refine ⟨h ^ (r ^ (j - 1)), ?_, Subgroup.pow_mem _ hC _⟩
  have hjr : r ^ j = r * r ^ (j - 1) := by rw [← pow_succ']; congr 1; omega
  rw [orderOf_pow' _ (pow_ne_zero _ hr.ne_zero), hj, Nat.gcd_eq_right
    (pow_dvd_pow r (by omega)), Nat.div_eq_of_eq_mul_left (pow_pos hr.pos _) (by rw [hjr, mul_comm])]

end CFSG.LeanEval.Ore.M.BigPair
