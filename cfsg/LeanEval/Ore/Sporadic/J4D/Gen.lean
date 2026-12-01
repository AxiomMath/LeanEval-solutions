module

public import LeanEval.Ore.Sporadic.B.Primes.Generic
public import LeanEval.Ore.Sporadic.Local.CoverPrio
public import LeanEval.Ore.Sporadic.Criteria
public import Mathlib.GroupTheory.Sylow

/-!
# Group-generic lemmas for the priority covering (roots `t` of prime order `p`)

`HOddT p t`: every `g ∈ C(t)` with `t ∈ ⟨g⟩` whose order is prime to the odd primes `< p` is a commutator.
It is conjugation invariant and passes from `z` to `z ^ m` (`0 < m < p`); `hoddT_of_cyclic` handles roots with
`C(z) = ⟨z⟩` and a normaliser element acting as `z ↦ z ^ k`, `k ≢ 1`.
-/

public section

namespace CFSG.LeanEval.Ore

variable {G : Type*} [Group G]

/-- covering inside `C(t)` for one root `t` -/
@[expose] def HOddT (p : Nat) (t : G) : Prop :=
  ∀ g ∈ Subgroup.centralizer ({t} : Set G), t ∈ Subgroup.zpowers g →
    (∀ q, q.Prime → q ≠ 2 → q < p → ¬ q ∣ orderOf g) → g ∈ commutatorSet G

/-- covering for a set of roots -/
@[expose] def HOddSet (p : Nat) (T : Set G) : Prop := ∀ t ∈ T, orderOf t = p → HOddT p t

theorem HOddT.conj {p : Nat} {t : G} (h : HOddT p t) (c : G) : HOddT p (c * t * c⁻¹) := by
  intro g hg hgt hodd
  have hg' : c⁻¹ * g * c ∈ Subgroup.centralizer ({t} : Set G) := by
    rw [Subgroup.mem_centralizer_singleton_iff] at hg ⊢
    calc c⁻¹ * g * c * t = c⁻¹ * (g * (c * t * c⁻¹)) * c := by group
      _ = c⁻¹ * ((c * t * c⁻¹) * g) * c := by rw [hg]
      _ = t * (c⁻¹ * g * c) := by group
  have hmem : t ∈ Subgroup.zpowers (c⁻¹ * g * c) := by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hgt
    refine Subgroup.mem_zpowers_iff.2 ⟨k, ?_⟩
    have h1 : (c⁻¹ * g * c) ^ k = c⁻¹ * g ^ k * c := by
      simpa using (conj_zpow (a := c⁻¹) (b := g) (i := k))
    rw [h1, hk]; group
  have hord : orderOf (c⁻¹ * g * c) = orderOf g := by
    have := orderOf_injective (MulAut.conj c⁻¹).toMonoidHom (MulAut.conj c⁻¹).injective g
    simpa [MulAut.conj_apply] using this
  have := h _ hg' hmem (by rw [hord]; exact hodd)
  have e : c * (c⁻¹ * g * c) * c⁻¹ = g := by group
  exact e ▸ conj_mem_commutatorSet this c

theorem mem_zpowers_pow [Finite G] {p : Nat} (hp : p.Prime) {t : G} (ht : orderOf t = p) {m : Nat}
    (hm0 : 0 < m) (hmp : m < p) : t ∈ Subgroup.zpowers (t ^ m) := by
  have hco : Nat.Coprime (orderOf t) m := ht ▸ Nat.coprime_of_lt_prime hm0.ne' hmp hp
  have hord : orderOf (t ^ m) = orderOf t := hco.orderOf_pow
  have hle : Subgroup.zpowers (t ^ m) ≤ Subgroup.zpowers t :=
    Subgroup.zpowers_le.2 (Subgroup.pow_mem _ (Subgroup.mem_zpowers t) m)
  have hcard : Nat.card (Subgroup.zpowers t) ≤ Nat.card (Subgroup.zpowers (t ^ m)) := by
    rw [Nat.card_zpowers, Nat.card_zpowers, hord]
  exact (Subgroup.eq_of_le_of_card_ge hle hcard) ▸ Subgroup.mem_zpowers t

theorem HOddT.pow [Finite G] {p : Nat} (hp : p.Prime) {t : G} (ht : orderOf t = p) (h : HOddT p t)
    {m : Nat} (hm0 : 0 < m) (hmp : m < p) : HOddT p (t ^ m) := by
  intro g hg hgt hodd
  have hmem := mem_zpowers_pow hp ht hm0 hmp
  have hc : Commute g (t ^ m) := Subgroup.mem_centralizer_singleton_iff.1 hg
  have hct : g ∈ Subgroup.centralizer ({t} : Set G) := by
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.1 hmem
    rw [Subgroup.mem_centralizer_singleton_iff, ← hz]
    exact (hc.zpow_right z).eq
  exact h g hct (Subgroup.zpowers_le.2 hgt hmem) hodd

/-- a root with cyclic centraliser `C(z) = ⟨z⟩` and a normaliser element acting as `z ↦ z ^ k`, `k ≢ 1` -/
theorem hoddT_of_cyclic [Finite G] {p : Nat} (hp : p.Prime) {z x : G} {k : Nat} (hz : orderOf z = p)
    (hx : x * z * x⁻¹ = z ^ k) (hk : Nat.Coprime (k - 1) p)
    (hC : Nat.card (Subgroup.centralizer ({z} : Set G)) = p) : HOddT p z := by
  intro g hg _ _
  have hle : Subgroup.zpowers z ≤ Subgroup.centralizer ({z} : Set G) := by
    rw [Subgroup.zpowers_le]
    exact Subgroup.mem_centralizer_iff.2 fun y hy => by rw [Set.mem_singleton_iff.1 hy]
  have hcard : Nat.card (Subgroup.centralizer ({z} : Set G)) ≤ Nat.card (Subgroup.zpowers z) := by
    rw [hC, Nat.card_zpowers, hz]
  have heq := Subgroup.eq_of_le_of_card_ge hle hcard
  exact zpowers_subset_commutatorSet hp hz hx hk (heq ▸ hg)

/-- all elements of order `p ∥ |G|` have the covering property, given one root with the data of
`hoddT_of_cyclic` and `|C(u)| = p` for all `u` of order `p` -/
theorem hoddT_all_of_cyclic [Finite G] {p : Nat} (hp : p.Prime) (hdvd : p ∣ Nat.card G)
    (hnd : ¬ p ^ 2 ∣ Nat.card G) {z x : G} {k : Nat} (hz : orderOf z = p)
    (hx : x * z * x⁻¹ = z ^ k) (hk : Nat.Coprime (k - 1) p)
    (hC : ∀ u : G, orderOf u = p → Nat.card (Subgroup.centralizer ({u} : Set G)) = p) :
    ∀ u : G, orderOf u = p → HOddT p u := by
  intro u hu
  obtain ⟨m, hm, hconj⟩ := exists_conj_pow_mem hp hdvd hnd hz (a := 1) (x := 1) (by simp)
    (List.range' 1 (p - 1)) (fun k hk hk0 => ⟨k, by
      rw [List.mem_range'_1]; omega, 0, hp.pos, by simp [Nat.mod_eq_of_lt hk]⟩) hu
  rw [List.mem_range'_1] at hm
  have hm0 : 0 < m := by omega
  have hmp : m < p := by have := hp.pos; omega
  have hzm : orderOf (z ^ m) = p := by
    rw [Nat.Coprime.orderOf_pow (hz ▸ Nat.coprime_of_lt_prime hm0.ne' hmp hp), hz]
  have hxz : x * z ^ m * x⁻¹ = (z ^ m) ^ k := by
    rw [← conj_pow, hx, ← pow_mul, ← pow_mul, mul_comm]
  have h1 : HOddT p (z ^ m) := hoddT_of_cyclic hp hzm hxz hk (hC _ hzm)
  obtain ⟨c, hc⟩ := isConj_iff.1 hconj
  have := h1.conj c
  rwa [hc] at this

theorem HOddT.of_reps [Finite G] {p : Nat} {T : Set G} (hT : ∀ s : G, orderOf s = p → ∃ t ∈ T, IsConj t s)
    (h : HOddSet p T) : ∀ s : G, orderOf s = p → HOddT p s := by
  intro s hs
  obtain ⟨t, ht, hts⟩ := hT s hs
  obtain ⟨c, hc⟩ := isConj_iff.1 hts
  have hto : orderOf t = p := by
    rw [← hs, ← hc]
    have := orderOf_injective (MulAut.conj c).toMonoidHom (MulAut.conj c).injective t
    simpa [MulAut.conj_apply] using this.symm
  have := (h t ht hto).conj c
  rwa [hc] at this

/-- from one root `z` of order `p ∥ |G|` to all elements of order `p` (Sylow + powers + conjugation) -/
theorem hoddT_all_of_base [Finite G] {p : Nat} (hp : p.Prime) (hdvd : p ∣ Nat.card G)
    (hnd : ¬ p ^ 2 ∣ Nat.card G) {z : G} (hz : orderOf z = p) (h : HOddT p z) :
    ∀ u : G, orderOf u = p → HOddT p u := by
  intro u hu
  obtain ⟨m, hm, hconj⟩ := exists_conj_pow_mem hp hdvd hnd hz (a := 1) (x := 1) (by simp)
    (List.range' 1 (p - 1)) (fun k hk hk0 => ⟨k, by
      rw [List.mem_range'_1]; omega, 0, hp.pos, by simp [Nat.mod_eq_of_lt hk]⟩) hu
  rw [List.mem_range'_1] at hm
  have hm0 : 0 < m := by omega
  have hmp : m < p := by have := hp.pos; omega
  obtain ⟨c, hc⟩ := isConj_iff.1 hconj
  have := (h.pow hp hz hm0 hmp).conj c
  rwa [hc] at this

/-- `k - 1` is prime to `p` when `k ≢ 1` -/
theorem coprime_pred_of_order {p N k : Nat} (hp : p.Prime) (hN : 1 < N) (hk0 : 0 < k)
    (hk : N ∣ orderOf (k : ZMod p)) : Nat.Coprime (k - 1) p := by
  haveI := Fact.mk hp
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hd
  have h1 : ((k - 1 : Nat) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  have h2 : (k : ZMod p) = 1 := by
    have : ((k - 1 : Nat) : ZMod p) = (k : ZMod p) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [this] at h1
    exact sub_eq_zero.1 h1
  rw [h2, orderOf_one] at hk
  exact absurd (Nat.le_of_dvd one_pos hk) (by omega)

/-- a subgroup whose order has the full 2-part of `G` contains a Sylow 2-subgroup of `G` -/
theorem exists_sylow_le_of_factorization [Finite G] (H : Subgroup G)
    (h : (Nat.card H).factorization 2 = (Nat.card G).factorization 2) :
    ∃ P : Sylow 2 G, (P : Subgroup G) ≤ H := by
  haveI : Finite H := inferInstance
  obtain ⟨Q⟩ := Sylow.nonempty (G := H) (p := 2)
  have hQ : Nat.card Q = 2 ^ (Nat.card H).factorization 2 := Sylow.card_eq_multiplicity Q
  have hQ' : IsPGroup 2 (Q.map H.subtype) := (Q.isPGroup').map _
  obtain ⟨P, hP⟩ := hQ'.exists_le_sylow
  have hPc : Nat.card P = 2 ^ (Nat.card G).factorization 2 := Sylow.card_eq_multiplicity P
  have hc : Nat.card (Q.map H.subtype) = 2 ^ (Nat.card G).factorization 2 := by
    rw [Subgroup.card_map_of_injective H.subtype_injective, hQ, h]
  have heq : Q.map H.subtype = (P : Subgroup G) :=
    Subgroup.eq_of_le_of_card_ge hP (by rw [hc]; exact hPc.le)
  exact ⟨P, by rw [← heq]; exact Subgroup.map_subtype_le _⟩

end CFSG.LeanEval.Ore
