module

public import CFSG.Sporadic.HS

/-!
# P5A-0: `|C(t)| = 10 |HS|` from an element of order 14

`E ≤ C(t)`, `E ≃* HS`, `t` of order 5, `|C(t)| < 665280000`, and some `q ∈ C(t)` of order 14, while
`E` (≅ `HS`) has no element of order 14 (transported from `HS_orderOf_ne_14`). Then `|C(t)| = 443520000`.
-/

public section

namespace CFSG.LeanEval.Ore.P5A

open CFSG.Blueprint.NativeSporadic

theorem center_eq_bot_of_hs_sub {E : Type*} [Group E] [Finite E] (eE : E ≃* HS) :
    Subgroup.center E = ⊥ := by
  haveI : IsSimpleGroup E := @MulEquiv.isSimpleGroup _ _ HS _ CFSG.Sporadic.HS.isSimpleGroup_HS eE
  have hcard : Nat.card E = 44352000 := by
    rw [Nat.card_congr eE.toEquiv]; exact CFSG.Sporadic.HS.card_HS
  rcases (Subgroup.center E).normal_of_characteristic.eq_bot_or_eq_top with h | h
  · exact h
  · exfalso
    letI : CommGroup E := { (inferInstance : Group E) with
      mul_comm := fun a b => (Subgroup.mem_center_iff.1 (h ▸ Subgroup.mem_top a) b).symm }
    have hp := IsSimpleGroup.prime_card (α := E)
    rw [hcard] at hp
    norm_num at hp

theorem card_centralizer_of_order_fourteen {Q : Type} [Group Q] [Finite Q] {t : Q}
    (ht5 : orderOf t = 5) {E : Subgroup Q} (hEC : E ≤ Subgroup.centralizer ({t} : Set Q))
    (eE : ↥E ≃* HS) (hC : Nat.card ↥(Subgroup.centralizer ({t} : Set Q)) < 665280000)
    {q : Q} (hq : q ∈ Subgroup.centralizer ({t} : Set Q)) (hq14 : orderOf q = 14)
    (hE14 : ∀ x : ↥E, orderOf x ≠ 14) :
    Nat.card ↥(Subgroup.centralizer ({t} : Set Q)) = 443520000 := by
  have hcard : Nat.card ↥E = 44352000 := by
    rw [Nat.card_congr eE.toEquiv]; exact CFSG.Sporadic.HS.card_HS
  have hZ : Subgroup.center ↥E = ⊥ := center_eq_bot_of_hs_sub eE
  have ht : t ^ 5 = 1 := by
    have := pow_orderOf_eq_one t
    rwa [ht5] at this
  have hct : ∀ e ∈ E, Commute e t := fun e he => Subgroup.mem_centralizer_singleton_iff.1 (hEC he)
  set Z := Subgroup.zpowers t with hZdef
  have hcomm : ∀ (z : ↥Z) (e : ↥E), Commute (z : Q) (e : Q) := by
    rintro ⟨z, hz⟩ ⟨e, he⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
    exact ((hct e he).zpow_right k).symm
  let φ : ↥Z × ↥E →* Q := MonoidHom.noncommCoprod Z.subtype E.subtype hcomm
  have hφ : ∀ z e, φ (z, e) = (z : Q) * e := fun z e =>
    MonoidHom.noncommCoprod_apply _ _ _ _
  have hinj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    rintro ⟨z, e⟩ hze
    rw [MonoidHom.mem_ker, hφ] at hze
    have hzE : (z : Q) ∈ E := by
      have : (z : Q) = ((e⁻¹ : ↥E) : Q) := eq_inv_of_mul_eq_one_left hze
      rw [this]; exact (e⁻¹).2
    have hc : (⟨z, hzE⟩ : ↥E) ∈ Subgroup.center ↥E := by
      rw [Subgroup.mem_center_iff]
      intro g
      apply Subtype.ext
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 z.2
      show (g : Q) * z = z * g
      rw [← hk]
      exact ((hct g g.2).zpow_right k).eq
    rw [hZ, Subgroup.mem_bot] at hc
    have hz1 : (z : Q) = 1 := congrArg Subtype.val hc
    have hz1' : z = 1 := Subtype.ext hz1
    subst hz1'
    have : e = 1 := by simpa using hze
    subst this
    exact Subgroup.mem_bot.2 rfl
  set K := φ.range with hKdef
  have hKcard : Nat.card K = 5 * 44352000 := by
    rw [Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv.symm, Nat.card_prod, hcard,
      hZdef, Nat.card_zpowers, ht5]
  have hKC : K ≤ Subgroup.centralizer ({t} : Set Q) := by
    rintro x ⟨⟨z, e⟩, rfl⟩
    rw [hφ]
    refine Subgroup.mul_mem _ ?_ (hEC e.2)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 z.2
    rw [Subgroup.mem_centralizer_singleton_iff, ← hk]
    exact (Commute.self_zpow t k).eq.symm
  have hqK : q ∉ K := by
    rintro ⟨⟨z, e⟩, hqe⟩
    rw [hφ] at hqe
    have hz5 : (z : Q) ^ 5 = 1 := by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 z.2
      rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ht, one_zpow]
    have hq5 : q ^ 5 = ((e ^ 5 : ↥E) : Q) := by
      rw [← hqe, (hcomm z e).mul_pow, hz5, one_mul]; rfl
    have hord : orderOf (q ^ 5) = 14 := by
      rw [Nat.Coprime.orderOf_pow (by rw [hq14]; norm_num), hq14]
    have h2 : orderOf ((e ^ 5 : ↥E) : Q) = orderOf (e ^ 5) := Subgroup.orderOf_coe _
    exact hE14 (e ^ 5) (by rw [← h2, ← hq5]; exact hord)
  obtain ⟨m, hm⟩ := Subgroup.card_dvd_of_le hKC
  have hpos : 0 < Nat.card ↥(Subgroup.centralizer ({t} : Set Q)) := Nat.card_pos
  rw [hKcard] at hm
  have hm3 : m < 3 := by omega
  have hm0 : m ≠ 0 := by rintro rfl; omega
  have hm1 : m ≠ 1 := by
    rintro rfl
    have : K = Subgroup.centralizer ({t} : Set Q) :=
      Subgroup.eq_of_le_of_card_ge hKC (by omega)
    exact hqK (this ▸ hq)
  have : m = 2 := by omega
  subst this
  omega

end CFSG.LeanEval.Ore.P5A
