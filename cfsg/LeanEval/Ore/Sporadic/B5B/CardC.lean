module

public import LeanEval.Ore.Sporadic.B5B.Defs
public import CFSG.Monster.B.Pinned.Primes.FiveRelations

/-!
# B5B: `p ∤ |C_B(zFive)|` from `FiveLift`

If `p` is a prime not dividing `|C(gz)| = 5^7·1209600` then `p` does not divide `|C_B(zFive)|`: an
element of order `p` of `C_B(zFive)` lifts to `ỹ ∈ C(tGmat)` of order `p`, which commutes with the
order-5 lift `z̃'` of `zFive` (the commutator lies in `ker π5 = ⟨tGmat⟩`, and orders force it to be trivial);
by `FiveLift`, `z̃'` is `Gmat`-conjugate to `gz^j`, and then `p ∣ |C(gz)|`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B.B5B

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal CFSG.Monster.Tri
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.Blueprint CFSG.Monster.B
  CFSG.LeanEval.Ore.BM
open CFSG.LeanEval.Ore.M.C5B CFSG.LeanEval.Ore.M.C5B.Gmat CFSG.LeanEval.Ore.M.L5B
open CFSG.Monster.B.Pinned (zFive)

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000

/-- If `a` commutes with `b`, so does every element of `⟨a⟩`. -/
theorem commute_of_mem_zpowers {G : Type*} [Group G] {a b c : G} (h : Commute a b)
    (hc : c ∈ Subgroup.zpowers a) : Commute c b := by
  obtain ⟨s, rfl⟩ := Subgroup.mem_zpowers_iff.1 hc
  exact h.zpow_left s

variable [Finite Gmat]

/-- an element of prime order `q ≠ 2` of the image lifts to an element of order `q` -/
theorem lift_prime_order {u : ↥(cent tGmat)} {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (h : orderOf (π5 u) = q) :
    ∃ v : ↥(cent tGmat), orderOf v = q ∧ π5 v ∈ Subgroup.zpowers (π5 u) ∧ π5 v ≠ 1 := by
  haveI : Finite ↥(cent tGmat) := inferInstance
  have hq1 : q ∣ orderOf u := h ▸ orderOf_map_dvd π5 u
  have hpos : 0 < orderOf u := orderOf_pos u
  have hker : u ^ q ∈ π5.ker := by
    rw [MonoidHom.mem_ker, map_pow, ← h, pow_orderOf_eq_one]
  have h2 := sq_eq_one_of_mem_ker hker
  have hN2 : orderOf u ∣ q * 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_mul]; exact h2)
  refine ⟨u ^ (orderOf u / q), orderOf_pow_orderOf_div hpos.ne' hq1, ?_, ?_⟩
  · rw [map_pow]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  · intro h1
    rw [map_pow] at h1
    obtain ⟨r, hr⟩ := hq1
    have hr0 : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · rw [h0] at hr; omega
      · exact h0
    have hdiv : orderOf u / q = r := by rw [hr]; exact Nat.mul_div_cancel_left r hq.pos
    have hd : orderOf (π5 u) ∣ orderOf u / q := orderOf_dvd_of_pow_eq_one h1
    rw [h, hdiv] at hd
    have hle : r ≤ 2 := Nat.le_of_dvd (by norm_num)
      (Nat.dvd_of_mul_dvd_mul_left hq.pos (hr ▸ hN2 : q * r ∣ q * 2))
    have := Nat.le_of_dvd hr0 hd
    have := hq.two_le
    have := Nat.lt_of_le_of_ne hq.two_le (Ne.symm hq2)
    omega

/-- an element of prime order `p ≠ 2` of `C_B(zFive)` gives (via `FiveLift`) an element `yt` of order `p`
of `C(tGmat)` and `m ∈ Gmat` such that `m yt m⁻¹` and `m tGmat m⁻¹` commute with `gz` -/
theorem lift_data (hFL : FiveLift) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hdvd : p ∣ Nat.card (Subgroup.centralizer ({zFive} : Set NativeSporadic.B))) :
    ∃ (m : Gmat) (yt : ↥(cent tGmat)), orderOf yt = p ∧
      gz * (m * (yt : Gmat) * m⁻¹) = (m * (yt : Gmat) * m⁻¹) * gz ∧
      gz * (m * tGmat * m⁻¹) = (m * tGmat * m⁻¹) * gz := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Finite NativeSporadic.B := CFSG.Monster.B.Pinned.finite_B
  have hz5 : orderOf zFive = 5 := CFSG.Monster.B.Pinned.orderOf_zFive
  -- an element of order `p` in `C_B(zFive)`
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' p hdvd
  have hyo : orderOf (y : NativeSporadic.B) = p := by rw [Subgroup.orderOf_coe]; exact hy
  have hyc : zFive * (y : NativeSporadic.B) = (y : NativeSporadic.B) * zFive := by
    exact Subgroup.mem_centralizer_iff.1 y.2 zFive (Set.mem_singleton _)
  obtain ⟨u0, hu0⟩ := π5_surj y.1
  obtain ⟨yt, hyto, hytmem, -⟩ := lift_prime_order hp hp2 (u := u0) (by rw [hu0]; exact hyo)
  -- the order-5 lift of `zFive`
  obtain ⟨z0, hz0⟩ := π5_surj zFive
  obtain ⟨zt, hzto, hztmem, hztne⟩ := lift_prime_order (u := z0) (q := 5) (by norm_num)
    (by norm_num) (by rw [hz0]; exact hz5)
  rw [hz0] at hztmem
  -- `π5 yt` commutes with `zFive`
  have hycomm : Commute (π5 yt) zFive := by
    rw [hu0] at hytmem
    have h1 : Commute (y : NativeSporadic.B) zFive := hyc.symm
    with_reducible_and_instances exact commute_of_mem_zpowers (G := NativeSporadic.B) h1 hytmem
  have hycz : Commute (π5 yt) (π5 zt) := by
    with_reducible_and_instances exact
      (commute_of_mem_zpowers (G := NativeSporadic.B) hycomm.symm hztmem).symm
  -- the commutator lies in the kernel, hence is trivial
  set a : ↥(cent tGmat) := yt * zt * yt⁻¹ * zt⁻¹ with ha
  have hak : a ∈ π5.ker := by
    rw [MonoidHom.mem_ker, ha]
    simp only [map_mul, map_inv]
    rw [hycz.eq]; group
  have hcz : Commute a zt := mem_ker_commute hak
  have hzt5 : zt ^ 5 = 1 := by rw [← hzto]; exact pow_orderOf_eq_one zt
  have e : yt * zt * yt⁻¹ = a * zt := by rw [ha]; group
  have h5 : (a * zt) ^ 5 = 1 := by
    rw [← e]
    have : yt * zt * yt⁻¹ = (MulAut.conj yt) zt := by simp [MulAut.conj_apply]
    rw [this, ← map_pow, hzt5, map_one]
  have ha5 : a ^ 5 = 1 := by
    rw [hcz.mul_pow, hzt5, mul_one] at h5; exact h5
  have ha1 : a = 1 := eq_one_of_ker_pow5 hak ha5
  have hcomm_t : yt * zt = zt * yt := by
    rw [ha1, one_mul] at e
    rw [mul_inv_eq_iff_eq_mul] at e
    exact e
  -- `FiveLift`
  have hzo : orderOf (zt : Gmat) = 5 := by rw [Subgroup.orderOf_coe]; exact hzto
  obtain ⟨m, j, hj, hmz⟩ := hFL (zt : Gmat) zt.2 hzo (by simpa using hztmem)
  have hX : gz ^ j * (m * (yt : Gmat) * m⁻¹) = (m * (yt : Gmat) * m⁻¹) * gz ^ j := by
    rw [← hmz]
    have h := congrArg (fun w : ↥(cent tGmat) => (w : Gmat)) hcomm_t
    simp only [Subgroup.coe_mul] at h
    calc m * (zt : Gmat) * m⁻¹ * (m * (yt : Gmat) * m⁻¹)
        = m * ((zt : Gmat) * (yt : Gmat)) * m⁻¹ := by group
      _ = m * ((yt : Gmat) * (zt : Gmat)) * m⁻¹ := by rw [h]
      _ = m * (yt : Gmat) * m⁻¹ * (m * (zt : Gmat) * m⁻¹) := by group
  have hXg := gz_comm_of_pow hj hX
  have hzt_t : (zt : Gmat) * tGmat = tGmat * (zt : Gmat) := by
    have := Subgroup.mem_centralizer_iff.1 zt.2 tGmat (Set.mem_singleton _)
    exact this.symm
  have hgt : gz ^ j * (m * tGmat * m⁻¹) = (m * tGmat * m⁻¹) * gz ^ j := by
    rw [← hmz]
    calc m * (zt : Gmat) * m⁻¹ * (m * tGmat * m⁻¹) = m * ((zt : Gmat) * tGmat) * m⁻¹ := by group
      _ = m * (tGmat * (zt : Gmat)) * m⁻¹ := by rw [hzt_t]
      _ = m * tGmat * m⁻¹ * (m * (zt : Gmat) * m⁻¹) := by group
  exact ⟨m, yt, hyto, hXg, gz_comm_of_pow hj hgt⟩

/-- A prime `p ∤ 5^7 · 1209600` does not divide `|C_B(zFive)|` (given `FiveLift`). -/
theorem not_dvd_card_C_B_zFive (hFL : FiveLift)
    (hcardz : Nat.card (Subgroup.centralizer ({gz} : Set Gmat)) = 5 ^ 7 * 1209600)
    {p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ 5 ^ 7 * 1209600) :
    ¬ p ∣ Nat.card (Subgroup.centralizer ({zFive} : Set NativeSporadic.B)) := by
  intro hdvd
  have hp2 : p ≠ 2 := by rintro rfl; exact hnd (by norm_num)
  obtain ⟨m, yt, hyto, hXg, -⟩ := lift_data hFL hp hp2 hdvd
  have hXo : orderOf (m * (yt : Gmat) * m⁻¹) = p := by
    have := MulEquiv.orderOf_eq (MulAut.conj m) (yt : Gmat)
    simp only [MulAut.conj_apply] at this
    rw [this, Subgroup.orderOf_coe]; exact hyto
  have hmem : (m * (yt : Gmat) * m⁻¹) ∈ Subgroup.centralizer ({gz} : Set Gmat) :=
    Subgroup.mem_centralizer_iff.2 (fun h hh => by rw [Set.mem_singleton_iff.1 hh]; exact hXg)
  have hdv : p ∣ Nat.card (Subgroup.centralizer ({gz} : Set Gmat)) := by
    have := Subgroup.orderOf_dvd_natCard (Subgroup.centralizer ({gz} : Set Gmat)) hmem
    rwa [hXo] at this
  rw [hcardz] at hdv
  exact hnd hdv

end CFSG.LeanEval.Ore.M.C5B.B5B
