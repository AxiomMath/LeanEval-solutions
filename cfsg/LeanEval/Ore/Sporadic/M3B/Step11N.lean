module

public import LeanEval.Ore.Sporadic.M3B.Step11M
public import LeanEval.Ore.Sporadic.M12H3.ThreeCentGen

/-!
# M-3B P17, part 2: discharging `hdat` and replacing `hHx` by `hHx_ge`

* `tbw_mem_conjK`: `tbw ∈ g M12 g⁻¹` (it lies in `C(x) = ⟨x⟩ K` and has order 3).
* `hdat_of`: `|K ∩ C(tbw)| ∈ {54, 36}` via `M12H3.three_cent_of_mulEquiv`.
* `hHx_of`: `594 ≤ |H0 ∩ C(x)|` gives `|H0 ∩ C(x)| = 11·54`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

open CFSG.HardMathSupport.Dickson.BMRows.M11 CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.AGLEmbedding.Norton.Gen11 CFSG.Monster.Generated CFSG.Monster.Existence
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterEleven
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterElevenLocal
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

theorem tbw_mem_conjK {x : Gmat} (hxH : x ∈ H0) {K : Subgroup Gmat} (hKx : K ≤ Subgroup.centralizer {x})
    (hx : orderOf x = 11)
    (hdec : ∀ y ∈ Subgroup.centralizer {x}, ∃ i : ℕ, ∃ k ∈ K, y = x ^ i * k) : tbw ∈ K := by
  have hct : tbw ∈ Subgroup.centralizer {x} := by
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff.mp hh]
    exact (Subgroup.mem_centralizer_iff.mp (H0_le_C hxH) tbw (Set.mem_singleton _)).symm
  obtain ⟨i, k, hk, hik⟩ := hdec _ hct
  have hcom : Commute (x ^ i) k :=
    Commute.pow_left (show Commute x k from Subgroup.mem_centralizer_iff.mp (hKx hk) x (Set.mem_singleton _)) i
  have h11 : tbw ^ 11 = k ^ 11 := by
    rw [hik, hcom.mul_pow, ← pow_mul, mul_comm i 11, pow_mul, ← hx, pow_orderOf_eq_one, one_pow,
      one_mul]
  have h3 : tbw ^ 3 = 1 := by rw [← tbCommData.orderOf_z]; exact pow_orderOf_eq_one _
  have : tbw = (k ^ 11)⁻¹ := by
    rw [← h11]
    have : tbw ^ 12 = 1 := by rw [show 12 = 3 * 4 by norm_num, pow_mul, h3, one_pow]
    rw [eq_inv_iff_mul_eq_one, ← pow_succ']; exact this
  rw [this]; exact K.inv_mem (K.pow_mem hk _)

theorem hdat_of {x g : Gmat} {j : ℕ} (hgj : x = g * gw gen11W0 ^ j * g⁻¹) (hxH : x ∈ H0)
    (hx : orderOf x = 11) (hne : gw gen11W0 ^ j ≠ 1) :
    Nat.card ↥(conjK g ⊓ Subgroup.centralizer {tbw}) = 54 ∨
      Nat.card ↥(conjK g ⊓ Subgroup.centralizer {tbw}) = 36 := by
  obtain ⟨-, hKc, hdec⟩ := conjK_struct hgj hne
  have hK := tbw_mem_conjK hxH hKc hx hdec
  let e : conjK g ≃* CFSG.Blueprint.NativeSporadic.M12 :=
    ((MulEquiv.subgroupMap (MulAut.conj g) m12K).symm).trans
      (Classical.choice nonempty_m12K_mulEquiv_native)
  exact CFSG.LeanEval.Ore.M12H3.three_cent_of_mulEquiv (conjK g) e tbw hK tbCommData.orderOf_z

/-- `|H0 ∩ C(x)| ≤ 11·54`, hence `= 11·54` given `≥`. -/
theorem hHx_of {x g : Gmat} {j : ℕ} (hgj : x = g * gw gen11W0 ^ j * g⁻¹) (hxH : x ∈ H0)
    (hx : orderOf x = 11) (hne : gw gen11W0 ^ j ≠ 1)
    (hge : 11 * 54 ≤ Nat.card ↥(H0 ⊓ Subgroup.centralizer {x})) :
    Nat.card ↥(H0 ⊓ Subgroup.centralizer {x}) = 11 * 54 := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  obtain ⟨hxK, hKc, hdec⟩ := conjK_struct hgj hne
  have hp : (11 : ℕ).Prime := by norm_num
  have hxc : x ∈ Subgroup.centralizer {x} := Subgroup.mem_centralizer_iff.mpr (by simp)
  have hD : Nat.card ↥(H0 ⊓ Subgroup.centralizer {x}) =
      11 * Nat.card ↥(conjK g ⊓ (H0 ⊓ Subgroup.centralizer {x})) := by
    refine card_eq_mul_of_prod hp hx ⟨hxH, hxc⟩ hxK hKc ?_
    rintro y ⟨hyH, hyc⟩
    obtain ⟨i, k, hk, rfl⟩ := hdec y hyc
    refine ⟨i, k, ⟨hk, ?_, hKc hk⟩, rfl⟩
    have hxi : x ^ i ∈ H0 ⊓ Subgroup.centralizer {x} := ⟨H0.pow_mem hxH _, Subgroup.pow_mem _ hxc _⟩
    have := (H0 ⊓ Subgroup.centralizer {x}).mul_mem ((H0 ⊓ Subgroup.centralizer {x}).inv_mem hxi)
      (show x ^ i * k ∈ H0 ⊓ Subgroup.centralizer {x} from ⟨hyH, hyc⟩)
    simpa using this.1
  have hle : Nat.card ↥(conjK g ⊓ (H0 ⊓ Subgroup.centralizer {x})) ≤
      Nat.card ↥(conjK g ⊓ Subgroup.centralizer {tbw}) := by
    refine Nat.card_mono (Set.toFinite _) ?_
    rintro y ⟨hyK, hyH, -⟩
    exact ⟨hyK, H0_le_C hyH⟩
  have h54 : Nat.card ↥(conjK g ⊓ Subgroup.centralizer {tbw}) ≤ 54 := by
    rcases hdat_of hgj hxH hx hne with h | h <;> omega
  omega

-- kernel-checked certificate check by `decide`/`simp` over large literal matrix data; default budget too small.
set_option maxHeartbeats 1000000 in
/-- **P17**, with `hdat` discharged (M12 class data) and `hHx` weakened to `≥`.
Leaves: `hHx_ge`, `hrat`. -/
theorem h11_of' (hker : rhoH0.ker = QQ.subgroupOf H0)
    (hcard : Nat.card rhoH0.range = 2 * 448345497600)
    (hHx_ge : ∀ x ∈ H0, orderOf x = 11 → 11 * 54 ≤ Nat.card ↥(H0 ⊓ Subgroup.centralizer {x}))
    (hrat : ∀ x ∈ H0, orderOf x = 11 → ∀ k : ℤ, ¬ (11 : ℤ) ∣ k → ∃ h ∈ H0, h * x * h⁻¹ = x ^ k) :
    11 ∣ H0.relIndex (Subgroup.centralizer {tbw}) - 1 := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have hcardH := card_H0_of hker hcard
  have h11dvd : 11 ∣ Nat.card H0 := by rw [hcardH]; norm_num [suzOrd]
  obtain ⟨x0, hx0⟩ := exists_prime_orderOf_dvd_card' (G := H0) 11 h11dvd
  have hx : orderOf (x0 : Gmat) = 11 := (Subgroup.orderOf_coe x0).trans hx0
  have hxH : (x0 : Gmat) ∈ H0 := x0.2
  obtain ⟨g, j, hgj, hne⟩ := exists_conj_pow_x11 hx
  obtain ⟨hxK, hKc, hdec⟩ := conjK_struct hgj hne
  exact step11 hx H0_le_C hxH hxK hKc hdec (hdat_of hgj hxH hx hne)
    (hHx_of hgj hxH hx hne (hHx_ge _ hxH hx)) (hrat _ hxH hx)
    (by rw [hcardH]; norm_num [suzOrd])

end CFSG.LeanEval.Ore.M3B
