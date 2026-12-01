module

public import LeanEval.Ore.Sporadic.M3B.L3B.LeafDefs
public import LeanEval.Ore.Sporadic.M3B.Rho
public import LeanEval.Ore.Sporadic.M3B.L3B.QExp
public import LeanEval.Ore.Sporadic.M3B.L3B.Rho39Data
public import LeanEval.Ore.Sporadic.M3B.L3B.Rho39Syl
public import LeanEval.Ore.Sporadic.M3B.OrderA.UbFinal

/-!
# M-3B leaf `leaf_HJ13`

`HJ13` (`L3B/X9Inst.lean`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B in
/-- **Suz-side input** (a, sorried): in the image `ρ(H0) ≤ GL₁₂(𝔽₃)` (a copy of `2.Suz`),
no element of order 3 commutes with an element of order 13 (`Suz` has no elements of order 39:
`C(13A) = C(13B) = 13`; equivalently an order-13 element acts on `𝔽₃¹²` as `𝔽₃[x]/(Φ₁₃)` and its
centraliser in `GL₁₂(3)` is `(𝔽₂₇ˣ)⁴`, of order prime to 3). -/
theorem rho_no_39 : ∀ y ∈ rhoH0.range, ∀ A ∈ rhoH0.range, orderOf y = 13 → orderOf A = 3 →
    A * y ≠ y * A := by
  intro y hy A hA hy13 hA3 hcomm
  haveI : Finite rhoH0.range := inferInstance
  have hy0 : y0 ∈ rhoH0.range := by
    have := gen_mem_range
    have h1 := this gen1 (Set.mem_insert _ _)
    have h2 := this gen2 (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have h3 := this gen3 (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem h1 h3) h2) h2) h3) h1
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have hcard : Nat.card rhoH0.range = 13 * (2 * 448345497600 / 13) := by
    rw [CFSG.LeanEval.Ore.M3B.card_rhoH0_range]
  have hm : ¬ 13 ∣ (2 * 448345497600 / 13) := by norm_num
  obtain ⟨g, hg⟩ := CFSG.LeanEval.Ore.M3B.exists_conj_mem_zpowers hcard hm
    (x := (⟨y0, hy0⟩ : rhoH0.range)) (y := (⟨y, hy⟩ : rhoH0.range))
    (by rw [← Subgroup.orderOf_coe]; exact orderOf_y0)
    (by rw [← Subgroup.orderOf_coe]; exact hy13)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hg
  have hk' : y0 ^ k = (g : GL (Fin 12) (ZMod 3)) * y * (g : GL (Fin 12) (ZMod 3))⁻¹ := by
    have := congrArg (fun z : rhoH0.range => (z : GL (Fin 12) (ZMod 3))) hk
    simpa using this
  generalize (g : GL (Fin 12) (ZMod 3)) = gg at hk'
  have hord : orderOf (gg * y * gg⁻¹) = 13 := by
    rw [← hy13]
    exact orderOf_injective (MulAut.conj gg).toMonoidHom (MulAut.conj gg).injective y
  have hcomm' : (gg * A * gg⁻¹) * (gg * y * gg⁻¹) = (gg * y * gg⁻¹) * (gg * A * gg⁻¹) := by
    have : gg * (A * y) * gg⁻¹ = gg * (y * A) * gg⁻¹ := by rw [hcomm]
    simpa [mul_assoc] using this
  have hzp : Subgroup.zpowers (gg * y * gg⁻¹) = Subgroup.zpowers y0 := by
    refine Subgroup.eq_of_le_of_card_ge ?_ ?_
    · rw [Subgroup.zpowers_le, ← hk']; exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers y0) _
    · rw [Nat.card_zpowers, Nat.card_zpowers, hord, orderOf_y0]
  have hy0mem : y0 ∈ Subgroup.zpowers (gg * y * gg⁻¹) := by rw [hzp]; exact Subgroup.mem_zpowers y0
  have hcent : y0 ∈ Subgroup.centralizer {gg * A * gg⁻¹} := by
    have h1 : (gg * y * gg⁻¹) ∈ Subgroup.centralizer {gg * A * gg⁻¹} := by
      rw [Subgroup.mem_centralizer_iff]
      intro h hh; rw [Set.mem_singleton_iff] at hh; subst hh; exact hcomm'
    exact (Subgroup.zpowers_le.mpr h1) hy0mem
  have hc2 : (gg * A * gg⁻¹) * y0 = y0 * (gg * A * gg⁻¹) :=
    Subgroup.mem_centralizer_iff.mp hcent _ (Set.mem_singleton _)
  have hA3' : (gg * A * gg⁻¹) ^ 3 = 1 := by
    have hA3a : A ^ 3 = 1 := by
      have := pow_orderOf_eq_one A
      rwa [hA3] at this
    rw [conj_pow, hA3a, mul_one, mul_inv_cancel]
  have h1 := y0_cent _ hc2 hA3'
  have : A = 1 := by
    have := congrArg (fun z => gg⁻¹ * z * gg) h1
    simpa [mul_assoc] using this
  rw [this, orderOf_one] at hA3
  omega

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B in
/-- `HJ13` from the kernel description `ker ρ = Q` (`MainIn.hker`) and `rho_no_39`. -/
theorem hj13_of_ker (hker : rhoH0.ker = QQ.subgroupOf H0) : HJ13 := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  intro u hu ho hu3 hdvd
  have hker' : ∀ g : H0, rhoH0 g = 1 → (g : Gmat) ∈ QQ := fun g h =>
    Subgroup.mem_subgroupOf.mp (hker ▸ MonoidHom.mem_ker.mpr h)
  have hker'' : ∀ g : H0, (g : Gmat) ∈ QQ → rhoH0 g = 1 := fun g h =>
    MonoidHom.mem_ker.mp (hker ▸ Subgroup.mem_subgroupOf.mpr h)
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := ↥(H0 ⊓ Subgroup.centralizer {u})) 13 hdvd
  have hyc : u * (y : Gmat) = (y : Gmat) * u := (Subgroup.mem_centralizer_iff.mp y.2.2) u rfl
  let y' : H0 := ⟨y.1, y.2.1⟩
  let u' : H0 := ⟨u, hu⟩
  have hy' : orderOf y' = 13 := by
    rw [← hy, ← Subgroup.orderOf_coe y', ← Subgroup.orderOf_coe y]
  have hu' : orderOf u' = 9 := by rw [← ho, ← Subgroup.orderOf_coe u']
  have hQ3 : ∀ g : Gmat, g ∈ QQ → g ^ 3 = 1 := QQ_pow3
  have hu3' : (u' ^ 3 : H0) ∈ QQ.subgroupOf H0 := by
    rw [Subgroup.mem_subgroupOf]
    exact (Subgroup.zpowers_le.mpr tbw_mem) hu3
  have hρu3 : rhoH0 u' ^ 3 = 1 := by
    rw [← map_pow]
    have h : u' ^ 3 ∈ rhoH0.ker := by rw [hker]; exact hu3'
    exact MonoidHom.mem_ker.mp h
  have hρu : orderOf (rhoH0 u') = 3 := by
    apply orderOf_eq_prime hρu3
    intro h1
    have hm : (u : Gmat) ∈ QQ := hker' u' h1
    have := orderOf_dvd_of_pow_eq_one (hQ3 u hm)
    rw [ho] at this; omega
  have hρy : orderOf (rhoH0 y') = 13 := by
    apply orderOf_eq_prime
    · rw [← map_pow, ← hy', pow_orderOf_eq_one, map_one]
    · intro h1
      have hm : (y : Gmat) ∈ QQ := hker' y' h1
      have := orderOf_dvd_of_pow_eq_one (hQ3 _ hm)
      rw [Subgroup.orderOf_coe, hy] at this; omega
  refine rho_no_39 _ ⟨y', rfl⟩ _ ⟨u', rfl⟩ hρy hρu ?_
  rw [← map_mul, ← map_mul]
  exact congrArg rhoH0 (Subtype.ext hyc)

end CFSG.LeanEval.Ore.M
