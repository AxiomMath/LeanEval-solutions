module

public import LeanEval.Ore.Sporadic.MLoc.G27.Core
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThreeBCensus
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThreeBFinal

/-!
# H_27b: Sylow reductions for 3-elements

* every 3-element of `Gmat` is conjugate into `tbL` (`tbL` contains a Sylow 3-subgroup of `Gmat`);
* an element of order 27 of `tbL` has image of order 9 under `rhoL`: `rhoL g ^ 3 ≠ 1`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.G27

open scoped Pointwise

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
open CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Monster.Generated

theorem exists_conj_mem_sylow_pgroup {H : Type*} [Group H] [Finite H] {p : ℕ} [Fact p.Prime]
    (P : Sylow p H) {s : H} (hs : IsPGroup p (Subgroup.zpowers s)) :
    ∃ g : H, g * s * g⁻¹ ∈ (P : Subgroup H) := by
  obtain ⟨R, hR⟩ := hs.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H R P
  refine ⟨g, ?_⟩
  have h1 : s ∈ (R : Subgroup H) := hR (Subgroup.mem_zpowers s)
  have h2 := Subgroup.smul_mem_pointwise_smul s (MulAut.conj g) (R : Subgroup H) h1
  have h3 : ((g • R : Sylow p H) : Subgroup H) = MulAut.conj g • (R : Subgroup H) := rfl
  rw [← h3, hg] at h2
  simpa [MulAut.smul_def] using h2

theorem isPGroup_zpowers_of_pow {G : Type*} [Group G] [Finite G] {y : G} {k : ℕ}
    (h : y ^ (3 ^ k) = 1) : IsPGroup 3 (Subgroup.zpowers y) := by
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 (orderOf_dvd_of_pow_eq_one h)
  exact IsPGroup.of_card (n := j) (by rw [Nat.card_zpowers, hj])

theorem exists_conj_mem_tbL_pgroup (h : SylFact) {x : Gmat}
    (hx : IsPGroup 3 (Subgroup.zpowers x)) : ∃ g : Gmat, g * x * g⁻¹ ∈ tbL := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  obtain ⟨P⟩ : Nonempty (Sylow 3 tbL) := inferInstance
  have hPcard : Nat.card (P : Subgroup tbL) = 3 ^ 20 := by
    rw [P.card_eq_multiplicity, factorization_tbL h]
  have hP'card : Nat.card ((P : Subgroup tbL).map tbL.subtype) = 3 ^ 20 := by
    rw [Subgroup.card_map_of_injective Subtype.val_injective, hPcard]
  let S : Sylow 3 Gmat :=
    Sylow.ofCard ((P : Subgroup tbL).map tbL.subtype) (by rw [hP'card, factorization_Gmat])
  obtain ⟨g, hg⟩ := exists_conj_mem_sylow_pgroup S hx
  refine ⟨g, ?_⟩
  obtain ⟨y, -, hy⟩ := Subgroup.mem_map.1 hg
  rw [← hy]
  exact y.2

/-- an element of order 27 of `tbL` does not have `rhoL`-image of order dividing 3 -/
theorem rho_cube_ne (h : SylFact) {g : tbL} (hg : orderOf g = 27) : (rhoL g) ^ 3 ≠ 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro h3
  have hk : g ^ 3 ∈ rhoL.ker := by rw [MonoidHom.mem_ker, map_pow, h3]
  have hord : orderOf (g ^ 3) = 9 := by
    rw [orderOf_pow_of_dvd (by norm_num) (by rw [hg]; norm_num), hg]
  have hP : IsPGroup 3 (Subgroup.zpowers (g ^ 3)) :=
    IsPGroup.of_card (n := 2) (by rw [Nat.card_zpowers, hord]; norm_num)
  have hPK : Subgroup.zpowers (g ^ 3) ≤ rhoL.ker := by
    rw [Subgroup.zpowers_le]; exact hk
  have hQ := le_QQ_of_le_ker h hP hPK (Subgroup.mem_zpowers (g ^ 3))
  rw [Subgroup.mem_subgroupOf] at hQ
  obtain ⟨x, hx⟩ := exists_nf_of_mem hQ
  have h9 : g ^ 9 = 1 := by
    apply Subtype.ext
    have e : ((g ^ 3 : tbL) : Gmat) = tbSys.nf x := hx
    have : ((g ^ 9 : tbL) : Gmat) = ((g ^ 3 : tbL) : Gmat) ^ 3 := by
      rw [← Subgroup.coe_pow, ← pow_mul]
    rw [this, e, Sys.nf_pow_three tbSys_good]; rfl
  have := orderOf_dvd_of_pow_eq_one h9
  rw [hg] at this
  omega

end CFSG.LeanEval.Ore.M.G27
