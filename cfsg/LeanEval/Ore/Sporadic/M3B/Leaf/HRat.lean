module

public import LeanEval.Ore.Sporadic.M3B.Rho
public import LeanEval.Ore.Sporadic.M3B.BridgeHolds
public import LeanEval.Ore.Sporadic.M3B.MainFinal
public import LeanEval.Ore.Sporadic.M3B.KerQ.Inst2
public import LeanEval.Ore.Sporadic.M3B.OrderA.UbFinal
public import LeanEval.Ore.Sporadic.M3B.Leaf.Hlift
public import LeanEval.Ore.Sporadic.M3B.Leaf.HP13
public import LeanEval.Ore.Sporadic.M3B.Leaf.HRatGen
public import LeanEval.Ore.Sporadic.M3B.Leaf.HRatData

/-!
# M-3B leaf `leaf_hrat`

Order-11 elements of `H0` are rational in `H0` (input of `h11_of'`).

Proof: `|ρ(H0)| = 2|Suz|` has 11-part `11`, and an explicit order-11 element `x₀` of `ρ(H0)` has a
normaliser element acting as `x₀ ↦ x₀ ^ 2` (a primitive root mod `11`; `Leaf/HRatData`), so by
Sylow `ρ(x)` is rational in `ρ(H0)`.  Lifting to `H0` and using `ker ρ = Q` (a 3-group), the
conjugate `h x h⁻¹` and `x ^ k` generate the same Sylow 11-subgroup of the preimage of `⟨ρ x⟩`,
whence the claim.
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Monster.Generated CFSG.Monster.B.Pinned

theorem primroot_two (k : ℤ) (hk : ¬ (11 : ℤ) ∣ k) : ∃ j : ℕ, (11 : ℤ) ∣ 2 ^ j - k := by
  have key : ∀ r : Fin 11, r ≠ 0 → ∃ j : Fin 10, (2 ^ (j : ℕ) : ℤ) % 11 = (r : ℕ) := by decide
  have h0 : (k % 11).toNat < 11 := by omega
  obtain ⟨j, hj⟩ := key ⟨(k % 11).toNat, h0⟩ (by
    intro h
    apply hk
    have : (k % 11).toNat = 0 := by simpa [Fin.ext_iff] using h
    omega)
  refine ⟨j, ?_⟩
  simp only at hj
  have : (k % 11).toNat = k % 11 := by omega
  rw [this] at hj
  omega

-- kernel-checked certificate check by `decide`/`simp` over large literal matrix data; default budget too small.
set_option maxHeartbeats 2000000 in
/-- Order-11 elements of `H0` are rational in `H0` (input of `h11_of'`). -/
theorem leaf_hrat :
    ∀ x ∈ H0, orderOf x = 11 → ∀ k : ℤ, ¬ (11 : ℤ) ∣ k →
      ∃ h ∈ H0, h * x * h⁻¹ = x ^ k := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have hcard := card_rhoH0_range
  have hker := KerQ.ker_rhoH0 bridge_holds hcard leaf_hlift leaf_hP13
  have hcardH := card_H0_of hker hcard
  intro x hxH hx k hk
  set xH : H0 := ⟨x, hxH⟩ with hxHdef
  have hxo : orderOf xH = 11 := (Subgroup.orderOf_mk x hxH).trans hx
  -- `ρ x` has order 11
  have hρ1 : rhoH0 xH ≠ 1 := by
    intro h1
    have hmem : xH ∈ rhoH0.ker := h1
    have hk3 : Nat.card rhoH0.ker = 3 ^ 13 := by
      rw [hker, Nat.card_congr (Subgroup.subgroupOfEquivOfLe QQ_le_H0).toEquiv, card_QQ]
    have h1 : orderOf (⟨xH, hmem⟩ : rhoH0.ker) ∣ 3 ^ 13 := hk3 ▸ orderOf_dvd_natCard _
    rw [Subgroup.orderOf_mk, hxo] at h1
    have := (Nat.Prime.dvd_of_dvd_pow (by norm_num) h1)
    omega
  have hρo : orderOf (rhoH0 xH) = 11 := by
    have hd : orderOf (rhoH0 xH) ∣ 11 := hxo ▸ orderOf_map_dvd rhoH0 xH
    exact (Nat.dvd_prime (by norm_num)).1 hd |>.resolve_left (fun h => hρ1 (orderOf_eq_one_iff.1 h))
  -- rationality in the image
  have hGR : ¬ 11 ^ 2 ∣ Nat.card rhoH0.range := by rw [hcard]; norm_num
  haveI : Finite rhoH0.range := inferInstance
  obtain ⟨c, hc⟩ := rational_of_sylow (p := 11) hGR
    (x₀ := (⟨HRatW.wordU HRatW.x0w, HRatW.wordU_mem _⟩ : rhoH0.range)) (n := ⟨HRatW.wordU HRatW.nw, HRatW.wordU_mem _⟩)
    ((Subgroup.orderOf_mk _ _).trans HRatW.orderOf_x0U) (m := 2)
    (Subtype.ext (by simpa using HRatW.nU_conj)) primroot_two
    (x := (⟨rhoH0 xH, rhoH0.mem_range.2 ⟨xH, rfl⟩⟩ : rhoH0.range)) ((Subgroup.orderOf_mk _ _).trans hρo) k hk
  obtain ⟨h0, hh0⟩ := c.2
  have hc' : rhoH0 h0 * rhoH0 xH * (rhoH0 h0)⁻¹ = rhoH0 xH ^ k := by
    have := congrArg Subtype.val hc
    simpa [hh0] using this
  -- Sylow in the preimage of `⟨ρ x⟩`
  obtain ⟨K, hK⟩ : ∃ K : Subgroup H0, K = (Subgroup.zpowers (rhoH0 xH)).comap rhoH0 := ⟨_, rfl⟩
  have hmemK : ∀ g : H0, g ∈ K ↔ rhoH0 g ∈ Subgroup.zpowers (rhoH0 xH) := by
    intro g; rw [hK]; exact Subgroup.mem_comap
  have hyK : h0 * xH * h0⁻¹ ∈ K := by
    rw [hmemK, map_mul, map_mul, map_inv, hc']
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _
  have hxK : xH ∈ K := (hmemK _).2 (Subgroup.mem_zpowers _)
  have hKG : ¬ 11 ^ 2 ∣ Nat.card K := fun h =>
    (by rw [hcardH]; norm_num [suzOrd] : ¬ 11 ^ 2 ∣ Nat.card H0)
      (h.trans (Subgroup.card_subgroup_dvd_card K))
  have hyo : orderOf (h0 * xH * h0⁻¹) = 11 := by
    rw [← hxo]
    exact orderOf_injective (MulAut.conj h0).toMonoidHom (MulAut.conj h0).injective xH
  obtain ⟨g, j, hg⟩ := exists_conj_mem_zpowers_of_prime (p := 11) hKG
    (a := (⟨h0 * xH * h0⁻¹, hyK⟩ : K)) (b := (⟨xH, hxK⟩ : K))
    (by rw [Subgroup.orderOf_mk]; exact hyo) (by rw [Subgroup.orderOf_mk]; exact hxo)
  have hg' : (g : H0) * (h0 * xH * h0⁻¹) * (g : H0)⁻¹ = xH ^ j := by
    have := congrArg Subtype.val hg
    simpa using this
  -- compare exponents via `ρ`
  have hgK : rhoH0 (g : H0) ∈ Subgroup.zpowers (rhoH0 xH) := (hmemK _).1 g.2
  obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.1 hgK
  have hρ := congrArg rhoH0 hg'
  simp only [map_mul, map_inv, map_zpow] at hρ
  rw [hc', ← ht] at hρ
  have hcomm : (rhoH0 xH ^ t) * rhoH0 xH ^ k * (rhoH0 xH ^ t)⁻¹ = rhoH0 xH ^ k := by
    rw [(Commute.zpow_zpow_self (rhoH0 xH) t k).eq, mul_inv_cancel_right]
  rw [hcomm] at hρ
  have hdiv : (11 : ℤ) ∣ k - j := by
    have h1 : rhoH0 xH ^ (k - j) = 1 := by rw [zpow_sub, hρ, mul_inv_cancel]
    have := (orderOf_dvd_iff_zpow_eq_one (x := rhoH0 xH) (i := k - j)).2 h1
    rwa [hρo] at this
  have hxkj : xH ^ j = xH ^ k := by
    rw [eq_comm, ← mul_inv_eq_one, ← zpow_sub, ← orderOf_dvd_iff_zpow_eq_one, hxo]
    exact hdiv
  refine ⟨((g : H0) * h0 : H0), (g * h0 : H0).2, ?_⟩
  have e : (g : H0) * h0 * xH * ((g : H0) * h0)⁻¹ = xH ^ k := by
    rw [← hxkj, ← hg']; group
  have := congrArg Subtype.val e
  simpa using this

end CFSG.LeanEval.Ore.M3B
