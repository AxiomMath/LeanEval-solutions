module

public import LeanEval.Ore.Sporadic.Local.Cyclic
public import CFSG.Adapters.QiuzhenLegacy.GorensteinWalter.ConjClassCount

/-!
# Elements of a Sylow-cyclic prime order that are all conjugate to one class

Let `x` have prime order `p` with `p² ∤ |G|`.  If `P` is a conjugation invariant set of elements of order `p`
such that every `x^j ∈ P` is `G`-conjugate to `x`, then `P ⊆ x^G`, so `|P| · |C_G(x)| ≤ |G|`.
-/

public section

namespace CFSG.LeanEval.Ore.Cyclic

open Subgroup MulAction
open scoped Pointwise

variable {G : Type*} [Group G]

theorem card_pred_mul_le [Finite G] {p : ℕ} [Fact p.Prime] {x : G} (hx : orderOf x = p)
    (hnd : ¬ p ^ 2 ∣ Nat.card G) (P : G → Prop) (hconj : ∀ s g, P s → P (g * s * g⁻¹))
    (hord : ∀ s, P s → orderOf s = p)
    (hP : ∀ j : ℕ, 0 < j → j < p → P (x ^ j) → ∃ c : G, c * x * c⁻¹ = x ^ j) :
    Nat.card {s : G // P s} * Nat.card (centralizer ({x} : Set G)) ≤ Nat.card G := by
  have hp : p.Prime := Fact.out
  have hcl : ∀ s, P s → ∃ c : G, s = c * x * c⁻¹ := by
    intro s hs
    have hos := hord s hs
    obtain ⟨Px, hPx⟩ := exists_sylow_eq_zpowers (z := x) hx hnd
    obtain ⟨Ps, hPs⟩ := exists_sylow_eq_zpowers (z := s) hos hnd
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Px Ps
    have hsmem : s ∈ (g • Px : Sylow p G) := by
      have : s ∈ (Ps : Subgroup G) := by rw [hPs]; exact mem_zpowers s
      rwa [← hg] at this
    rw [Sylow.smul_def] at hsmem
    have hsmem' : s ∈ (MulAut.conj g • (Px : Subgroup G)) := hsmem
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, hPx] at hsmem'
    have hsmem := hsmem'
    obtain ⟨n, hn⟩ := mem_zpowers_iff.1 hsmem
    have hn' : x ^ n = g⁻¹ * s * g := by
      simpa [MulAut.smul_def, MulAut.conj_inv_apply] using hn
    have hpos : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have hmod : x ^ (n % (p : ℤ)) = x ^ n := by
      have := zpow_mod_orderOf x n
      rwa [hx] at this
    set j : ℕ := (n % (p : ℤ)).toNat with hj
    have hjn : (j : ℤ) = n % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
    have hjp : j < p := by
      have := Int.emod_lt_of_pos n hpos
      omega
    have hxj : x ^ j = g⁻¹ * s * g := by
      rw [← hn', ← hmod, ← hjn, zpow_natCast]
    have hPj : P (x ^ j) := by
      rw [hxj]
      have := hconj s g⁻¹ hs
      simpa using this
    have hj0 : 0 < j := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · exfalso
        rw [h0, pow_zero] at hxj
        have : s = 1 := by
          have h1 : g * (g⁻¹ * s * g) * g⁻¹ = s := by group
          rw [← hxj] at h1
          simpa using h1.symm
        rw [this, orderOf_one] at hos
        exact hp.one_lt.ne hos
      · exact h0
    obtain ⟨c, hc⟩ := hP j hj0 hjp hPj
    refine ⟨g * c, ?_⟩
    calc s = g * (g⁻¹ * s * g) * g⁻¹ := by group
      _ = g * (c * x * c⁻¹) * g⁻¹ := by rw [← hxj, hc]
      _ = g * c * x * (g * c)⁻¹ := by group
  have hinj : Function.Injective (fun s : {s : G // P s} =>
      (⟨s.1, hcl s.1 s.2⟩ : {y : G // ∃ c : G, y = c * x * c⁻¹})) := by
    intro a b e
    have e1 : (a : G) = b := congrArg (fun y : {y : G // ∃ c : G, y = c * x * c⁻¹} => (y : G)) e
    exact Subtype.ext e1
  have := Nat.card_le_card_of_injective _ hinj
  calc Nat.card {s : G // P s} * Nat.card (centralizer ({x} : Set G))
      ≤ Nat.card {y : G // ∃ c : G, y = c * x * c⁻¹} * Nat.card (centralizer ({x} : Set G)) :=
        Nat.mul_le_mul_right _ this
    _ = Nat.card G := CFSG.EvenSporadicStandard.SuzOuter.card_conj_mul_card_centralizer x

end CFSG.LeanEval.Ore.Cyclic
