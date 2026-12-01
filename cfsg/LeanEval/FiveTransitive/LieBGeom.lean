module

public import LeanEval.FiveTransitive.Hyp
public import LeanEval.FiveTransitive.LieBHeisGen
public import LeanEval.FiveTransitive.LieBScalar
public import LeanEval.FiveTransitive.LieBInst
public import LeanEval.FiveTransitive.Lie2AIndex

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Open MulAction BV CFSG.LieType.Universal.Spin

/-- **(b) for `Ω(2n+1,Q)`, `Q` odd.** Every proper subgroup of `Ω(2n+1,Q)`, `n ≥ 3`, has index at
least `(Q+1) Q^(2n-3)` (the true minimal index is about `Q^(2n-1)`).  Proved by `HeisData.orbit_bound`
applied to the unipotent radical of the stabiliser of a totally singular line. -/
theorem pOmegaOdd_index_lower' {G : Type} [Group G] [Finite G] {n p f : ℕ}
    (hmodel : StatedClassicalModel G .POmegaOdd n p f) (H : Subgroup G) (hH : H ≠ ⊤) :
    (p ^ f + 1) * (p ^ f) ^ (2 * n - 3) ≤ H.index := by
  classical
  have hsimple : IsSimpleGroup G := CFSG.Open.StatedAPI.isSimpleGroup_of_statedClassicalModel hmodel
  obtain ⟨hadm, K, _, hfin, hK, ⟨e⟩⟩ := hmodel
  have hn : 3 ≤ n := hadm.2.2.1
  have hp := hadm.1
  have hp2 : p ≠ 2 := hadm.2.2.2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  letI : Fintype K := Fintype.ofFinite K
  have hKc : Fintype.card K = p ^ f := by rw [← Nat.card_eq_fintype_card]; exact hK
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have hc : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h
    obtain ⟨m', hm⟩ := FiniteField.card K 2
    have hdvd : p ∣ 2 ^ (m' : ℕ) := by
      have : p ∣ p ^ f := dvd_pow_self p (by have := hadm.2.1; omega)
      rw [← hKc, hm.2] at this
      exact this
    have : p ∣ 2 := hp.dvd_of_dvd_pow hdvd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
  -- the abstract Heisenberg data
  haveI : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K (ringChar K)⟩
  haveI : Nontrivial (WW K m) := by
    haveI : Nonempty (Fin m ⊕ Fin m ⊕ Unit) := ⟨Sum.inr (Sum.inr ())⟩
    infer_instance
  obtain ⟨hΩ, hd⟩ := abs_heisData (p := ringChar K) (quadOdd m K) h2 (odd_hnd h2 m) (oddLeviData h2 m)
  set Kg := Kgrp h2 (oddLeviData h2 m) with hKg
  set Ω := StatedOmega (ι := IV m) (K := K) (StatedQuadOdd (m + 2) K) with hΩdef
  have hmemΩ : ∀ x : ↥Kg, Lam (x : V2 K (WW K m) ≃ₗ[K] V2 K (WW K m)) ∈ Ω := fun x =>
    Lam_mem_omega (hΩ x.2)
  let ρ0 : ↥Kg →* ↥Ω := (Lam.comp Kg.subtype).codRestrict Ω hmemΩ
  let ρ : ↥Kg →* G :=
    e.symm.toMonoidHom.comp ((QuotientGroup.mk' ((StatedScalars (IV m) K).subgroupOf Ω)).comp ρ0)
  have hρinj : Function.Injective ρ := by
    rw [injective_iff_map_eq_one]
    intro c hc
    have h1 : QuotientGroup.mk' ((StatedScalars (IV m) K).subgroupOf Ω) (ρ0 c) = 1 := by
      have := congrArg e hc
      simpa [ρ] using this
    have h2' := (QuotientGroup.eq_one_iff _).mp h1
    have h3 : (Lam (c : V2 K (WW K m) ≃ₗ[K] V2 K (WW K m)) : GL (IV m) K) ∈ StatedScalars (IV m) K :=
      Subgroup.mem_subgroupOf.mp h2'
    have h4 := Siegel.omegaOdd_scalar_eq_one (m + 2) (hmemΩ c) h3
    exact Subtype.ext (Lam_injective (h4.trans (map_one _).symm))
  have hcore : H.normalCore = ⊥ := by
    rcases hsimple.eq_bot_or_eq_top_of_normal H.normalCore with h | h
    · exact h
    · exact absurd (top_le_iff.mp (h ▸ H.normalCore_le)) hH
  letI : MulAction ↥Kg (G ⧸ H) := MulAction.compHom (G ⧸ H) ρ
  haveI : FaithfulSMul ↥Kg (G ⧸ H) := ⟨fun {a b} h => by
    have hc : a⁻¹ * b = 1 := by
      apply hρinj
      have : ρ (a⁻¹ * b) ∈ H.normalCore := by
        rw [Subgroup.normalCore_eq_ker, MonoidHom.mem_ker]
        ext y
        show (a⁻¹ * b) • y = y
        rw [mul_smul, inv_smul_eq_iff]
        exact (h y).symm
      rw [hcore, Subgroup.mem_bot] at this
      simpa using this
    exact inv_mul_eq_one.mp hc⟩
  have hq : Nat.card K = p ^ f := hK
  have hq2 : 2 ≤ p ^ f := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ f := Nat.pow_le_pow_right hp.pos hadm.2.1
  have hW : Nat.card (WW K m) = (p ^ f) ^ (2 * m + 1) := by
    rw [Nat.card_fun, hq]
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    congr 1; omega
  have hm1 : 1 ≤ m := by omega
  have hM : p ^ f ≤ Nat.card (WW K m) := by
    rw [hW]
    calc p ^ f = (p ^ f) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hodd : Odd (p ^ f) := (hp.odd_of_ne_two hp2).pow
  have hR : (p ^ f + 1) / 2 ≤ Nat.card (WW K m) := by
    omega
  rw [hq] at hd
  haveI : Finite (V2 K (WW K m) ≃ₗ[K] V2 K (WW K m)) :=
    Finite.of_injective (fun f : V2 K (WW K m) ≃ₗ[K] V2 K (WW K m) => (f : V2 K (WW K m) → V2 K (WW K m)))
      DFunLike.coe_injective
  rw [hKc] at hd
  obtain ⟨y, hy⟩ := HeisData.orbit_bound hd hq2 hM (by omega) hR (Ω := G ⧸ H)
  have h1 : (orbit ↥Kg y).ncard ≤ H.index := by
    calc (orbit ↥Kg y).ncard ≤ (Set.univ : Set (G ⧸ H)).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
      _ = H.index := by rw [Set.ncard_univ]; rfl
  obtain ⟨t, ht⟩ := hodd
  have h2' : 2 * ((p ^ f + 1) / 2) = p ^ f + 1 := by omega
  have hexp : 2 * (m + 2) - 3 = 2 * m + 1 := by omega
  rw [hexp, ← hW]
  calc (p ^ f + 1) * Nat.card (WW K m) = 2 * ((p ^ f + 1) / 2) * Nat.card (WW K m) := by rw [h2']
    _ ≤ _ := hy.trans h1

end CFSG.Applications.LeanEval.FiveTransitive
