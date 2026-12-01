module

public import LeanEval.FiveTransitive.LieDXInst
public import LeanEval.FiveTransitive.LieBHeisGen
public import LeanEval.FiveTransitive.LieBXHeis
public import LeanEval.FiveTransitive.LieDForms

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.DX

open CFSG.Open MulAction QuadraticMap Matrix CFSG.LieType.Universal.Spin
  CFSG.Applications.LeanEval.FiveTransitive.BX CFSG.Applications.LeanEval.FiveTransitive
  CFSG.Applications.LeanEval.FiveTransitive.Siegel CFSG.Applications.LeanEval.FiveTransitive.SL2

/-- The only scalar in `Ω⁺(2n,K)` (K of characteristic `2`, in the stated model) is `1`. -/
theorem omegaPlus_scalar_eq_one_even {K : Type} [Field K] (n : ℕ) (hn : 1 ≤ n) (h2 : (2 : K) = 0)
    {A : GL (Fin n ⊕ Fin n) K}
    (hΩ : A ∈ StatedOmega (ι := Fin n ⊕ Fin n) (K := K) (StatedQuadPlus n K))
    (hs : A ∈ StatedScalars (Fin n ⊕ Fin n) K) : A = 1 := by
  classical
  obtain ⟨u, rfl⟩ := hs
  have hcoe : ⇑(quadPlus n K) = StatedQuadPlus n K := coe_quadPlus n K
  rw [← hcoe, statedOmega_eq] at hΩ
  have hiso := omega_le_iso (quadPlus n K) hΩ
  have h1 := hiso (Pi.single (Sum.inl ⟨0, hn⟩) 1 + Pi.single (Sum.inr ⟨0, hn⟩) 1)
  rw [scalar_mulVec, QuadraticMap.map_smul] at h1
  have hq : quadPlus n K (Pi.single (Sum.inl ⟨0, hn⟩) 1 + Pi.single (Sum.inr ⟨0, hn⟩) 1) = 1 := by
    rw [quadPlus_apply, Finset.sum_eq_single ⟨0, hn⟩]
    · simp
    · intro i _ hi
      have : i ≠ ⟨0, hn⟩ := hi
      simp [Pi.single_apply, this]
    · simp
  rw [hq] at h1
  have hu : (u : K) = 1 := by
    have hu2 : (u : K) * u = 1 := by simpa using h1
    have h3 : ((u : K) - 1) ^ 2 = 0 := by linear_combination hu2 - ((u : K) - 1) * h2
    have := pow_eq_zero_iff (two_ne_zero) |>.mp h3
    exact sub_eq_zero.mp this
  have : u = 1 := Units.ext hu
  rw [this, map_one]


theorem ringChar_two_of_card {K : Type} [Field K] [Fintype K] {f : ℕ} (hKc : Fintype.card K = 2 ^ f) :
    ringChar K = 2 := by
  haveI : CharP K (ringChar K) := ringChar.charP K
  haveI : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K (ringChar K)⟩
  obtain ⟨n, hp', hcard⟩ := FiniteField.card K (ringChar K)
  have hdvd : ringChar K ∣ 2 ^ f := by
    rw [← hKc, hcard]
    exact dvd_pow_self _ n.pos.ne'
  have : ringChar K ∣ 2 := hp'.dvd_of_dvd_pow hdvd
  exact (Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).1 this

/-- **Even-`q` orbit bound, abstract form.**  If `Ω⁺(2r,K)`, `|K| = 2^f`, `r ≥ 4`, embeds in a group `G`
acting faithfully on a finite set, some orbit has size at least `2 · Q^(2r-3)`. -/
theorem pOmegaPlus_orbit_gen {K : Type} [Field K] [Finite K] {k f : ℕ} (hK : Nat.card K = 2 ^ f)
    (hf : 1 ≤ f) (hk : 2 ≤ k) {G : Type} [Group G]
    (rhoO : StatedOmega (ι := Fin (k + 2) ⊕ Fin (k + 2)) (K := K) (StatedQuadPlus (k + 2) K) →* G)
    (hrhoO : Function.Injective rhoO)
    {ΩA : Type} [MulAction G ΩA] [FaithfulSMul G ΩA] [Finite ΩA] :
    ∃ y : ΩA, 2 * (2 ^ f) ^ (2 * (k + 2) - 3) ≤ (orbit G y).ncard := by
  classical
  letI : Fintype K := Fintype.ofFinite K
  have hKc : Fintype.card K = 2 ^ f := by rw [← Nat.card_eq_fintype_card]; exact hK
  haveI : CharP K (ringChar K) := ringChar.charP K
  haveI : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K (ringChar K)⟩
  have hchar : ringChar K = 2 := ringChar_two_of_card hKc
  haveI hc2 : CharP K 2 := hchar ▸ (ringChar.charP K)
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2K : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  haveI : Nonempty (Fin k ⊕ Fin k) := ⟨Sum.inl ⟨0, by omega⟩⟩
  haveI : Nontrivial (WP K k) := inferInstance
  obtain ⟨hΩ, hd⟩ := abs_heisDataX (p := 2) (quadPlus k K) plus_hnd (plusLD (K := K) hk)
    (Fintype.card K) (fun H hH => sl2_index_ge_even hchar H hH) (plus_hφ hk) (plus_hψ hk)
  set Kg := Kgrp (plusLD (K := K) hk) with hKg
  let Ω := StatedOmega (ι := IP k) (K := K) (StatedQuadPlus (k + 2) K)
  have hmemΩ : ∀ x : ↥Kg, LamG (PhiPEquiv (K := K) (k := k)) (x : V2 K (WP K k) ≃ₗ[K] V2 K (WP K k)) ∈ Ω := by
    intro x
    have := LamG_mem_omega (PhiPEquiv (K := K) (k := k)) (quadPlus k K) (quadPlus (k + 2) K)
      quadPlus_PhiPEquiv (hΩ x.2)
    rwa [coe_quadPlus] at this
  let ρ0 : ↥Kg →* ↥Ω := ((LamG (PhiPEquiv (K := K) (k := k))).comp Kg.subtype).codRestrict Ω hmemΩ
  let ρ : ↥Kg →* G := rhoO.comp ρ0
  have hρ0 : Function.Injective ρ0 := fun a b h => Subtype.ext (LamG_injective _ (congrArg Subtype.val h))
  have hρinj : Function.Injective ρ := fun a b h => hρ0 (hrhoO (show rhoO (ρ0 a) = rhoO (ρ0 b) from h))
  letI : MulAction ↥Kg ΩA := MulAction.compHom ΩA ρ
  haveI : FaithfulSMul ↥Kg ΩA := ⟨fun {a b} h => hρinj (FaithfulSMul.eq_of_smul_eq_smul (M := G) h)⟩
  have hq : Nat.card K = 2 ^ f := hK
  have hq2 : 2 ≤ 2 ^ f := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ f := Nat.pow_le_pow_right (by omega) hf
  have hW : Nat.card (WP K k) = (2 ^ f) ^ (2 * k) := by
    rw [Nat.card_fun, hq]
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    congr 1; omega
  have hM : 2 ^ f ≤ Nat.card (WP K k) := by
    rw [hW]
    calc 2 ^ f = (2 ^ f) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  haveI : Finite (V2 K (WP K k) ≃ₗ[K] V2 K (WP K k)) :=
    Finite.of_injective (fun f : V2 K (WP K k) ≃ₗ[K] V2 K (WP K k) => (f : V2 K (WP K k) → V2 K (WP K k)))
      DFunLike.coe_injective
  rw [hq, hKc] at hd
  obtain ⟨y, hy⟩ := HeisData.orbit_bound hd hq2 hM (by omega) hM
    (Ω := ΩA)
  have hsub : orbit ↥Kg y ⊆ orbit G y := by
    rintro _ ⟨a, rfl⟩
    exact ⟨ρ a, rfl⟩
  have hexp : 2 * (k + 2) - 3 = 2 * k + 1 := by omega
  refine ⟨y, ?_⟩
  calc 2 * (2 ^ f) ^ (2 * (k + 2) - 3) = 2 * 2 ^ f * Nat.card (WP K k) := by
        rw [hW, hexp, pow_succ]; ring
    _ ≤ (orbit ↥Kg y).ncard := hy
    _ ≤ (orbit G y).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)



/-- **Even-`q` orbit bound for `PΩ⁺(2r, q)`.**  Every faithful action of `G ≅ PΩ⁺(2r,2^f)`, `r ≥ 4`, on a
finite set has an orbit of size at least `2 · Q^(2r-3)`, `Q = 2^f`. -/
theorem pOmegaPlus_even_orbit {G : Type} [Group G] [Finite G] {r f : ℕ}
    (hmodel : StatedClassicalModel G .POmegaPlus r 2 f)
    {ΩA : Type} [MulAction G ΩA] [FaithfulSMul G ΩA] [Finite ΩA] :
    ∃ y : ΩA, 2 * (2 ^ f) ^ (2 * r - 3) ≤ (orbit G y).ncard := by
  classical
  obtain ⟨hadm, K, _, hfin, hK, ⟨e⟩⟩ := hmodel
  have hr : 4 ≤ r := hadm.2.2
  have hf : 1 ≤ f := hadm.2.1
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  letI : Fintype K := Fintype.ofFinite K
  have hKc : Fintype.card K = 2 ^ f := by rw [← Nat.card_eq_fintype_card]; exact hK
  have hchar := ringChar_two_of_card hKc
  haveI hc2 : CharP K 2 := hchar ▸ (ringChar.charP K)
  have h2K : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  let ρΩ := e.symm.toMonoidHom.comp (QuotientGroup.mk' ((StatedScalars (Fin (k + 2) ⊕ Fin (k + 2)) K).subgroupOf
    (StatedOmega (ι := Fin (k + 2) ⊕ Fin (k + 2)) (K := K) (StatedQuadPlus (k + 2) K))))
  refine pOmegaPlus_orbit_gen hK hf (by omega) ρΩ ?_
  rw [injective_iff_map_eq_one]
  intro c hc
  have h1 : QuotientGroup.mk' ((StatedScalars (Fin (k + 2) ⊕ Fin (k + 2)) K).subgroupOf
      (StatedOmega (ι := Fin (k + 2) ⊕ Fin (k + 2)) (K := K) (StatedQuadPlus (k + 2) K))) c = 1 := by
    have := congrArg e hc
    simpa [ρΩ] using this
  have h2' := (QuotientGroup.eq_one_iff _).mp h1
  have h3 := Subgroup.mem_subgroupOf.mp h2'
  exact Subtype.ext (omegaPlus_scalar_eq_one_even (k + 2) (by omega) h2K c.2 h3)

/-- **Even-`q` index bound for `PΩ⁺(2r, q)`.** A proper subgroup of `PΩ⁺(2r,2^f)`, `r ≥ 4`, has index at
least `2 · Q^(2r-3)`, `Q = 2^f`. -/
theorem index_ge_pOmegaPlus_even {G : Type} [Group G] [Finite G] {r f : ℕ}
    (hmodel : StatedClassicalModel G .POmegaPlus r 2 f) (H : Subgroup G) (hH : H ≠ ⊤) :
    2 * (2 ^ f) ^ (2 * r - 3) ≤ H.index := by
  classical
  have hsimple : IsSimpleGroup G := CFSG.Open.StatedAPI.isSimpleGroup_of_statedClassicalModel hmodel
  have hcore : H.normalCore = ⊥ := by
    rcases hsimple.eq_bot_or_eq_top_of_normal H.normalCore with h | h
    · exact h
    · exact absurd (top_le_iff.mp (h ▸ H.normalCore_le)) hH
  haveI : FaithfulSMul G (G ⧸ H) := ⟨fun {a b} h => by
    have hc : a⁻¹ * b = 1 := by
      have : a⁻¹ * b ∈ H.normalCore := by
        rw [Subgroup.normalCore_eq_ker, MonoidHom.mem_ker]
        ext y
        show (a⁻¹ * b) • y = y
        rw [mul_smul, inv_smul_eq_iff]
        exact (h y).symm
      rw [hcore, Subgroup.mem_bot] at this
      exact this
    exact inv_mul_eq_one.mp hc⟩
  obtain ⟨y, hy⟩ := pOmegaPlus_even_orbit hmodel (ΩA := G ⧸ H)
  refine hy.trans ?_
  calc (orbit G y).ncard ≤ (Set.univ : Set (G ⧸ H)).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
    _ = H.index := by rw [Set.ncard_univ]; rfl

end CFSG.Applications.LeanEval.FiveTransitive.DX
