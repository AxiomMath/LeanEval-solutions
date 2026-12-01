module

public import LeanEval.FiveTransitive.LieCInd

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Open

set_option synthInstance.maxHeartbeats 200000

/-- `PSp(2n,Q)`, `Q` odd, `n ≥ 2`: every proper subgroup has index at least `Q^n + Q^(n-1)`. -/
theorem psp_index_lower_odd {G : Type} [Group G] [Finite G] {n p f : ℕ}
    (hmodel : StatedClassicalModel G .PSp n p f) (hp2 : p ≠ 2) (H : Subgroup G) (hH : H ≠ ⊤) :
    (p ^ f) ^ n + (p ^ f) ^ (n - 1) ≤ H.index := by
  obtain ⟨⟨hp, hf, hn, hne⟩, K, _, hfin, hK, ⟨e⟩⟩ := hmodel
  have h2 : (2 : K) ≠ 0 := by
    intro h
    letI : Fintype K := Fintype.ofFinite K
    have hc : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h
    obtain ⟨m, hm⟩ := FiniteField.card K 2
    rw [Nat.card_eq_fintype_card] at hK
    have hdvd : p ∣ 2 ^ (m : ℕ) := by
      have : p ∣ p ^ f := dvd_pow_self p (by omega)
      rw [← hK, hm.2] at this
      exact this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow hdvd))
  set π := QuotientGroup.mk' ((StatedScalars (Fin n ⊕ Fin n) K).subgroupOf (StatedSp n K)) with hπ
  set H'' : Subgroup (StatedSp n K) := (H.comap e.symm.toMonoidHom).comap π with hH''
  have hsurj : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hsurj2 : Function.Surjective e.symm.toMonoidHom := e.symm.surjective
  have hidx : H''.index = H.index := by
    rw [hH'', Subgroup.index_comap_of_surjective _ hsurj, Subgroup.index_comap_of_surjective _ hsurj2]
  have hne : H'' ≠ ⊤ := by
    intro htop
    apply hH
    rw [eq_top_iff]
    intro g _
    obtain ⟨x, hx⟩ := hsurj (e g)
    have : x ∈ H'' := by rw [htop]; trivial
    have h3 : e.symm.toMonoidHom (π x) ∈ H := this
    rw [hx] at h3
    simpa using h3
  have := SpGeo.sp_index_lower_k h2 n hn H'' hne
  rw [hidx, hK] at this
  exact this

end CFSG.Applications.LeanEval.FiveTransitive
