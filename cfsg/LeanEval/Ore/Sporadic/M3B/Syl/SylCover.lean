module

public import Mathlib.GroupTheory.Sylow

/-!
# M-3B P9 (Sylow data): every `p`-element of `R` is `R`-conjugate into a given Sylow subgroup
-/

public section

open scoped Pointwise

namespace CFSG.LeanEval.Ore.M3B

theorem exists_conj_into_sylow_aux {H : Type*} [Group H] [Finite H] (p : ℕ) [hp : Fact p.Prime]
    (P : Subgroup H) (hcard : Nat.card P = p ^ (Nat.card H).factorization p) {a : H} {k : ℕ}
    (hk : orderOf a = p ^ k) : ∃ g : H, g⁻¹ * a * g ∈ P := by
  classical
  have hN : Nat.card H ≠ 0 := Nat.card_pos.ne'
  have hP : IsPGroup p P := IsPGroup.of_card hcard
  have hidx : ¬ p ∣ P.index := by
    have h1 := P.card_mul_index
    rw [hcard] at h1
    have h2 := Nat.ordProj_mul_ordCompl_eq_self (Nat.card H) p
    have h3 : P.index = Nat.card H / p ^ (Nat.card H).factorization p := by
      have hpos : 0 < p ^ (Nat.card H).factorization p := pow_pos hp.out.pos _
      exact (Nat.div_eq_of_eq_mul_right hpos h1.symm).symm
    rw [h3]
    exact Nat.not_dvd_ordCompl hp.out hN
  let S : Sylow p H := hP.toSylow hidx
  have hz : IsPGroup p (Subgroup.zpowers a) :=
    IsPGroup.of_card (n := k) (by rw [Nat.card_zpowers, hk])
  obtain ⟨Q, hQ⟩ := hz.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H Q S
  refine ⟨g⁻¹, ?_⟩
  have haQ : a ∈ (Q : Subgroup H) := hQ (Subgroup.mem_zpowers a)
  have h2 : MulAut.conj g a ∈ MulAut.conj g • (Q : Subgroup H) :=
    Subgroup.smul_mem_pointwise_smul a (MulAut.conj g) _ haQ
  have h3 : ((g • Q : Sylow p H) : Subgroup H) = MulAut.conj g • (Q : Subgroup H) :=
    Sylow.coe_subgroup_smul
  rw [hg] at h3
  have h5 : (S : Subgroup H) = P := rfl
  rw [← h3, h5] at h2
  simpa [MulAut.conj_apply] using h2

/-- If `P ≤ R` has order `p^(v_p |R|)`, every element of `p`-power order of `R` is conjugate
(in `R`) into `P`. -/
theorem exists_conj_into_sylow {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    (R P : Subgroup G) (hPR : P ≤ R)
    (hcard : Nat.card P = p ^ (Nat.card R).factorization p) {A : G} (hA : A ∈ R) {k : ℕ}
    (hk : orderOf A = p ^ k) : ∃ g ∈ R, g⁻¹ * A * g ∈ P := by
  have hc : Nat.card (P.subgroupOf R) = p ^ (Nat.card R).factorization p := by
    rw [← hcard]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPR).toEquiv
  obtain ⟨g, hg⟩ := exists_conj_into_sylow_aux p (P.subgroupOf R) hc
    (a := (⟨A, hA⟩ : R)) (k := k) (by rw [← hk]; exact orderOf_submonoid ⟨A, hA⟩ |>.symm ▸ rfl)
  exact ⟨g.1, g.2, by simpa [Subgroup.mem_subgroupOf] using hg⟩

end CFSG.LeanEval.Ore.M3B
