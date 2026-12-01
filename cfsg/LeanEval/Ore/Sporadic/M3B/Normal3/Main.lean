module

public import LeanEval.Ore.Sporadic.M3B.Normal3.Sylow
public import LeanEval.Ore.Sporadic.M3B.Normal3.Ident

/-!
# M-3B P10′: normal subgroups of `R = ρ(H0)` avoiding `-1` have order prime to 3

`hNormal3`: if `N ⊴ R`, `-1 ∉ N`, then `3 ∤ |N|`, given that `R ∋ gen1, gen2, gen3` has
`3`-part `3^7` of its order (the explicit `P̄` of order `3^7` is then a Sylow 3-subgroup).
-/

public section

namespace CFSG.LeanEval.Ore.M3B.N3

open CFSG.LeanEval.Ore.M3B

theorem mem_smul_sylow {G : Type*} [Group G] {p : ℕ} (P : Sylow p G) (g x : G) :
    x ∈ ((g • P : Sylow p G) : Subgroup G) ↔ g⁻¹ * x * g ∈ (P : Subgroup G) := by
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨s, hs, rfl⟩
    have : g⁻¹ * (MulAut.conj g • s) * g = s := by
      simp [MulAut.smul_def, MulAut.conj_apply, mul_assoc]
    rw [this]; exact hs
  · intro h
    exact ⟨g⁻¹ * x * g, h, by simp [MulAut.smul_def, mul_assoc]⟩

theorem hNormal3_GL (R : Subgroup GLt) (h1 : gen1 ∈ R) (h2 : gen2 ∈ R) (h3 : gen3 ∈ R)
    (hR : (Nat.card R).factorization 3 = 7) (N : Subgroup GLt) (hNR : N ≤ R)
    (hNn : ∀ g ∈ R, ∀ n ∈ N, g * n * g⁻¹ ∈ N) (hneg : (-1 : GLt) ∉ N) :
    ¬ 3 ∣ Nat.card N := by
  classical
  intro hdvd
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hPR : Pbar ≤ R := by
    apply (Subgroup.closure_le R).2
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> exact Wg_mem R h1 h2 h3 _
  let P1 : Subgroup R := Pbar.subgroupOf R
  have hP1card : Nat.card P1 = 3 ^ (Nat.card R).factorization 3 := by
    rw [hR, show Nat.card P1 = Nat.card Pbar from
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPR).toEquiv, card_Pbar]
    norm_num
  let S1 : Sylow 3 R := Sylow.ofCard P1 hP1card
  have hS1 : (S1 : Subgroup R) = P1 := Sylow.coe_ofCard P1 hP1card
  let N' : Subgroup R := N.subgroupOf R
  haveI hN'n : N'.Normal := ⟨fun n hn g => by
    have := hNn g.1 g.2 n.1 hn
    simpa [N', Subgroup.mem_subgroupOf, mul_assoc] using this⟩
  obtain ⟨n, hn⟩ := exists_prime_orderOf_dvd_card' (G := N) 3 hdvd
  let n' : R := ⟨n.1, hNR n.2⟩
  have hn'N : n' ∈ N' := n.2
  have hn' : orderOf n' = 3 := by
    have e1 : orderOf n' = orderOf (n' : GLt) := (Subgroup.orderOf_coe n').symm
    have e2 : orderOf n = orderOf (n : GLt) := (Subgroup.orderOf_coe n).symm
    have e3 : (n' : GLt) = (n : GLt) := rfl
    rw [e1, e3, ← e2]
    exact hn
  have hpg : IsPGroup 3 (Subgroup.zpowers n') := by
    refine IsPGroup.of_card (n := 1) ?_
    rw [Nat.card_zpowers, hn']; norm_num
  obtain ⟨Q, hQ⟩ := hpg.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq R S1 Q
  haveI : Group.IsNilpotent (Q : Subgroup R) := Q.isPGroup'.isNilpotent
  let H : Subgroup (Q : Subgroup R) := N'.subgroupOf (Q : Subgroup R)
  have hn'Q : n' ∈ (Q : Subgroup R) := hQ (Subgroup.mem_zpowers n')
  have hH : H ≠ ⊥ := by
    intro h
    have hm : (⟨n', hn'Q⟩ : (Q : Subgroup R)) ∈ H := hn'N
    rw [h, Subgroup.mem_bot] at hm
    have : n' = 1 := congrArg Subtype.val hm
    rw [this, orderOf_one] at hn'
    omega
  have hz := Group.IsNilpotent.inf_center_ne_bot_of_normal hH
  obtain ⟨zq', hzq1⟩ := (Subgroup.ne_bot_iff_exists_ne_one).1 hz
  have hzqH : zq'.1 ∈ H := zq'.2.1
  have hzqC : zq'.1 ∈ Subgroup.center (Q : Subgroup R) := zq'.2.2
  set z' : R := zq'.1.1 with hz'
  have hz'Q : z' ∈ (Q : Subgroup R) := zq'.1.2
  have hz'N : z' ∈ N' := hzqH
  have hz'1 : z' ≠ 1 := fun h => hzq1 (Subtype.ext (Subtype.ext h))
  let zR : R := g⁻¹ * z' * g
  have hzRS : zR ∈ (S1 : Subgroup R) := by
    have : z' ∈ ((g • S1 : Sylow 3 R) : Subgroup R) := by rw [hg]; exact hz'Q
    exact (mem_smul_sylow S1 g z').1 this
  have hzRN : zR ∈ N' := hN'n.conj_mem z' hz'N g⁻¹ |> fun h => by simpa [zR, mul_assoc] using h
  have hzR1 : zR ≠ 1 := by
    intro h
    apply hz'1
    have : z' = g * zR * g⁻¹ := by simp [zR, mul_assoc]
    rw [this, h]; simp
  have hcomm : ∀ y : R, y ∈ (S1 : Subgroup R) → y * zR = zR * y := by
    intro y hy
    have hyQ : g * y * g⁻¹ ∈ ((g • S1 : Sylow 3 R) : Subgroup R) := by
      rw [mem_smul_sylow]; simpa [mul_assoc] using hy
    rw [hg] at hyQ
    have hc := Subgroup.mem_center_iff.1 hzqC ⟨g * y * g⁻¹, hyQ⟩
    have hc' : g * y * g⁻¹ * z' = z' * (g * y * g⁻¹) := by
      have := congrArg (fun u : (Q : Subgroup R) => (u : R)) hc
      simpa using this
    calc y * zR = g⁻¹ * (g * y * g⁻¹ * z') * g := by simp [zR, mul_assoc]
      _ = g⁻¹ * (z' * (g * y * g⁻¹)) * g := by rw [hc']
      _ = zR * y := by simp [zR, mul_assoc]
  have hzP : ((zR : R) : GLt) ∈ Pbar := by
    have : zR ∈ P1 := hS1 ▸ hzRS
    exact Subgroup.mem_subgroupOf.1 this
  have hzc : ∀ y ∈ Pbar, y * ((zR : R) : GLt) = ((zR : R) : GLt) * y := by
    intro y hy
    have := hcomm ⟨y, hPR hy⟩ (hS1 ▸ Subgroup.mem_subgroupOf.2 hy)
    have h2 := congrArg Subtype.val this
    simpa only [Subgroup.coe_mul] using h2
  have hcode := center_code _ hzP hzc
  have hne : cMat (((zR : R) : GLt) : Mat) ≠ cId := by
    intro h
    apply hzR1
    have : ((zR : R) : GLt) = 1 := by
      apply Units.ext; apply cMat_inj; rw [h, Units.val_one, cId_ok]
    exact Subtype.ext this
  have hzN : ((zR : R) : GLt) ∈ N := hzRN
  exact hneg (neg_one_of_central N (fun w hw n hn => hNn _ (Wg_mem R h1 h2 h3 w) n hn) _ hzN hcode hne)

theorem factorization_three : (2 * 448345497600 : ℕ).factorization 3 = 7 := by
  rw [Nat.factorization_def _ Nat.prime_three]
  have : (2 * 448345497600 : ℕ) = 3 ^ 7 * 410009600 := by norm_num
  rw [this, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow]
  have h : padicValNat 3 410009600 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
  omega

/-- **`hNormal3`.** If `R ≤ GL₁₂(𝔽₃)` contains `gen1, gen2, gen3` and has order `2 |Suz|`, then
every normal subgroup `N` of `R` not containing `-1` has order prime to `3`. -/
theorem hNormal3 (R : Subgroup GLt) (h1 : gen1 ∈ R) (h2 : gen2 ∈ R) (h3 : gen3 ∈ R)
    (hcard : Nat.card R = 2 * 448345497600) (N : Subgroup R) [N.Normal]
    (hneg : ∀ n ∈ N, ((n : R) : GLt) ≠ -1) : ¬ 3 ∣ Nat.card N := by
  have hN : Nat.card N = Nat.card (N.map R.subtype) :=
    Nat.card_congr (N.equivMapOfInjective R.subtype R.subtype_injective).toEquiv
  rw [hN]
  refine hNormal3_GL R h1 h2 h3 (by rw [hcard]; exact factorization_three) (N.map R.subtype)
    (by rintro _ ⟨n, -, rfl⟩; exact n.2) ?_ ?_
  · intro g hg y hy
    obtain ⟨n, hn, rfl⟩ := Subgroup.mem_map.1 hy
    refine Subgroup.mem_map.2 ⟨⟨g, hg⟩ * n * ⟨g, hg⟩⁻¹, ?_, ?_⟩
    · exact Subgroup.Normal.conj_mem ‹N.Normal› n hn ⟨g, hg⟩
    · simp
  · rintro ⟨n, hn, h⟩
    exact hneg n hn h

end CFSG.LeanEval.Ore.M3B.N3
