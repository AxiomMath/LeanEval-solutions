module

public import LeanEval.Ore.Lie.ExcSmall.RoutePInst
public import LeanEval.Ore.Lie.ExcSmall.LeviInst
public import LeanEval.Ore.Lie.F4.AdjointQuot
public import LeanEval.Ore.Lie.F4.GaussGeneric
public import LeanEval.Ore.Lie.F4.GaussH1b
public import LeanEval.Ore.Lie.F4.GaussH2All
public import LeanEval.Ore.Lie.F4.GaussH2Five
public import LeanEval.Ore.Lie.F4.GaussG2Five

/-!
# Route P, final form: Ore for `AdjointQuotient τ K`, `|K| ≥ 7`, no torus threshold

Inputs: Gauss step with trivial torus part for `|K| ≥ 7` in every characteristic (merge
`leaneval/ore_conjecture-h2-char23-all` @313e853a: `h1_explicit`, `h2_unit_explicit`,
`exists_conj_bigCell_one`-type statement, Step 1 `exists_conj_bigCellDet_ne'`) and
`routeP_mem_commutatorSet` + `RoutePInst`.  Non-central `g` ↦ commutator in `adjointGroup`
↦ image in the quotient; central `g` maps to `1`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcSmall

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.Chev
  CFSG.TauCetiBridge.BigCell

theorem routeP_gauss_h2 (τ : Tag) (K : Type) [Field K] [Finite K]
    (hK : routePGood τ (Nat.card K)) (g : adjointGroup τ K)
    (hg : g ∉ Subgroup.center (adjointGroup τ K))
    (hΔ : bigCellDet (natMat τ K (g.1 : Module.End K (RootModule τ K))) ≠ 0) :
    ∃ (k : adjointGroup τ K) (cm cp : Fin (nPos τ) → K) (a : Fin τ.rank → Kˣ),
      SimpleNe cp ∧ bigCellMat cm a cp =
        natMat τ K ((k * g * k⁻¹ : adjointGroup τ K).1 : Module.End K (RootModule τ K)) := by
  have h5 := hK.five
  cases τ with
  | D4 => exact hK.elim
  | G2 =>
    rcases hK with h | h
    · exact h2_G2_five K h g hg hΔ
    · exact h2_all_explicit _ K h g hg hΔ
  | E6 => exact h2_simplyLaced_five _ (by decide) K h5 g hg hΔ
  | E7 => exact h2_simplyLaced_five _ (by decide) K h5 g hg hΔ
  | E8 => exact h2_simplyLaced_five _ (by decide) K h5 g hg hΔ
  | F4 =>
    by_cases h2 : (2 : K) = 0
    · haveI : Fintype K := Fintype.ofFinite K
      haveI hp : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 (by exact_mod_cast h2)
      obtain ⟨n, -, hn⟩ := FiniteField.card K 2
      rw [Nat.card_eq_fintype_card, hn] at h5
      have h7 : 7 ≤ Nat.card K := by
        rw [Nat.card_eq_fintype_card, hn]
        by_contra hlt
        have hn3 : (n : ℕ) < 3 := by
          by_contra hc
          have : 2 ^ 3 ≤ 2 ^ (n : ℕ) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (n : ℕ) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      exact h2_all_explicit _ K h7 g hg hΔ
    · exact h2_F4_five K h5 h2 g hg hΔ

theorem routeP_adjointQuotient (τ : Tag) (hτ : τ ≠ .D4) (K : Type) [Field K] [Finite K]
    (hK : routePGood τ (Nat.card K)) :
    commutatorSet (AdjointQuotient τ K) = Set.univ := by
  classical
  have hK5 := hK.five
  have hK4 : 4 ≤ Nat.card K := by omega
  obtain ⟨lam, hlam, z, hzT, hz⟩ := exists_good_levelTorus τ hK
  ext gbar
  simp only [Set.mem_univ, iff_true]
  induction gbar using QuotientGroup.induction_on with
  | H g =>
  by_cases hgc : g ∈ Subgroup.center (adjointGroup τ K)
  · refine ⟨1, 1, ?_⟩
    have : (QuotientGroup.mk g : AdjointQuotient τ K) = 1 := (QuotientGroup.eq_one_iff g).2 hgc
    rw [this]; simp
  · obtain ⟨k₁, hk₁⟩ := exists_conj_bigCellDet_ne_all K g hgc
    have hg1 : k₁ * g * k₁⁻¹ ∉ Subgroup.center (adjointGroup τ K) := fun h => hgc (by
      have := (inferInstance : (Subgroup.center (adjointGroup τ K)).Normal).conj_mem _ h k₁⁻¹
      simpa [mul_assoc] using this)
    obtain ⟨k₂, cm, cp, a, hs, he⟩ := routeP_gauss_h2 τ K hK _ hg1 hk₁
    obtain ⟨k₃, cm', cp', h⟩ := h1_explicit K hK5 _ cm cp a hs he
    obtain ⟨v, hv, u, hu, e⟩ := mem_neg_mul_pos_of_bigCellMat (g := (((k₃ * k₂ * k₁) * g *
      (k₃ * k₂ * k₁)⁻¹ : adjointGroup τ K)).1) cm' cp' (by simpa [mul_assoc] using h)
    have hgauss : ∃ k : adjointGroup τ K, ∃ v ∈ negUnipotent τ K, ∃ u ∈ posUnipotent τ K,
        ((k * g * k⁻¹ : adjointGroup τ K) : ModGL τ K) = v * u := ⟨_, v, hv, u, hu, e⟩
    have hcomm := routeP_mem_commutatorSet (τ := τ) (routePJ τ) (routePm τ)
      (routePm_spec τ) hK4 (fun hv hu => levi_routeP τ hτ hK4 hv hu) lam hlam z hzT hz g hgauss
    obtain ⟨a', b', hab⟩ := mem_commutatorSet_iff.1 hcomm
    refine ⟨QuotientGroup.mk a', QuotientGroup.mk b', ?_⟩
    rw [← hab]
    simp [commutatorElement_def]

end CFSG.LeanEval.Ore.ExcSmall
