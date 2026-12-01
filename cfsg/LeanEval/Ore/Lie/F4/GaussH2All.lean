module

public import LeanEval.Ore.Lie.F4.GaussH2Cell
public import LeanEval.Ore.Lie.F4.GaussH2BaseN
public import LeanEval.Ore.Lie.F4.GaussH2PropN
public import LeanEval.Ore.Lie.F4.GaussH2Conn
public import LeanEval.Ore.Lie.F4.GaussH2Deg
public import LeanEval.Ore.Lie.F4.GaussH2Bounds

/-!
# H2′ in every characteristic (no `UnitStr`)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

variable {τ : Tag} {K : Type} [Field K]

theorem H2q_le_six (τ : Tag) : H2q τ ≤ 6 := by
  have h1 := Dsum_le_three τ
  have h2 := polySup_le_three (τ := τ)
  have h3 := polySupX_le_three (τ := τ)
  unfold H2q
  omega

theorem h2_all_explicit (τ : Tag) :
    ∀ (K : Type) [Field K] [Finite K], 7 ≤ Nat.card K →
      ∀ g : adjointGroup τ K, g ∉ Subgroup.center (adjointGroup τ K) →
        bigCellDet (natMat τ K (g.1 : Module.End K (RootModule τ K))) ≠ 0 →
        ∃ (k : adjointGroup τ K) (cm cp : Fin (nPos τ) → K) (a : Fin τ.rank → Kˣ),
          SimpleNe cp ∧ bigCellMat cm a cp =
            natMat τ K ((k * g * k⁻¹ : adjointGroup τ K).1 : Module.End K (RootModule τ K)) := by
  intro K _ _ hK g hg hΔ
  have hq : H2q τ < Nat.card K := by have := H2q_le_six τ; omega
  obtain ⟨kk0, i0, h0⟩ := base_caseN hq g hg hΔ
  -- grow the good set
  have key : ∀ n : ℕ, n + 1 ≤ τ.rank → ∃ kk : adjointGroup τ K, ∃ S : Finset (Fin τ.rank),
      S.card = n + 1 ∧ GoodAt ((kk * g * kk⁻¹ : adjointGroup τ K).1 : ModGL τ K) S := by
    intro n
    induction n with
    | zero => intro _; exact ⟨kk0, {i0}, by simp, h0⟩
    | succ n ih =>
      intro hn
      obtain ⟨kk, S, hS, hgood⟩ := ih (by omega)
      have hSne : S.Nonempty := by
        rw [← Finset.card_pos]; omega
      have hSuniv : S ≠ Finset.univ := by
        intro e; rw [e, Finset.card_univ, Fintype.card_fin] at hS; omega
      obtain ⟨k, hk, j, hj, hkj, hc⟩ := dynkin_connected τ S hSne hSuniv
      have hadj := adjRoot_of_cartan_ne hkj hc
      obtain ⟨kk2, hkk2, hgood2⟩ := propagateN hq (kk * g * kk⁻¹).2 hgood hk hj hkj hadj
      refine ⟨⟨kk2, hkk2⟩ * kk, insert j S, by rw [Finset.card_insert_of_notMem hj, hS], ?_⟩
      have : (((⟨kk2, hkk2⟩ * kk) * g * (⟨kk2, hkk2⟩ * kk)⁻¹ : adjointGroup τ K)).1 =
          kk2 * (kk * g * kk⁻¹ : adjointGroup τ K).1 * kk2⁻¹ := by
        simp [mul_assoc]
      rw [this]; exact hgood2
  obtain ⟨kk, S, hS, hgood⟩ := key (τ.rank - 1) (by have := τ.rank_pos; omega)
  have hSuniv : S = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [hS, Fintype.card_fin]; have := τ.rank_pos; omega
  subst hSuniv
  obtain ⟨cm, cp, a, hs, he⟩ := goodAt_to_bigCell hgood
  exact ⟨kk, cm, cp, a, hs, he⟩

theorem h2_main_all (τ : Tag) :
    ∃ q₀ : ℕ, ∀ (K : Type) [Field K] [Finite K], q₀ ≤ Nat.card K →
      ∀ g : adjointGroup τ K, g ∉ Subgroup.center (adjointGroup τ K) →
        bigCellDet (natMat τ K (g.1 : Module.End K (RootModule τ K))) ≠ 0 →
        ∃ (k : adjointGroup τ K) (cm cp : Fin (nPos τ) → K) (a : Fin τ.rank → Kˣ),
          SimpleNe cp ∧ bigCellMat cm a cp =
            natMat τ K ((k * g * k⁻¹ : adjointGroup τ K).1 : Module.End K (RootModule τ K)) :=
  ⟨7, fun K _ _ hK => h2_all_explicit τ K hK⟩

end CFSG.LeanEval.Ore.Chev
