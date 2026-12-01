module

public import LeanEval.Ore.Lie.F4.GaussH2Base
public import LeanEval.Ore.Lie.F4.GaussH2Prop
public import LeanEval.Ore.Lie.F4.GaussH2Cell
public import LeanEval.Ore.Lie.F4.GaussH2Conn
public import LeanEval.Ore.Lie.F4.GaussH2Bounds
public import LeanEval.Ore.Lie.F4.GaussH2Str

/-!
# H2′ with threshold `5` (all tags except `G2`, `UnitStr`)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

variable {τ : Tag} {K : Type} [Field K]

theorem H2q_le_four (τ : Tag) (hτ : τ ≠ Tag.G2) : H2q τ ≤ 4 := by
  have h1 := Dsum_le_three τ
  have h2 := polySup_le_two hτ
  have h3 := polySupX_le_two hτ
  unfold H2q
  omega

theorem h2_unit_of_lt (τ : Tag) (n : ℕ) (hn : H2q τ < n) :
    ∀ (K : Type) [Field K] [Finite K], n ≤ Nat.card K → UnitStr τ K →
      ∀ g : adjointGroup τ K, g ∉ Subgroup.center (adjointGroup τ K) →
        bigCellDet (natMat τ K (g.1 : Module.End K (RootModule τ K))) ≠ 0 →
        ∃ (k : adjointGroup τ K) (cm cp : Fin (nPos τ) → K) (a : Fin τ.rank → Kˣ),
          SimpleNe cp ∧ bigCellMat cm a cp =
            natMat τ K ((k * g * k⁻¹ : adjointGroup τ K).1 : Module.End K (RootModule τ K)) := by
  intro K _ _ hK hU g hg hΔ
  have hq : H2q τ < Nat.card K := by omega
  obtain ⟨kk0, i0, h0⟩ := base_case hU hq g hg hΔ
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
      obtain ⟨kk2, hkk2, hgood2⟩ := propagate hU (by have := three_le_H2q τ; have := one_add_Dsum_le_H2q τ; omega) (kk * g * kk⁻¹).2 hgood hk hj hkj hadj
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

/-- Sharper threshold `5` for all tags except `G2`. -/
theorem h2_unit_explicit_five (τ : Tag) (hτ : τ ≠ Tag.G2) :
    ∀ (K : Type) [Field K] [Finite K], 5 ≤ Nat.card K → UnitStr τ K →
      ∀ g : adjointGroup τ K, g ∉ Subgroup.center (adjointGroup τ K) →
        bigCellDet (natMat τ K (g.1 : Module.End K (RootModule τ K))) ≠ 0 →
        ∃ (k : adjointGroup τ K) (cm cp : Fin (nPos τ) → K) (a : Fin τ.rank → Kˣ),
          SimpleNe cp ∧ bigCellMat cm a cp =
            natMat τ K ((k * g * k⁻¹ : adjointGroup τ K).1 : Module.End K (RootModule τ K)) :=
  h2_unit_of_lt τ 5 (by have := H2q_le_four τ hτ; omega)


/-- Simply-laced tags: threshold `5` in every characteristic (no `UnitStr` hypothesis). -/
theorem h2_simplyLaced_five (τ : Tag)
    (hτ : τ = Tag.D4 ∨ τ = Tag.E6 ∨ τ = Tag.E7 ∨ τ = Tag.E8) :
    ∀ (K : Type) [Field K] [Finite K], 5 ≤ Nat.card K →
      ∀ g : adjointGroup τ K, g ∉ Subgroup.center (adjointGroup τ K) →
        bigCellDet (natMat τ K (g.1 : Module.End K (RootModule τ K))) ≠ 0 →
        ∃ (k : adjointGroup τ K) (cm cp : Fin (nPos τ) → K) (a : Fin τ.rank → Kˣ),
          SimpleNe cp ∧ bigCellMat cm a cp =
            natMat τ K ((k * g * k⁻¹ : adjointGroup τ K).1 : Module.End K (RootModule τ K)) := by
  intro K _ _ hK
  have hne : τ ≠ Tag.G2 := by rcases hτ with rfl | rfl | rfl | rfl <;> decide
  exact h2_unit_explicit_five τ hne K hK (unitStr_simplyLaced hτ K)

/-- `F4`: threshold `5` as soon as `2 ≠ 0` in `K` (e.g. `|K| = 5, 7, 9, ...`). -/
theorem h2_F4_five (K : Type) [Field K] [Finite K] (hK : 5 ≤ Nat.card K) (h2 : (2 : K) ≠ 0) :
    ∀ g : adjointGroup Tag.F4 K, g ∉ Subgroup.center (adjointGroup Tag.F4 K) →
        bigCellDet (natMat Tag.F4 K (g.1 : Module.End K (RootModule Tag.F4 K))) ≠ 0 →
        ∃ (k : adjointGroup Tag.F4 K) (cm cp : Fin (nPos Tag.F4) → K)
          (a : Fin Tag.F4.rank → Kˣ),
          SimpleNe cp ∧ bigCellMat cm a cp =
            natMat Tag.F4 K ((k * g * k⁻¹ : adjointGroup Tag.F4 K).1 :
              Module.End K (RootModule Tag.F4 K)) :=
  h2_unit_explicit_five Tag.F4 (by decide) K hK (unitStr_F4 h2)

end CFSG.LeanEval.Ore.Chev
