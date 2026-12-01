module

public import LeanEval.Ore.Lie.F4.GaussG2Base
public import LeanEval.Ore.Lie.F4.GaussH2Five

/-!
# H2′ for `G2` with `|K| = 5`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell

theorem unitStr_G2_of_card_five (K : Type) [Field K] [Finite K] (hK : Nat.card K = 5) :
    UnitStr Tag.G2 K := by
  haveI : Fintype K := Fintype.ofFinite K
  obtain ⟨p, hpf⟩ : ∃ p : ℕ, CharP K p ∧ p.Prime := by
    obtain ⟨p, hp⟩ := CharP.exists K
    exact ⟨p, hp, (CharP.char_is_prime_or_zero K p).resolve_right (CharP.char_ne_zero_of_finite K p)⟩
  obtain ⟨hp, hpp⟩ := hpf
  haveI : Fact p.Prime := ⟨hpp⟩
  obtain ⟨n, hnp, hn⟩ := FiniteField.card K p
  rw [Nat.card_eq_fintype_card, hn] at hK
  have h5 : p = 5 := by
    have hd : p ∣ 5 := by
      rw [← hK]; exact dvd_pow_self p n.pos.ne'
    exact (Nat.prime_dvd_prime_iff_eq hpp (by norm_num)).1 hd
  subst h5
  refine unitStr_G2 ?_ ?_
  · intro h; have := (CharP.cast_eq_zero_iff K 5 2).1 (by exact_mod_cast h); omega
  · intro h; have := (CharP.cast_eq_zero_iff K 5 3).1 (by exact_mod_cast h); omega

theorem h2_G2_five (K : Type) [Field K] [Finite K] (hK : Nat.card K = 5)
    (g : adjointGroup Tag.G2 K) (hg : g ∉ Subgroup.center (adjointGroup Tag.G2 K))
    (hΔ : bigCellDet (natMat Tag.G2 K (g.1 : Module.End K (RootModule Tag.G2 K))) ≠ 0) :
    ∃ (k : adjointGroup Tag.G2 K) (cm cp : Fin (nPos Tag.G2) → K) (a : Fin Tag.G2.rank → Kˣ),
      SimpleNe cp ∧ bigCellMat cm a cp =
        natMat Tag.G2 K ((k * g * k⁻¹ : adjointGroup Tag.G2 K).1 : Module.End K (RootModule Tag.G2 K)) := by
  have hU := unitStr_G2_of_card_five K hK
  have hq : 4 < Nat.card K := by omega
  have hD : Dsum Tag.G2 ≤ 3 := Dsum_le_three _
  obtain ⟨kk0, i0, h0⟩ := base_case_G2 hU hq g hg hΔ
  have key : ∀ n : ℕ, n + 1 ≤ Tag.G2.rank → ∃ kk : adjointGroup Tag.G2 K, ∃ S : Finset (Fin Tag.G2.rank),
      S.card = n + 1 ∧ GoodAt ((kk * g * kk⁻¹ : adjointGroup Tag.G2 K).1 : ModGL Tag.G2 K) S := by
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
      obtain ⟨k, hk, j, hj, hkj, hc⟩ := dynkin_connected Tag.G2 S hSne hSuniv
      have hadj := adjRoot_of_cartan_ne hkj hc
      obtain ⟨kk2, hkk2, hgood2⟩ := propagate hU (by omega) (kk * g * kk⁻¹).2 hgood hk hj hkj hadj
      refine ⟨⟨kk2, hkk2⟩ * kk, insert j S, by rw [Finset.card_insert_of_notMem hj, hS], ?_⟩
      have : (((⟨kk2, hkk2⟩ * kk) * g * (⟨kk2, hkk2⟩ * kk)⁻¹ : adjointGroup Tag.G2 K)).1 =
          kk2 * (kk * g * kk⁻¹ : adjointGroup Tag.G2 K).1 * kk2⁻¹ := by
        simp [mul_assoc]
      rw [this]; exact hgood2
  obtain ⟨kk, S, hS, hgood⟩ := key (Tag.G2.rank - 1) (by have := Tag.G2.rank_pos; omega)
  have hSuniv : S = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [hS, Fintype.card_fin]; have := Tag.G2.rank_pos; omega
  subst hSuniv
  obtain ⟨cm, cp, a, hs, he⟩ := goodAt_to_bigCell hgood
  exact ⟨kk, cm, cp, a, hs, he⟩

end CFSG.LeanEval.Ore.Chev
