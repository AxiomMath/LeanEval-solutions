module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.LocalFrame
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.Support

set_option maxSynthPendingDepth 3

/-!
# The formula `φ [Σ xᵢ eᵢ] = [Σ ρ(xᵢ) e'ᵢ]` (local version)
-/

@[expose] public noncomputable section

universe u u' v v'

namespace KLOS

open Projectivization Module

variable {k₁ : Type u} {k₂ : Type u'} {V₁ : Type v} {V₂ : Type v'} [Field k₁] [Field k₂]
  [AddCommGroup V₁] [Module k₁ V₁] [AddCommGroup V₂] [Module k₂ V₂]
  {φ : Projectivization k₁ V₁ → Projectivization k₂ V₂} {L : Set (Submodule k₁ V₁)}

lemma Corr.hub_unique (D : LineData φ L) {u w : V₁} {u' w1 w2 : V₂} (g : GoodPair L u w)
    (hu : Corr φ u u') (hw1 : Corr φ w w1) (hw2 : Corr φ w w2)
    (h1 : Corr φ (u + w) (u' + w1)) (h2 : Corr φ (u + w) (u' + w2)) : w1 = w2 := by
  have hli : LI2 k₂ u' w2 := hu.li2_of_inj D.inj hw2 g.1
  obtain ⟨c, hc, hce⟩ := h1.eq_smul h2
  obtain ⟨d, hd, hde⟩ := hw1.eq_smul hw2
  have := hli (1 - c) (d - c) (by
    calc (1 - c) • u' + (d - c) • w2 = (u' + w1) - c • (u' + w2) := by rw [hde]; module
      _ = 0 := by rw [hce]; exact sub_self _)
  have hc1 : c = 1 := by linear_combination -this.1
  have hd1 : d = 1 := by linear_combination this.2 + hc1
  rw [hde, hd1, one_smul]

/-- The coordinate formula for all pairs of a normalized family. -/
lemma pair_formula (hdim : 3 ≤ finrank k₁ V₁) [Infinite k₁] [FiniteDimensional k₁ V₁]
    (hLo : IsOpenLines L) (D : LineData φ L) {ι : Type*} {e : ι → V₁} {e' : ι → V₂}
    (ρ : k₁ →+* k₂) (hρ : ∀ {u w : V₁}, GoodPair L u w → ∃ u' w', SpecOn φ u w u' w' ρ)
    (g2 : ∀ i j, i ≠ j → GoodPair L (e i) (e j)) (h1 : ∀ i, Corr φ (e i) (e' i))
    (h2 : ∀ i j, i ≠ j → Corr φ (e i + e j) (e' i + e' j)) :
    ∀ i j, i ≠ j → ∀ a : k₁, Corr φ (a • e i + e j) (ρ a • e' i + e' j) := by
  intro i j hij a
  obtain ⟨u', w', hs⟩ := hρ (g2 i j hij)
  obtain ⟨w2, hs2⟩ := hs.normalize_left (h1 i)
  have : w2 = e' j := Corr.hub_unique D (g2 i j hij) (h1 i) hs2.2.1 (h1 j) hs2.2.2.1 (h2 i j hij)
  subst this
  exact hs2.2.2.2 a

variable (D : LineData φ L) {ι : Type*} [DecidableEq ι] {e : ι → V₁} {e' : ι → V₂}
  (h : LinearIndependent k₁ e) (h1 : ∀ i, Corr φ (e i) (e' i)) (ρ : k₁ →+* k₂)
  (hρ : ∀ i j, i ≠ j → ∀ a : k₁, Corr φ (a • e i + e j) (ρ a • e' i + e' j))
include D h h1 hρ

theorem corr_sum_loc (x : ι → k₁)
    (hG : ∀ S1 S2 : Finset ι, Disjoint S1 S2 → S1.Nonempty → S2.Nonempty →
      GoodPair L (∑ i ∈ S1, x i • e i) (∑ i ∈ S2, x i • e i)) :
    ∀ (n : ℕ) (S : Finset ι), S.card = n → S.Nonempty → (∀ i ∈ S, x i ≠ 0) →
      Corr φ (∑ i ∈ S, x i • e i) (∑ i ∈ S, ρ (x i) • e' i) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hn hne hx
    obtain ⟨c0, hc0⟩ := hne
    rcases Nat.lt_or_ge n 3 with hlt | hge
    · have hn1 : 1 ≤ n := hn ▸ Finset.card_pos.2 ⟨c0, hc0⟩
      interval_cases n
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hn
        simpa using corr_single h1 ρ (hx i (by simp))
      · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hn
        simpa [Finset.sum_pair hij] using
          corr_pair ρ hρ hij (hx j (by simp))
    · have hcard : 2 ≤ (S.erase c0).card := by
        rw [Finset.card_erase_of_mem hc0]; omega
      obtain ⟨b, hb⟩ : (S.erase c0).Nonempty := Finset.card_pos.1 (by omega)
      set a := c0 with ha
      have hba : b ≠ a := (Finset.mem_erase.1 hb).1
      have hbS : b ∈ S := (Finset.mem_erase.1 hb).2
      set S2 := (S.erase a).erase b with hS2
      have hS2card : S2.card = n - 2 := by
        rw [hS2, Finset.card_erase_of_mem hb, Finset.card_erase_of_mem hc0, hn]; omega
      have hS2ne : S2.Nonempty := Finset.card_pos.1 (by omega)
      have haS2 : a ∉ S2 := by simp [hS2]
      have hbS2 : b ∉ S2 := by simp [hS2]
      have hS2S : ∀ i ∈ S2, i ∈ S := fun i hi =>
        (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).2
      have hsplit : ∀ F : ι → V₁, ∑ i ∈ S, F i = F a + F b + ∑ i ∈ S2, F i := by
        intro F
        rw [← Finset.add_sum_erase S F hc0, ← Finset.add_sum_erase (S.erase a) F hb, add_assoc]
      have hsplit' : ∀ F : ι → V₂, ∑ i ∈ S, F i = F a + F b + ∑ i ∈ S2, F i := by
        intro F
        rw [← Finset.add_sum_erase S F hc0, ← Finset.add_sum_erase (S.erase a) F hb, add_assoc]
      have hsplitb : ∀ F : ι → V₁, ∑ i ∈ S.erase b, F i = F a + ∑ i ∈ S2, F i := by
        intro F
        have : a ∈ S.erase b := by simp [Ne.symm hba, hc0]
        rw [← Finset.add_sum_erase (S.erase b) F this, Finset.erase_right_comm]
      have hsplitb' : ∀ F : ι → V₂, ∑ i ∈ S.erase b, F i = F a + ∑ i ∈ S2, F i := by
        intro F
        have : a ∈ S.erase b := by simp [Ne.symm hba, hc0]
        rw [← Finset.add_sum_erase (S.erase b) F this, Finset.erase_right_comm]
      have hxa : x a ≠ 0 := hx a hc0
      have hxb : x b ≠ 0 := hx b hbS
      have hxS2 : ∀ i ∈ S2, x i ≠ 0 := fun i hi => hx i (hS2S i hi)
      have hA := corr_single (i := a) h1 ρ hxa
      have hB := corr_single (i := b) h1 ρ hxb
      have hR := ih (n - 2) (by omega) S2 hS2card hS2ne hxS2
      have hAR := ih (n - 1) (by omega) (S.erase b) (by rw [Finset.card_erase_of_mem hbS, hn])
        ⟨a, by simp [Ne.symm hba, hc0]⟩ (fun i hi => hx i (Finset.mem_of_mem_erase hi))
      rw [hsplitb (fun i => x i • e i), hsplitb' (fun i => ρ (x i) • e' i)] at hAR
      beta_reduce at hAR
      have hAB := corr_pair (x := x a) ρ hρ hba.symm hxb
      have li := li3_blocks h hba.symm haS2 hbS2 hS2ne hxa hxb hxS2
      have gAB : GoodPair L (x a • e a) (x b • e b) := by
        simpa using hG {a} {b} (by simp [hba.symm]) (by simp) (by simp)
      have li' := D.li3 gAB hA hB hR li
      have g12 : GoodPair L (x a • e a + x b • e b) (∑ i ∈ S2, x i • e i) := by
        have := hG {a, b} S2 (by
          rw [Finset.disjoint_left]
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl
          · exact haS2
          · exact hbS2) (by simp) hS2ne
        rwa [Finset.sum_pair hba.symm] at this
      have g34 : GoodPair L (x a • e a + ∑ i ∈ S2, x i • e i) (x b • e b) := by
        have := hG (insert a S2) {b} (by
          rw [Finset.disjoint_left]
          intro i hi hib
          rw [Finset.mem_singleton] at hib
          subst hib
          rcases Finset.mem_insert.1 hi with h | h
          · exact hba h
          · exact hbS2 h) (by simp) (by simp)
        rwa [Finset.sum_insert haS2, Finset.sum_singleton] at this
      rw [hsplit (fun i => x i • e i), hsplit' (fun i => ρ (x i) • e' i)]
      beta_reduce
      refine D.engine (p1 := x a • e a + x b • e b) (p2 := ∑ i ∈ S2, x i • e i)
        (p3 := x a • e a + ∑ i ∈ S2, x i • e i) (p4 := x b • e b)
        (q1 := ρ (x a) • e' a + ρ (x b) • e' b) (q2 := ∑ i ∈ S2, ρ (x i) • e' i)
        (q3 := ρ (x a) • e' a + ∑ i ∈ S2, ρ (x i) • e' i) (q4 := ρ (x b) • e' b)
        hAB hR hAR hB g12 g34
        (li.ne_of 1 1 1 (by module) (by norm_num))
        (li'.ne_of 1 1 1 (by module) (by norm_num))
        (a := 1) (b := 1) (c := 1) (d := 1) (by module) (by module)
        (a' := 1) (b' := 1) (c' := 1) (d' := 1) (by module) (by module)
        (Or.inl (li.li3_of 1 1 0 0 0 1 1 0 1 (by module) (by module) (by module) (by norm_num)))

end KLOS

end
