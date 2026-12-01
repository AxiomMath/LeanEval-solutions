module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.qss.WordsDefs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.qss.WordsElimAux

public section

namespace NikolovSegal.KeyThm.QSS

open scoped Classical

universe u v w w'

variable {Var : Type u} {P : Type v}

/-- Generalised elimination (parameters not in `V` may occur in the words). -/
theorem exists_rootWord_gen {Θ : Type w} [Group Θ] (k : P) (d : P → ℕ) :
    ∀ (n : ℕ) (V : Finset P) (L : P → Word (Var ⊕ P) Θ), (V.erase k).card = n → k ∈ V →
      (∀ s ∈ V, ∀ l ∈ L s, ∀ t, l.nm = Sum.inr t → t ∉ V) → BalancedFam V L →
      (∀ s ∈ V, s ≠ k → ∃ s' ∈ V, d s' < d s ∧ ∃ j, (L s).Occ j ∧ (L s').Occ j) →
      ∃ R : Word (Var ⊕ P) Θ, Red.{u, v, w, w'} Θ V L k R ∧ R.Balanced ∧
        (∀ t, R.cnt (Sum.inr t) false = ∑ s ∈ V, (L s).cnt (Sum.inr t) false ∧
          R.cnt (Sum.inr t) true = (if t ∈ V ∧ t ≠ k then 1 else 0)
            + ∑ s ∈ V, (L s).cnt (Sum.inr t) true) ∧
        ∀ j, R.Occ j → ∃ s ∈ V, (L s).Occ j := by
  intro n
  induction n with
  | zero =>
    intro V L hcard hk hpar hbal hd
    have hV : V = {k} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      refine ⟨hk, fun s hs => ?_⟩
      by_contra hsk
      have : s ∈ V.erase k := Finset.mem_erase.2 ⟨hsk, hs⟩
      have := Finset.card_pos.2 ⟨s, this⟩
      omega
    subst hV
    refine ⟨L k, ?_, ?_, ?_, ?_⟩
    · intro G _ _ κ f
      refine ⟨⟨f, fun i _ => rfl, fun s hs hsk => ?_⟩, fun v _ => rfl⟩
      exact absurd (Finset.mem_singleton.1 hs) hsk
    · intro j; simpa using hbal j
    · intro t
      refine ⟨by simp, ?_⟩
      simp
    · intro j hj; exact ⟨k, Finset.mem_singleton_self k, hj⟩
  | succ n ih =>
    intro V L hcard hk hpar hbal hd
    have hne : (V.erase k).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨ℓ, hℓ, hmax⟩ := Finset.exists_max_image (V.erase k) d hne
    have hℓk := Finset.ne_of_mem_erase hℓ
    have hℓV := Finset.mem_of_mem_erase hℓ
    obtain ⟨s', hs', hds, j, h1, h2⟩ := hd ℓ hℓV hℓk
    have hsℓ : s' ≠ ℓ := by rintro rfl; omega
    obtain ⟨L', H1, H2, H3, Fred, H5, H6, H7⟩ := elim_step.{u, v, w, w'} V L k d hpar hbal hd hℓV hℓk
      (fun s hs hsk => hmax s (Finset.mem_erase.2 ⟨hsk, hs⟩)) hs' hsℓ h1 h2
    have hcard' : ((V.erase ℓ).erase k).card = n := by
      rw [Finset.erase_right_comm, Finset.card_erase_of_mem hℓ]; omega
    have hk' : k ∈ V.erase ℓ := Finset.mem_erase.2 ⟨hℓk.symm, hk⟩
    obtain ⟨R, hR, hRb, hRc, hRo⟩ := ih (V.erase ℓ) L' hcard' hk' H1 H2 H3
    have hfree : ∀ b, ∑ s ∈ V, (L s).cnt (Sum.inr ℓ) b = 0 := fun b =>
      Finset.sum_eq_zero fun s hs => cnt_of_free _ _ _ fun l hl hh => hpar s hs l hl ℓ hh hℓV
    refine ⟨R, Fred R (fun i hi => hRo i hi) hR, hRb, ?_, ?_⟩
    · intro t
      obtain ⟨c1, c2⟩ := hRc t
      by_cases ht : t = ℓ
      · subst ht
        refine ⟨?_, ?_⟩
        · rw [c1, H7 false, hfree]; simp
        · rw [c2, H7 true, hfree]; simp [hℓV, hℓk]
      · rw [c1, c2, H6 t false ht, H6 t true ht]
        refine ⟨rfl, ?_⟩
        have : (t ∈ V.erase ℓ ∧ t ≠ k) ↔ (t ∈ V ∧ t ≠ k) := by
          simp [Finset.mem_erase, ht]
        simp only [this]
    · intro i hi
      obtain ⟨s, hs, hocc⟩ := hRo i hi
      exact H5 s hs i hocc

/-- **W1.**  Elimination.  `L s` (`s ∈ V`) are words without parameters, jointly balanced;
`d` is a depth function: every vertex `s ≠ k` shares a variable with a vertex `s'` of smaller
depth. -/
theorem exists_rootWord {Θ : Type w} [Group Θ] (V : Finset P) (L : P → Word (Var ⊕ P) Θ) (k : P)
    (hk : k ∈ V) (hnop : ∀ s ∈ V, ∀ l ∈ L s, ∃ j, l.nm = Sum.inl j) (hbal : BalancedFam V L)
    (d : P → ℕ)
    (hd : ∀ s ∈ V, s ≠ k → ∃ s' ∈ V, d s' < d s ∧ ∃ j, (L s).Occ j ∧ (L s').Occ j) :
    ∃ R : Word (Var ⊕ P) Θ, Red.{u, v, w, w'} Θ V L k R ∧ R.Balanced ∧ R.ParOnce V k ∧
      ∀ j, R.Occ j → ∃ s ∈ V, (L s).Occ j := by
  have hpar : ∀ s ∈ V, ∀ l ∈ L s, ∀ t, l.nm = Sum.inr t → t ∉ V := by
    intro s hs l hl t ht
    obtain ⟨j, hj⟩ := hnop s hs l hl
    rw [hj] at ht; cases ht
  obtain ⟨R, hR, hRb, hRc, hRo⟩ :=
    exists_rootWord_gen.{u, v, w, w'} k d _ V L rfl hk hpar hbal hd
  refine ⟨R, hR, hRb, ?_, hRo⟩
  intro t
  obtain ⟨c1, c2⟩ := hRc t
  have hz : ∀ b, ∑ s ∈ V, (L s).cnt (Sum.inr t) b = 0 := fun b =>
    Finset.sum_eq_zero fun s hs => cnt_of_free _ _ _ fun l hl hh => by
      obtain ⟨j, hj⟩ := hnop s hs l hl
      rw [hj] at hh; cases hh
  rw [hz] at c1 c2
  exact ⟨by simpa using c1, by simpa using c2⟩

end NikolovSegal.KeyThm.QSS
