module

public import LeanEval.Ore.Sporadic.E6Two.SSMain

/-!
# The action of `G` on the orbit of `e₇` (level-0 transversal)
-/

public section

namespace CFSG.LeanEval.Ore.E6Two

open CFSG.LeanEval.Ore.SS

variable {k : Type*} [Field k] {Gam : Type*} [Group Gam] [Finite Gam]
  {mat : Gam →* Module.End k (Fin 27 →₀ k)} {ω : k} {G : Subgroup Gam} {D : SSData}

/-- The base vector `e₇`. -/
@[expose] noncomputable def b0 (k : Type*) [Field k] : Fin 27 →₀ k := Finsupp.single 7 1

theorem fix_of_colFix (h2 : (2 : k) = 0) {c : ℕ × ℕ} {g : Gam} (hg : PRG mat ω c g)
    (hc : SSData.colFix c = true) : mat g (b0 k) = b0 k := by
  unfold SSData.colFix at hc
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hc
  ext a
  have h1 := hg a 7
  have h7 : ((7 : Fin 27) : ℕ) = 7 := rfl
  rw [h7] at h1
  obtain ⟨hl, hh⟩ := hc a a.2
  have : mat g (b0 k) a = entry (mat g) a 7 := rfl
  rw [this, h1]
  unfold val
  rw [hl, hh]
  by_cases ha : (a : ℕ) = 7
  · have : a = 7 := Fin.ext ha
    subst this
    simp [b0, bk]
  · have : a ≠ 7 := fun h => ha (by rw [h]; rfl)
    simp [b0, bk, ha, Finsupp.single_apply, Ne.symm this]

theorem sift_fix (H : SSHyp mat ω G D) (hfix : D.fixOK = true) :
    ∀ n j, 1 ≤ j → j + n ≤ D.m → ∀ s ∈ siftN (Tl D mat ω G) j n, mat s (b0 k) = b0 k := by
  intro n
  induction n with
  | zero =>
    intro j _ _ s hs
    simp only [siftN, Set.mem_singleton_iff] at hs
    subst hs; simp
  | succ n ih =>
    intro j hj hjn s hs
    obtain ⟨t, ht, s', hs', rfl⟩ := hs
    obtain ⟨e, he, rfl⟩ := (mem_Tl D).1 ht
    obtain ⟨⟨g, hg, hgc⟩, -⟩ := H.T_mem j (by omega) _ e he rfl
    have hfx : SSData.colFix (D.Tg j e) = true := by
      have := hfix
      unfold SSData.fixOK at this
      simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at this
      rcases this j (by omega) with h | h
      · omega
      · exact h e he
    rw [dec_eq mat ω G H.inj hg hgc, map_mul, Module.End.mul_apply, ih (j + 1) (by omega) (by omega) s' hs']
    exact fix_of_colFix H.h2 hgc hfx

theorem bk_pair_inj (h2 : (2 : k) = 0) (hω : ω * ω = ω + 1) {l h l' h' : Bool}
    (e : (bk l : k) + bk h * ω = bk l' + bk h' * ω) : l = l' ∧ h = h' := by
  have h1 : (1 : k) + 1 = 0 := by rw [one_add_one_eq_two]; exact h2
  have hne0 : ω ≠ 0 := by
    intro h0; rw [h0] at hω; simp at hω
  have hne1 : ω ≠ 1 := by
    intro h0; rw [h0] at hω; simp [h1] at hω
  have hne2 : ω + 1 ≠ 0 := by
    intro h0
    apply hne1
    have : ω = -1 := eq_neg_of_add_eq_zero_left h0
    rw [this]; rw [neg_eq_iff_add_eq_zero]; exact h1
  have hne2' : 1 + ω ≠ 0 := by rw [add_comm]; exact hne2
  cases l <;> cases h <;> cases l' <;> cases h' <;> simp [bk] at e ⊢
  all_goals first
    | exact absurd e.symm hne0 | exact absurd e hne0
    | exact absurd e.symm hne1 | exact absurd e hne1
    | exact absurd e hne2' | exact absurd e.symm hne2'
    | exact absurd e hne2 | exact absurd e.symm hne2

end CFSG.LeanEval.Ore.E6Two
