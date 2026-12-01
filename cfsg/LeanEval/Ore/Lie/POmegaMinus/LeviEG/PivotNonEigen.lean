module

public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.PivotTrans

/-!
# A non-scalar `g ∈ GL` has a singular non-eigenvector (Ω⁻)
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

variable {m : ℕ} {K : Type} [Field K]

/-- Pair index of a hyperbolic coordinate. -/
@[expose] def pidx : Idx (m + 1) → Fin (m + 1)
  | .inl i => i
  | .inr (.inl i) => i
  | .inr (.inr _) => 0

theorem Q_single_inl (b c : K) (i : Fin (m + 1)) :
    Q (m + 1) K b c (Pi.single (.inl i) 1 : Idx (m + 1) → K) = 0 := by
  unfold Q CFSG.MatrixModel.minusQuadCore
  simp [Pi.single_apply]

theorem Q_single_inr (b c : K) (i : Fin (m + 1)) :
    Q (m + 1) K b c (Pi.single (.inr (.inl i)) 1 : Idx (m + 1) → K) = 0 := by
  unfold Q CFSG.MatrixModel.minusQuadCore
  simp [Pi.single_apply]

theorem Q_single_hyp (b c : K) (a : Idx (m + 1)) (ha : ∃ i, a = .inl i ∨ a = .inr (.inl i)) :
    Q (m + 1) K b c (Pi.single a 1 : Idx (m + 1) → K) = 0 := by
  obtain ⟨i, rfl | rfl⟩ := ha
  · exact Q_single_inl b c i
  · exact Q_single_inr b c i

theorem Q_single_add (b c : K) (a a' : Idx (m + 1)) (ha : ∃ i, a = .inl i ∨ a = .inr (.inl i))
    (ha' : ∃ i, a' = .inl i ∨ a' = .inr (.inl i)) (hne : pidx a ≠ pidx a') :
    Q (m + 1) K b c ((Pi.single a 1 : Idx (m + 1) → K) + Pi.single a' 1) = 0 := by
  rw [Q_add, Q_single_hyp b c a ha, Q_single_hyp b c a' ha']
  have : Bf b c (Pi.single a 1 : Idx (m + 1) → K) (Pi.single a' 1) = 0 := by
    obtain ⟨j, rfl | rfl⟩ := ha'
    · rw [Bf_single_inl]
      obtain ⟨i, rfl | rfl⟩ := ha
      · simp [Pi.single_apply]
      · have : i ≠ j := hne
        simp [Pi.single_apply, this]
    · rw [Bf_single_inr_inl]
      obtain ⟨i, rfl | rfl⟩ := ha
      · have : i ≠ j := hne
        simp [Pi.single_apply, this]
      · simp [Pi.single_apply]
  rw [this]; ring


/-- hyperbolic coordinates -/
@[expose] def Hyp (a : Idx (m + 1)) : Prop := ∃ i, a = .inl i ∨ a = .inr (.inl i)

theorem Hyp_ne_zero (a : Idx (m + 1)) : (Pi.single a 1 : Idx (m + 1) → K) ≠ 0 := by
  intro h0
  have := congrFun h0 a
  simp at this

theorem eigen_hyp (b c : K) (G : Matrix (Idx (m + 1)) (Idx (m + 1)) K)
    (hall : ∀ u, Q (m + 1) K b c u = 0 → u ≠ 0 → ∃ r : K, G *ᵥ u = r • u) (hm : 1 ≤ m) :
    ∃ l : K, ∀ a, Hyp a → G *ᵥ (Pi.single a 1 : Idx (m + 1) → K) = l • Pi.single a 1 := by
  classical
  have hb : ∀ a : Idx (m + 1), Hyp a → ∃ r : K,
      G *ᵥ (Pi.single a 1 : Idx (m + 1) → K) = r • Pi.single a 1 :=
    fun a ha => hall _ (Q_single_hyp b c a ha) (Hyp_ne_zero a)
  let cc : Idx (m + 1) → K := fun a => if h : Hyp a then Classical.choose (hb a h) else 0
  have hc : ∀ a (h : Hyp a), G *ᵥ (Pi.single a 1 : Idx (m + 1) → K) = cc a • Pi.single a 1 := by
    intro a h
    simp only [cc, dif_pos h]
    exact Classical.choose_spec (hb a h)
  have key : ∀ a a' : Idx (m + 1), Hyp a → Hyp a' → pidx a ≠ pidx a' → cc a = cc a' := by
    intro a a' ha ha' hab
    obtain ⟨d, hd⟩ := hall _ (Q_single_add b c a a' ha ha' hab) (by
      intro h0
      have := congrFun h0 a
      have hba : a' ≠ a := fun e => hab (by rw [e])
      simp [Pi.single_apply, hba] at this)
    have e1 : G *ᵥ ((Pi.single a 1 : Idx (m + 1) → K) + Pi.single a' 1) =
        cc a • Pi.single a 1 + cc a' • Pi.single a' 1 := by
      rw [Matrix.mulVec_add, hc a ha, hc a' ha']
    rw [e1] at hd
    have hba : a' ≠ a := fun e => hab (by rw [e])
    have h1 := congrFun hd a
    have h2 := congrFun hd a'
    simp [Pi.single_apply, hba, Ne.symm hba] at h1 h2
    rw [h1, ← h2]
  have h1ne : (1 : Fin (m + 1)) ≠ 0 := by
    intro e
    have := congrArg Fin.val e
    simp at this; omega
  have hHinl : ∀ i : Fin (m + 1), Hyp (.inl i : Idx (m + 1)) := fun i => ⟨i, Or.inl rfl⟩
  refine ⟨cc (.inl 0), fun a ha => ?_⟩
  rw [hc a ha]
  congr 1
  by_cases hp : pidx a = 0
  · have hab : pidx a ≠ pidx (.inl 1 : Idx (m + 1)) := by
      rw [hp]; exact fun e => h1ne e.symm
    have h2 : pidx (.inl 0 : Idx (m + 1)) ≠ pidx (.inl 1 : Idx (m + 1)) := fun e => h1ne e.symm
    rw [key a _ ha (hHinl 1) hab, key _ _ (hHinl 0) (hHinl 1) h2]
  · exact key a (.inl 0) ha (hHinl 0) (by simpa [pidx] using hp)


/-- the singular vector `e_i + a - Q(a) f_i` -/
@[expose] def ui (b c : K) (a : Idx (m + 1) → K) (i : Fin (m + 1)) : Idx (m + 1) → K :=
  Pi.single (.inl i) 1 + a - Q (m + 1) K b c a • Pi.single (.inr (.inl i)) 1

theorem Q_ui (b c : K) (p : Fin 2) (i : Fin (m + 1)) :
    Q (m + 1) K b c (ui b c (Pi.single (.inr (.inr p)) 1 : Idx (m + 1) → K) i) = 0 := by
  set a : Idx (m + 1) → K := Pi.single (.inr (.inr p)) 1 with ha
  have hF : (Pi.single (.inr (.inl i)) 1 : Idx (m + 1) → K) (.inl i) = 0 := by simp [Pi.single_apply]
  have h1 : ui b c a i = Pi.single (.inl i) 1 + (a + (-Q (m + 1) K b c a) • Pi.single (.inr (.inl i)) 1) := by
    unfold ui; module
  have h2 : Bf b c a (Pi.single (.inr (.inl i)) 1 : Idx (m + 1) → K) = 0 := by
    rw [Bf_single_inr_inl]; simp [ha, Pi.single_apply]
  have h3 : Bf b c (Pi.single (.inl i) 1 : Idx (m + 1) → K) a = 0 := by
    rw [Bf_comm, Bf_single_inl]; simp [ha, Pi.single_apply]
  have h4 : Bf b c (Pi.single (.inl i) 1 : Idx (m + 1) → K) (Pi.single (.inr (.inl i)) 1) = 1 := by
    rw [Bf_single_inr_inl]; simp
  rw [h1, Q_add, Q_add, Q_smul, Q_single_inl b c i, Q_single_inr b c i, Bf_add_right,
    Bf_smul_right, Bf_smul_right, h2, h3, h4]
  ring


theorem plane_eig (b c : K) (G : Matrix (Idx (m + 1)) (Idx (m + 1)) K)
    (hall : ∀ u, Q (m + 1) K b c u = 0 → u ≠ 0 → ∃ r : K, G *ᵥ u = r • u) (l : K)
    (hl : ∀ a, Hyp a → G *ᵥ (Pi.single a 1 : Idx (m + 1) → K) = l • Pi.single a 1)
    (hm : 1 ≤ m) (p : Fin 2) :
    G *ᵥ (Pi.single (.inr (.inr p)) 1 : Idx (m + 1) → K) = l • Pi.single (.inr (.inr p)) 1 := by
  set a : Idx (m + 1) → K := Pi.single (.inr (.inr p)) 1 with ha
  set qa := Q (m + 1) K b c a with hqa
  have h1ne : (1 : Fin (m + 1)) ≠ 0 := by
    intro e
    have := congrArg Fin.val e
    simp at this; omega
  have hu : ∀ i : Fin (m + 1), ∃ r : K, G *ᵥ ui b c a i = r • ui b c a i := by
    intro i
    refine hall _ (Q_ui b c p i) ?_
    intro h0
    have := congrFun h0 (.inl i)
    simp [ui, ha, Pi.single_apply] at this
  have hGa : ∀ (i : Fin (m + 1)) (r : K), G *ᵥ ui b c a i = r • ui b c a i →
      G *ᵥ a = r • ui b c a i - l • (Pi.single (.inl i) 1 : Idx (m + 1) → K) +
        (qa * l) • (Pi.single (.inr (.inl i)) 1 : Idx (m + 1) → K) := by
    intro i r h
    unfold ui at h
    rw [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
      hl _ ⟨i, Or.inl rfl⟩, hl _ ⟨i, Or.inr rfl⟩] at h
    unfold ui
    linear_combination (norm := module) h
  obtain ⟨r0, h0⟩ := hu 0
  obtain ⟨r1, h1⟩ := hu 1
  have c0 := congrFun (hGa 0 r0 h0) (.inl 0)
  have c1 := congrFun (hGa 1 r1 h1) (.inl 0)
  simp [ui, ha, Pi.single_apply, h1ne.symm] at c0 c1
  have hr : r0 = l := by
    rw [c1] at c0
    linear_combination -c0
  rw [hGa 0 r0 h0, hr]
  unfold ui
  module

end CFSG.LeanEval.Ore.OmegaMinus
