module

public import LeanEval.Ore.Lie.ExcResidue.RootModel.Layer

/-!
# `hgr` for a layer from the probe certificate (certified executable model, WP3)
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue.RM

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall

variable {τ : Tag} {p : ℕ} [Fact p.Prime]

theorem layer_fpf (D : LayerData) (J : Set (Fin τ.rank)) (d : ℤ)
    (c : Module.End (ZMod p) (RootModule τ (ZMod p))) (Ct : Tbl)
    (hct : TabSem τ p (NL τ) Ct c)
    (hET : ∀ i < D.n, TabSem τ p (NL τ) (D.ET.getD i []) (pinnedE τ (ZMod p) (D.alpha τ i)))
    (hpr : D.probesOK τ = true) (hent : D.entryOK p Ct = true) (hinv : D.invOK p = true)
    (hL : ∀ α, (IsRoot τ α ∧ parabolicDegree τ J α = d) ↔ ∃ i < D.n, α = D.alpha τ i) :
    ∀ A ∈ adGraded τ (ZMod p) J d, c * A = A * c → A = 0 := by
  intro A hA hcomm
  have hset : {A | ∃ α, IsRoot τ α ∧ parabolicDegree τ J α = d ∧ A = pinnedE τ (ZMod p) α} =
      Set.range (fun i : Fin D.n => pinnedE τ (ZMod p) (D.alpha τ i)) := by
    ext B
    simp only [Set.mem_setOf_eq, Set.mem_range]
    constructor
    · rintro ⟨α, h1, h2, rfl⟩
      obtain ⟨i, hi, rfl⟩ := (hL α).1 ⟨h1, h2⟩
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨h1, h2⟩ := (hL _).2 ⟨i, i.2, rfl⟩
      exact ⟨_, h1, h2, rfl⟩
  unfold adGraded at hA
  rw [hset] at hA
  obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).1 hA
  have hs : s = 0 := by
    refine commute_zero c (fun i : Fin D.n => pinnedE τ (ZMod p) (D.alpha τ i))
      (fun j => labelAt τ (D.probe j).1) (fun j => labelAt τ (D.probe j).2) (D.Pm p) (D.Lm p)
      ?_ (D.invOK_spec p hinv) s hcomm
    intro j i
    simp only [LayerData.probesOK, List.all_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq] at hpr
    simp only [LayerData.entryOK, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hent
    obtain ⟨hb, hb'⟩ := hpr j j.2
    rw [entry_spec hct (hET i i.2) hb hb']
    exact hent j j.2 i i.2
  subst hs
  simp

end CFSG.LeanEval.Ore.ExcResidue.RM
