module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.Zariski
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Basic

set_option maxSynthPendingDepth 3

/-!
# Weil-divisor facts for `FreshPair`: monotonicity of `L`, vanishing subspaces, mobility
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.FreshPair

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {κ : Type u} [Field κ] [Algebra κ X.functionField]

theorem L_mono {D D' : Div X} (h : D ≤ D') : L κ D ≤ L κ D' := by
  intro g hg
  by_cases hn : IsNormal X ∧ IsConstantField X κ
  · obtain ⟨hnorm, hκ⟩ := hn
    rw [mem_L κ hκ] at hg ⊢
    rcases hg with hg | hg
    · exact Or.inl hg
    · refine Or.inr fun y => ?_
      have h1 : 0 ≤ divisorOf g y + D y := hg y
      have h2 : D y ≤ D' y := h y
      show 0 ≤ divisorOf g y + D' y
      omega
  · have : L κ D' = ⊤ := by unfold L; rw [dif_neg hn]
    rw [this]; trivial

/-- The sections of `𝒪(E)` lying in `𝒪(E - ofSet {y})` (those vanishing along `y`). -/
def vanSub (E : Div X) (y : CodimOne X) : Submodule κ (L κ E) :=
  (L κ (E - Div.ofSet {y})).comap (L κ E).subtype

theorem vanSub_ne_top [IsNormal X] (hκ : IsConstantField X κ) {E : Div X} {y : CodimOne X}
    (g : L κ E) (hg0 : (g : X.functionField) ≠ 0) (hgy : (divisorOf (g : X.functionField) + E) y = 0) :
    (vanSub (κ := κ) E y) ≠ ⊤ := by
  intro htop
  have : g ∈ vanSub (κ := κ) E y := by rw [htop]; trivial
  have h := (mem_L κ hκ).1 this
  rcases h with h | h
  · exact hg0 h
  · have := h y
    have h3 : 0 ≤ divisorOf (g : X.functionField) y + (E y - Div.ofSet {y} y) := this
    have h4 : divisorOf (g : X.functionField) y + E y = 0 := hgy
    have h5 : Div.ofSet ({y} : Set (CodimOne X)) y = 1 := by simp [Div.ofSet]
    omega

theorem ofSet_pair_apply {P G : CodimOne X} (h : G ≠ P) (y : CodimOne X) :
    Div.ofSet ({P, G} : Set (CodimOne X)) y = Div.ofSet {P} y + Div.ofSet {G} y := by
  unfold Div.ofSet
  by_cases h1 : y = P
  · subst h1; simp [h, h.symm]
  · by_cases h2 : y = G
    · subst h2; simp [h1, h]
    · simp [h1, h2]

theorem ofSet_nonneg (S : Set (CodimOne X)) (y : CodimOne X) : 0 ≤ Div.ofSet S y := by
  unfold Div.ofSet; split_ifs <;> norm_num

end KLOS.FreshPair

end
