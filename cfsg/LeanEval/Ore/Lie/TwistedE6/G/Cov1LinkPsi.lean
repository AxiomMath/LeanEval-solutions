module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfLel
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePA2Psi

/-!
# ψ-side link for the pure-`A₁` core sources (²E₆(3), node 1)

For the four `SL₃` elementary matrices `tv01, tv10, tv12, tv21` with parameter `E.phi c`,
`psiLevi θ hθ (tv i j _ (E.phi c)) = lel E hFr (idx_ij, c)` with `idx = 0, 6, 2, 10`, and hence
`psiLevi θ hθ ((w.map elem3).prod) = gw E hFr w` for words `w` of ψ-letters.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ThreeFpf

open CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Steinberg.TwistedE6 CFSG.Blueprint.Chevalley
  CFSG.LeanEval.Ore.TwistedE6Core CFSG.LeanEval.Ore.ThreeFpf.F9
open scoped MatrixGroups

variable {k : Type} [Field k] {θ : k →+* k} (E : Emb k) (hFr : ∀ c, θ c = c ^ 3)

theorem cov1_lel_val_pair {j : ℕ} (hj : j < 72) (hne : rhoIdx j ≠ j) (c : F9) :
    ((lel E hFr (j, c) : fixedGroup k θ) : e6Data_valid.minGroup k) =
      e6Data_valid.xm k (e6Root j) (E.phi c) *
        e6Data_valid.xm k (rho (e6Root j)) ((twistSign (e6Root j) : k) * θ (E.phi c)) := by
  have hg : Good (j, c) := ⟨hj, fun h => absurd h hne⟩
  unfold lel
  rw [dif_pos hg, dif_neg hne]
  exact xPair_val θ (Emb.invol E hFr) _ _ _

theorem psi_lel_t01 (c : F9) :
    psiLevi θ (Emb.invol E hFr) (tv 0 1 (by decide) (E.phi c)) = lel E hFr (0, c) := by
  have hne : rhoIdx 0 ≠ 0 := by decide
  apply Subtype.ext
  rw [psi_t01, cov1_lel_val_pair E hFr (by norm_num) hne]
  have e0 : e6Root 0 = Pi.single (nd 0) 1 := by decide
  rw [e0, rho_single, twistSign_single, Int.cast_one, one_mul]
  rfl

theorem psi_lel_t10 (c : F9) :
    psiLevi θ (Emb.invol E hFr) (tv 1 0 (by decide) (E.phi c)) = lel E hFr (6, c) := by
  have hne : rhoIdx 6 ≠ 6 := by decide
  apply Subtype.ext
  rw [psi_t10, cov1_lel_val_pair E hFr (by norm_num) hne]
  have e0 : e6Root 6 = -Pi.single (nd 0) 1 := by decide
  rw [e0, rho_neg_single, twistSign_neg_single, Int.cast_one, one_mul]
  rfl

theorem psi_lel_t12 (c : F9) :
    psiLevi θ (Emb.invol E hFr) (tv 1 2 (by decide) (E.phi c)) = lel E hFr (2, c) := by
  have hne : rhoIdx 2 ≠ 2 := by decide
  apply Subtype.ext
  rw [psi_t12, cov1_lel_val_pair E hFr (by norm_num) hne]
  have e0 : e6Root 2 = Pi.single (nd 2) 1 := by decide
  rw [e0, rho_single, twistSign_single, Int.cast_one, one_mul]
  rfl

theorem psi_lel_t21 (c : F9) :
    psiLevi θ (Emb.invol E hFr) (tv 2 1 (by decide) (E.phi c)) = lel E hFr (10, c) := by
  have hne : rhoIdx 10 ≠ 10 := by decide
  apply Subtype.ext
  rw [psi_t21, cov1_lel_val_pair E hFr (by norm_num) hne]
  have e0 : e6Root 10 = -Pi.single (nd 2) 1 := by decide
  rw [e0, rho_neg_single, twistSign_neg_single, Int.cast_one, one_mul]
  rfl

open Classical in
/-- the `SL₃` elementary matrix of a ψ-letter (index `0, 6, 2, 10`); other letters go to `1` -/
@[expose] noncomputable def elem3 (l : ℕ × F9) : SL(3, k) :=
  if l.1 = 0 then tv 0 1 (by decide) (E.phi l.2)
  else if l.1 = 6 then tv 1 0 (by decide) (E.phi l.2)
  else if l.1 = 2 then tv 1 2 (by decide) (E.phi l.2)
  else if l.1 = 10 then tv 2 1 (by decide) (E.phi l.2) else 1

theorem psi_elem3 {l : ℕ × F9} (hl : l.1 = 0 ∨ l.1 = 6 ∨ l.1 = 2 ∨ l.1 = 10) :
    psiLevi θ (Emb.invol E hFr) (elem3 E l) = lel E hFr l := by
  obtain ⟨j, c⟩ := l
  simp only at hl
  rcases hl with rfl | rfl | rfl | rfl
  · simp only [elem3, if_true]; exact psi_lel_t01 E hFr c
  · simp only [elem3, if_true, show ((6 : ℕ) = 0) = False from by decide, if_false]
    exact psi_lel_t10 E hFr c
  · simp only [elem3, show ((2 : ℕ) = 0) = False from by decide,
      show ((2 : ℕ) = 6) = False from by decide, if_false, if_true]
    exact psi_lel_t12 E hFr c
  · simp only [elem3, show ((10 : ℕ) = 0) = False from by decide,
      show ((10 : ℕ) = 6) = False from by decide, show ((10 : ℕ) = 2) = False from by decide,
      if_false, if_true]
    exact psi_lel_t21 E hFr c

/-- **ψ-side link.** -/
theorem psiLevi_prod (hθ : ∀ c, θ (θ c) = c) :
    ∀ (w : List (ℕ × F9)), (∀ l ∈ w, l.1 = 0 ∨ l.1 = 6 ∨ l.1 = 2 ∨ l.1 = 10) →
      psiLevi θ hθ ((w.map (elem3 E)).prod) = gw E hFr w
  | [], _ => by simp [gw]
  | l :: w, hw => by
    have h1 := psi_elem3 E hFr (hw l (by simp))
    have h2 := psiLevi_prod hθ w (fun l' hl' => hw l' (by simp [hl']))
    simp only [gw, List.map_cons, List.prod_cons, map_mul] at h2 ⊢
    rw [← h2]
    congr 1

end CFSG.LeanEval.Ore.ThreeFpf
