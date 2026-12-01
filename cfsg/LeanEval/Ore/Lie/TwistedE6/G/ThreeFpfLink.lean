module

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1LinkPsi
public import LeanEval.Ore.Lie.TwistedE6.G.RGNode1
public import LeanEval.Ore.Lie.TwistedE6.G.DirtMat

/-!
# ²E₆(3), node 1: `Node1Pi (c₁, c₃)` as a word of letters (T3-F)

ρ-side: `CFSG.LeanEval.Ore.TwistedE6Core.rho hθ j3 (uSL a)`, `CFSG.LeanEval.Ore.TwistedE6Core.rho hθ j3 (vSL a)` are the letters at roots `α₂` (index `1`) and `-α₂` (index `8`);
ψ-side: `Cov1LinkPsi`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ThreeFpf

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.RootSystem CFSG.ClassicalInvolution.ModelFacts CFSG.LieType.Universal
  MinData.Valid CFSG.LeanEval.Ore.TwistedE6Core CFSG.LeanEval.Ore.ThreeFpf.F9
open scoped MatrixGroups

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (E : Emb k) (hFr : ∀ c, θ c = c ^ 3)

theorem phi_fix (E : Emb k) (hFr : ∀ c, θ c = c ^ 3) (c : F9) (hb : c.b = 0) : θ (E.phi c) = E.phi c := by
  rw [Emb.theta E hFr, F9.cube_of_b _ hb]

/-- the point of the fixed field `Apar θ j3` given by `c ∈ F₃ ⊂ F₉` -/
@[expose] def fpt (c : F9) (hb : c.b = 0) : Apar θ j3 :=
  (⟨E.phi c, phi_fix E hFr c hb⟩ : fixedFieldE6 θ)

open Classical in
/-- the `SL₂(Apar)` elementary matrix of an `α₂`-letter -/
@[expose] def elem2 (l : ℕ × F9) : SL(2, Apar θ j3) :=
  if h : l.2.b = 0 then
    (if l.1 = 1 then uSL (fpt E hFr l.2 h) else if l.1 = 8 then vSL (fpt E hFr l.2 h) else 1)
  else 1

theorem e6Root_1 : e6Root 1 = Pi.single (nd 1) 1 := by decide
theorem e6Root_8 : e6Root 8 = -Pi.single (nd 1) 1 := by decide

theorem rho_u (hθ : ∀ c, θ (θ c) = c) (c : F9) (hb : c.b = 0) :
    CFSG.LeanEval.Ore.TwistedE6Core.rho hθ j3 (uSL (fpt E hFr c hb)) = lel E hFr (1, c) := by
  have hg : Good (1, c) := ⟨by norm_num, fun _ => hb⟩
  refine Subtype.ext (Subtype.ext (Units.ext ?_))
  have h2 := endo_lel E hFr hg
  have h3 : emap (lel E hFr (1, c)) = 1 + E.phi c • e6Data.rootOp k (e6Root 1) := by
    rw [h2, lmat, if_pos (show rhoIdx 1 = 1 by decide), map_add, map_one, Psi_smul,
      ← rootOp_eq E (by norm_num : 1 < 72)]
  have h4 : mat (xx hθ j3 (fpt E hFr c hb)) = 1 + E.phi c • e6Data.rootOp k (e6Root 1) := by
    rw [mat_xx]
    simp [j3, par, par', Eo, Eo', nodeR, fpt, e6Root_1]
  exact h4.trans h3.symm

theorem rho_v (hθ : ∀ c, θ (θ c) = c) (c : F9) (hb : c.b = 0) :
    CFSG.LeanEval.Ore.TwistedE6Core.rho hθ j3 (vSL (fpt E hFr c hb)) = lel E hFr (8, c) := by
  have hg : Good (8, c) := ⟨by norm_num, fun _ => hb⟩
  refine Subtype.ext (Subtype.ext (Units.ext ?_))
  have h2 := endo_lel E hFr hg
  have h3 : emap (lel E hFr (8, c)) = 1 + E.phi c • e6Data.rootOp k (e6Root 8) := by
    rw [h2, lmat, if_pos (show rhoIdx 8 = 8 by decide), map_add, map_one, Psi_smul,
      ← rootOp_eq E (by norm_num : 8 < 72)]
  have h4 : mat (yy hθ j3 (fpt E hFr c hb)) = 1 + E.phi c • e6Data.rootOp k (e6Root 8) := by
    rw [mat_yy]
    simp [j3, par, par', Fo, Fo', nodeR, fpt, e6Root_8]
  exact h4.trans h3.symm

theorem rho_elem2 (hθ : ∀ c, θ (θ c) = c) {l : ℕ × F9} (h : (l.1 = 1 ∨ l.1 = 8) ∧ l.2.b = 0) :
    CFSG.LeanEval.Ore.TwistedE6Core.rho hθ j3 (elem2 E hFr l) = lel E hFr l := by
  obtain ⟨j, c⟩ := l
  obtain ⟨hj, hb⟩ := h
  simp only at hj hb
  unfold elem2
  rw [dif_pos hb]
  rcases hj with rfl | rfl
  · simp only [if_true]; exact rho_u E hFr hθ c hb
  · simp only [show ((8 : ℕ) = 1) = False from by decide, if_false, if_true]
    exact rho_v E hFr hθ c hb

theorem rho_prod2 (hθ : ∀ c, θ (θ c) = c) :
    ∀ (w : List (ℕ × F9)), (∀ l ∈ w, (l.1 = 1 ∨ l.1 = 8) ∧ l.2.b = 0) →
      CFSG.LeanEval.Ore.TwistedE6Core.rho hθ j3 ((w.map (elem2 E hFr)).prod) = gw E hFr w
  | [], _ => by simp [gw]
  | l :: w, hw => by
    have h1 := rho_elem2 E hFr hθ (hw l (by simp))
    have h2 := rho_prod2 hθ w (fun l' hl' => hw l' (by simp [hl']))
    simp only [gw, List.map_cons, List.prod_cons, map_mul] at h2 ⊢
    rw [← h2]
    congr 1

/-- **`Node1Pi` on a pair given as words.** -/
theorem node1Pi_eq_gw (hθ : ∀ c, θ (θ c) = c) (c1 : SL(2, Apar θ j3)) (c3 : SL(3, k))
    (w2 w3 : List (ℕ × F9)) (hw2 : ∀ l ∈ w2, (l.1 = 1 ∨ l.1 = 8) ∧ l.2.b = 0)
    (hw3 : ∀ l ∈ w3, l.1 = 0 ∨ l.1 = 6 ∨ l.1 = 2 ∨ l.1 = 10)
    (h2 : c1 = (w2.map (elem2 E hFr)).prod) (h3 : c3 = (w3.map (elem3 E)).prod) :
    Node1Pi hθ (c1, c3) = gw E hFr (w2 ++ w3) := by
  rw [Node1Pi_apply, h2, h3, rho_prod2 E hFr hθ w2 hw2, psiLevi_prod E hFr hθ w3 hw3, gw_append]

end CFSG.LeanEval.Ore.ThreeFpf
