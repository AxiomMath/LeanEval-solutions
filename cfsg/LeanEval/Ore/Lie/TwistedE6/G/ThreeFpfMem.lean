module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfLel
public import LeanEval.Ore.Lie.TwistedE6.G.TwoFpfLayer
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePGen

/-!
# Membership of letters and words in root groups and layers (T3-F)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ThreeFpf

open CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Steinberg.TwistedE6 CFSG.Blueprint.Chevalley
  CFSG.LieType.Steinberg CFSG.LieType.Universal CFSG.LeanEval.Ore.TwistedE6Core
  CFSG.LeanEval.Ore.TrialityD4Core

variable {k : Type} [Field k] {θ : k →+* k} (E : Emb k) (hFr : ∀ c, θ c = c ^ 3)

theorem lel_mem_tw {l : ℕ × F9} (h : Good l) :
    lel E hFr l ∈ twistedRootGroup k θ (proj (e6Root l.1)) := by
  unfold lel
  rw [dif_pos h]
  by_cases hf : rhoIdx l.1 = l.1
  · rw [dif_pos hf]; exact xFixed_mem _ _ _ _ _
  · rw [dif_neg hf]; exact xPair_mem _ _ _ _ _

theorem lel_mem_RFil {l : ℕ × F9} (h : Good l) (w : (Fin (twistedDatum k θ).rank → ℤ) →+ ℤ) (m : ℤ)
    (hl : m ≤ w (proj (e6Root l.1))) : lel E hFr l ∈ Datum.RFil (twistedDatum k θ) w m :=
  Layer.mem_Fil (twistedDatum k θ).rootGroup (twistedDatum k θ).roots w
    ((mem_roots_iff k θ).2 (isRoot_proj (isRoot_idx h.1))) hl (lel_mem_tw E hFr h)

theorem gw_mem_RFil (w : (Fin (twistedDatum k θ).rank → ℤ) →+ ℤ) (m : ℤ) :
    ∀ {u : List (ℕ × F9)}, (∀ l ∈ u, Good l ∧ m ≤ w (proj (e6Root l.1))) →
      gw E hFr u ∈ Datum.RFil (twistedDatum k θ) w m
  | [], _ => one_mem _
  | l :: u, hu => by
    rw [gw_cons]
    exact Subgroup.mul_mem _ (lel_mem_RFil E hFr (hu l (by simp)).1 w m (hu l (by simp)).2)
      (gw_mem_RFil w m (fun l' hl' => hu l' (by simp [hl'])))

theorem lel_zero {j : ℕ} (hj : Good (j, (0 : F9))) : lel E hFr (j, (0 : F9)) = 1 := by
  have := gw_eq_of_wmat E hFr (w := [(j, (0 : F9))]) (w' := []) (by simpa using hj) (by simp) (by
    have hc0 : cube (0 : F9) = 0 := by decide
    simp [wmat, lmat, hc0])
  simpa [gw] using this

/-- every element of a twisted root group is a letter -/
theorem lel_of_mem {j : ℕ} (hj : j < 72) {x : fixedGroup k θ}
    (hx : x ∈ twistedRootGroup k θ (proj (e6Root j))) : ∃ c : F9, Good (j, c) ∧ x = lel E hFr (j, c) := by
  by_cases hf : rhoIdx j = j
  · obtain ⟨c, hc, hxc⟩ := (mem_twistedRootGroup_iff_of_fixed θ (isRoot_idx hj) rfl
      ((rho_fix_iff hj).2 hf) x).1 hx
    obtain ⟨c0, rfl⟩ := E.surj c
    have h2 : cube c0 = c0 := E.inj (by rw [← Emb.theta E hFr, hc])
    have key : ∀ c : F9, cube c = c → c.b = 0 := by decide
    have hg : Good (j, c0) := ⟨hj, fun _ => key c0 h2⟩
    refine ⟨c0, hg, ?_⟩
    unfold lel
    rw [dif_pos hg, dif_pos hf]
    exact Subtype.ext (hxc.trans (xFixed_val θ _ _ _ _).symm)
  · obtain ⟨c, hxc⟩ := (mem_twistedRootGroup_iff_of_pair θ (isRoot_idx hj) rfl
      (fun h => hf ((rho_fix_iff hj).1 h)) x).1 hx
    obtain ⟨c0, rfl⟩ := E.surj c
    have hg : Good (j, c0) := ⟨hj, fun h => absurd h hf⟩
    refine ⟨c0, hg, ?_⟩
    unfold lel
    rw [dif_pos hg, dif_neg hf]
    exact Subtype.ext (hxc.trans (xPair_val θ _ _ _ _).symm)

end CFSG.LeanEval.Ore.ThreeFpf
