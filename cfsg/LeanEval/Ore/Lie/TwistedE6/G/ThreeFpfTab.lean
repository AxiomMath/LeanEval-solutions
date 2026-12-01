module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfMem
public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitData

/-!
# Layer surjectivity from a witness table (T3-F)

`hsurj_tab`: if a table of witnesses `x = [f, y] m` (`WEntry`) covers all root elements of weight `L`
for the weight `w β = s * β 3`, then `[f, ·]` hits every root element of weight `L` modulo `RFil (L+1)`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ThreeFpf

open CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Steinberg.TwistedE6 CFSG.Blueprint.Chevalley
  CFSG.LieType.Steinberg CFSG.LieType.Universal CFSG.LeanEval.Ore.TwistedE6Core
  CFSG.LeanEval.Ore.TrialityD4Core

/-- the level at relative node 1 of the `F₄` image of the `j`-th `E₆` root -/
@[expose] def lvl (j : ℕ) : ℤ := proj (e6Root j) (nf 1)

/-- entries are well-formed and in the right layers -/
@[expose] def TabA (s L : ℤ) (tab : List WEntry) : Prop :=
  ∀ e ∈ tab, Good e.x ∧ s * lvl e.x.1 = L ∧ (∀ l ∈ e.Y, Good l ∧ L ≤ s * lvl l.1) ∧
      (∀ l ∈ e.M, Good l ∧ L + 1 ≤ s * lvl l.1)

/-- the entry `e` covers the letter `(j, c)` (directly or via the `ρ`-partner) -/
@[expose] def Covers (j : ℕ) (c : F9) (e : WEntry) : Prop :=
  e.x = (j, c) ∨ (e.x = (rhoIdx j, epsF j * cube c) ∧ rhoIdx j ≠ j)

instance (j : ℕ) (c : F9) (e : WEntry) : Decidable (Covers j c e) := by
  unfold Covers; infer_instance

/-- every root element of the layer is covered (up to the `ρ`-partner) -/
@[expose] def TabB (s L : ℤ) (tab : List WEntry) : Prop :=
  ∀ j < 72, ∀ c : F9, s * lvl j = L → Good (j, c) → c ≠ 0 →
      ∃ e ∈ tab, Covers j c e

instance (s L : ℤ) (tab : List WEntry) : Decidable (TabA s L tab) := by
  unfold TabA; infer_instance

instance (s L : ℤ) (tab : List WEntry) : Decidable (TabB s L tab) := by
  unfold TabB; infer_instance

theorem rhoIdx_invol : ∀ j < 72, rhoIdx (rhoIdx j) = j := by decide +kernel

variable {k : Type} [Field k] {θ : k →+* k} (E : Emb k) (hFr : ∀ c, θ c = c ^ 3)

theorem eps_facts : ∀ j < 72, rhoIdx j ≠ j →
    epsF (rhoIdx j) * epsF j = 1 ∧ epsF j * epsF j = 1 ∧ cube (epsF j) = epsF j := by
  decide +kernel

theorem cube_cube_c (x : F9) : cube (cube x) = x := F9.cube_cube x

theorem cube_mul (x y : F9) : cube (x * y) = cube x * cube y := by
  unfold cube; ring

theorem lel_val_pair' {l : ℕ × F9} (h : Good l) (hf : rhoIdx l.1 ≠ l.1) :
    (lel E hFr l : e6Data_valid.minGroup k) = e6Data_valid.xm k (e6Root l.1) (E.phi l.2) *
      e6Data_valid.xm k (e6Root (rhoIdx l.1)) (E.phi (epsF l.1) * θ (E.phi l.2)) := by
  unfold lel
  rw [dif_pos h, dif_neg hf, xPair_val, rho_idx h.1, twistSign_cast' E h.1]

theorem lel_rho {j : ℕ} {c : F9} (h : Good (j, c)) (hne : rhoIdx j ≠ j) :
    lel E hFr (j, c) = lel E hFr (rhoIdx j, epsF j * cube c) := by
  have hinv := rhoIdx_invol j h.1
  have hne' : rhoIdx (rhoIdx j) ≠ rhoIdx j := fun hh => hne (by rw [hinv] at hh; exact hh.symm)
  have h2 : Good (rhoIdx j, epsF j * cube c) := ⟨rhoIdx_lt h.1, fun hh => (hne' hh).elim⟩
  obtain ⟨he1, he2, he3⟩ := eps_facts j h.1 hne
  apply Subtype.ext
  rw [lel_val_pair' E hFr h hne, lel_val_pair' E hFr h2 hne', hinv]
  have a1 : E.phi (epsF j * cube c) = E.phi (epsF j) * θ (E.phi c) := by
    rw [map_mul, Emb.theta E hFr]
  have a2 : E.phi (epsF (rhoIdx j)) * θ (E.phi (epsF j * cube c)) = E.phi c := by
    rw [Emb.theta E hFr, cube_mul, he3, cube_cube_c, ← map_mul, ← mul_assoc, he1, one_mul]
  show e6Data_valid.xm k (e6Root j) (E.phi c) *
      e6Data_valid.xm k (e6Root (rhoIdx j)) (E.phi (epsF j) * θ (E.phi c)) =
    e6Data_valid.xm k (e6Root (rhoIdx j)) (E.phi (epsF j * cube c)) *
      e6Data_valid.xm k (e6Root j) (E.phi (epsF (rhoIdx j)) * θ (E.phi (epsF j * cube c)))
  rw [a2, a1]
  have hc := (commute_xm_rho (k := k) (isRoot_idx h.1) (fun hh => hne ((rho_fix_iff h.1).1 hh))
    (E.phi c) (E.phi (epsF j) * θ (E.phi c))).eq
  rw [rho_idx h.1] at hc
  exact hc

theorem good_wneg {w : List (ℕ × F9)} (h : ∀ l ∈ w, Good l) : ∀ l ∈ wneg w, Good l := by
  intro l hl
  simp only [wneg, List.mem_map, List.mem_reverse] at hl
  obtain ⟨l', hl', rfl⟩ := hl
  exact good_neg (h l' hl')

theorem hsurj_tab (cW : List (ℕ × F9)) (hcG : ∀ l ∈ cW, Good l)
    (w : (Fin (twistedDatum k θ).rank → ℤ) →+ ℤ) (s : ℤ)
    (hw : ∀ β, w β = s * β (nf 1)) (L : ℤ) (tab : List WEntry)
    (hA : TabA s L tab) (hB : TabB s L tab) (hok : ∀ e ∈ tab, e.okS cW) :
    ∀ α ∈ (twistedDatum k θ).roots, w α = L → ∀ x ∈ (twistedDatum k θ).rootGroup α,
      ∃ y ∈ Datum.RFil (twistedDatum k θ) w L,
        (gw E hFr cW * y * (gw E hFr cW)⁻¹ * y⁻¹)⁻¹ * x ∈
          Datum.RFil (twistedDatum k θ) w (L + 1) := by
  intro α hα hwα x hx
  obtain ⟨α₀, hα₀, hp⟩ := exists_proj_eq ((mem_roots_iff k θ).1 hα)
  obtain ⟨j, hj, rfl⟩ := RootCertificate.exists_root_eq (Tag.rootCertificate_check .E6) hα₀
  have hj72 : j < 72 := by rwa [e6_len] at hj
  subst hp
  obtain ⟨c0, hg, rfl⟩ := lel_of_mem E hFr hj72 hx
  by_cases hz : c0 = 0
  · subst hz
    rw [lel_zero E hFr hg]
    exact ⟨1, one_mem _, by simpa using one_mem _⟩
  · have hlev : s * lvl j = L := ((hw (proj (e6Root j))).symm).trans hwα
    obtain ⟨e, he, hcov⟩ := hB j hj72 c0 hlev hg hz
    have hx_e : lel E hFr (j, c0) = lel E hFr e.x := by
      rcases hcov with h | ⟨h, hne⟩
      · rw [h]
      · rw [h, lel_rho E hFr hg hne]
    obtain ⟨hgx, hlx, hY, hM⟩ := hA e he
    have hYg : ∀ l ∈ e.Y, Good l := fun l hl => (hY l hl).1
    have hgood : ∀ l ∈ cW ++ e.Y ++ wneg cW ++ wneg e.Y ++ e.M, Good l := by
      intro l hl
      simp only [List.mem_append] at hl
      rcases hl with ((( hl | hl) | hl) | hl) | hl
      · exact hcG l hl
      · exact hYg l hl
      · exact good_wneg hcG l hl
      · exact good_wneg hYg l hl
      · exact (hM l hl).1
    have heq := gw_eq_of_wmat E hFr hgood (w' := [e.x]) (by simpa using hgx) (by
      rw [← wmatS_eq, ← wmatS_eq, ← toMat_wmatL, ← toMat_wmatL]
      exact congrArg toMat (hok e he))
    have hfi : (gw E hFr cW)⁻¹ = gw E hFr (wneg cW) := gw_inv E hFr hcG
    have hyi : (gw E hFr e.Y)⁻¹ = gw E hFr (wneg e.Y) := gw_inv E hFr hYg
    have key : gw E hFr cW * gw E hFr e.Y * (gw E hFr cW)⁻¹ * (gw E hFr e.Y)⁻¹ *
        gw E hFr e.M = lel E hFr e.x := by
      rw [hfi, hyi]
      have := heq
      rw [gw_append, gw_append, gw_append, gw_append] at this
      simpa [gw] using this
    have hyR : gw E hFr e.Y ∈ Datum.RFil (twistedDatum k θ) w L :=
      gw_mem_RFil E hFr w L (fun l hl => ⟨(hY l hl).1, (hY l hl).2.trans_eq (hw _).symm⟩)
    have hmR : gw E hFr e.M ∈ Datum.RFil (twistedDatum k θ) w (L + 1) :=
      gw_mem_RFil E hFr w (L + 1) (fun l hl => ⟨(hM l hl).1, (hM l hl).2.trans_eq (hw _).symm⟩)
    refine ⟨gw E hFr e.Y, hyR, ?_⟩
    rw [hx_e, ← key, mul_assoc, inv_mul_cancel_left]
    exact hmR

end CFSG.LeanEval.Ore.ThreeFpf
