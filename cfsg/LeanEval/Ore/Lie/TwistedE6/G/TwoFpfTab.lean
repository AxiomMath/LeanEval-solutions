module

public import LeanEval.Ore.Lie.TwistedE6.G.TwoFpfMem
public import LeanEval.Ore.Lie.TwistedE6.G.TwoFpfWitData

/-!
# Layer surjectivity from a witness table (T2-F)

`hsurj_tab`: if a table of witnesses `x = [f, y] m` (`WEntry`) covers all root elements of weight `L`
for the weight `w β = s * β 3`, then `[f, ·]` hits every root element of weight `L` modulo `RFil (L+1)`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwoFpf

open CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Steinberg.TwistedE6 CFSG.Blueprint.Chevalley
  CFSG.LieType.Steinberg CFSG.LieType.Universal CFSG.LeanEval.Ore.TwistedE6Core
  CFSG.LeanEval.Ore.TrialityD4Core

/-- the level at relative node 3 of the `F₄` image of the `j`-th `E₆` root -/
@[expose] def lvl (j : ℕ) : ℤ := proj (e6Root j) (nf 3)

/-- entries are well-formed and in the right layers -/
@[expose] def TabA (s L : ℤ) (tab : List WEntry) : Prop :=
  ∀ e ∈ tab, Good e.x ∧ s * lvl e.x.1 = L ∧ (∀ l ∈ e.Y, Good l ∧ L ≤ s * lvl l.1) ∧
      (∀ l ∈ e.M, Good l ∧ L + 1 ≤ s * lvl l.1)

/-- the entry `e` covers the letter `(j, c)` (directly or via the `ρ`-partner) -/
@[expose] def Covers (j : ℕ) (c : F4) (e : WEntry) : Prop :=
  e.x = (j, c) ∨ (e.x = (rhoIdx j, c * c) ∧ rhoIdx j ≠ j)

instance (j : ℕ) (c : F4) (e : WEntry) : Decidable (Covers j c e) := by
  unfold Covers; infer_instance

/-- every root element of the layer is covered (up to the `ρ`-partner) -/
@[expose] def TabB (s L : ℤ) (tab : List WEntry) : Prop :=
  ∀ j < 72, ∀ c : F4, s * lvl j = L → Good (j, c) → c ≠ .z →
      ∃ e ∈ tab, Covers j c e

instance (s L : ℤ) (tab : List WEntry) : Decidable (TabA s L tab) := by
  unfold TabA; infer_instance

instance (s L : ℤ) (tab : List WEntry) : Decidable (TabB s L tab) := by
  unfold TabB; infer_instance

theorem fWord_goodA : ∀ l ∈ fWord, Good l := by decide +kernel

theorem rhoIdx_invol : ∀ j < 72, rhoIdx (rhoIdx j) = j := by decide +kernel

set_option maxRecDepth 100000 in
theorem rho_swap : ∀ j < 72, ∀ c : F4, rhoIdx j ≠ j →
    wmatS [(j, c)] = wmatS [(rhoIdx j, c * c)] := by decide +kernel

variable {k : Type} [Field k] {θ : k →+* k} (E : Emb k) (hFr : ∀ c, θ c = c ^ 2)

theorem lel_rho {j : ℕ} {c : F4} (h : Good (j, c)) (hne : rhoIdx j ≠ j) :
    lel E hFr (j, c) = lel E hFr (rhoIdx j, c * c) := by
  have h2 : Good (rhoIdx j, c * c) := ⟨rhoIdx_lt h.1, fun hh => (hne (by
    have := rhoIdx_invol j h.1
    rwa [hh] at this)).elim⟩
  have := gw_eq_of_wmat E hFr (w := [(j, c)]) (w' := [(rhoIdx j, c * c)]) (by simpa using h)
    (by simpa using h2) (by rw [← wmatS_eq, ← wmatS_eq]; exact rho_swap j h.1 c hne)
  simpa [gw] using this

theorem hsurj_tab (w : (Fin (twistedDatum k θ).rank → ℤ) →+ ℤ) (s : ℤ)
    (hw : ∀ β, w β = s * β (nf 3)) (L : ℤ) (tab : List WEntry)
    (hA : TabA s L tab) (hB : TabB s L tab) (hok : ∀ e ∈ tab, e.okS) :
    ∀ α ∈ (twistedDatum k θ).roots, w α = L → ∀ x ∈ (twistedDatum k θ).rootGroup α,
      ∃ y ∈ Datum.RFil (twistedDatum k θ) w L,
        (gw E hFr fWord * y * (gw E hFr fWord)⁻¹ * y⁻¹)⁻¹ * x ∈
          Datum.RFil (twistedDatum k θ) w (L + 1) := by
  intro α hα hwα x hx
  obtain ⟨α₀, hα₀, hp⟩ := exists_proj_eq ((mem_roots_iff k θ).1 hα)
  obtain ⟨j, hj, rfl⟩ := RootCertificate.exists_root_eq (Tag.rootCertificate_check .E6) hα₀
  have hj72 : j < 72 := by rwa [e6_len] at hj
  subst hp
  obtain ⟨c0, hg, rfl⟩ := lel_of_mem E hFr hj72 hx
  by_cases hz : c0 = .z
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
    have hgood : ∀ l ∈ fWord ++ e.Y ++ fWord.reverse ++ e.Y.reverse ++ e.M, Good l := by
      intro l hl
      simp only [List.mem_append, List.mem_reverse] at hl
      rcases hl with ((( hl | hl) | hl) | hl) | hl
      · exact fWord_goodA l hl
      · exact (hY l hl).1
      · exact fWord_goodA l hl
      · exact (hY l hl).1
      · exact (hM l hl).1
    have heq := gw_eq_of_wmat E hFr hgood (w' := [e.x]) (by simpa using hgx) (by
      rw [← wmatS_eq, ← wmatS_eq]; exact hok e he)
    have hfi : (gw E hFr fWord)⁻¹ = gw E hFr fWord.reverse := gw_inv E hFr fWord_goodA
    have hyi : (gw E hFr e.Y)⁻¹ = gw E hFr e.Y.reverse := gw_inv E hFr (fun l hl => (hY l hl).1)
    have key : gw E hFr fWord * gw E hFr e.Y * (gw E hFr fWord)⁻¹ * (gw E hFr e.Y)⁻¹ *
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

end CFSG.LeanEval.Ore.TwoFpf
