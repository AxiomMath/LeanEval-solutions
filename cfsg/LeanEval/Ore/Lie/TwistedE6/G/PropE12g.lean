module

public import LeanEval.Ore.Lie.TwistedE6.G.PropE12f
public import LeanEval.Ore.Lie.TwistedE6.G.PropPath

/-!
# ²E₆ I3(C): the two `EdgeStep` instances across the double edge `1 – 2`

* `e6t_E12`: existing coordinate at `j=1` (`{α₃,α₅}`), new coordinate at `j=2` (`α₄`), `S = ∅`.
* `e6t_E21`: existing coordinate at `j=2`, new at `j=1`, preserving the coordinate at `j=3`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.TauCetiBridge.BigCell CFSG.ClassicalInvolution.ModelFacts
  CFSG.LieType.Steinberg.Adjoint CFSG.LeanEval.Ore.GaussAbstract

open CFSG.LeanEval.Ore.Chev (Fjk Ecoord)

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)
  {bad : Fin (Tag.rank .F4) → Fin (Tag.rank .F4) → ℕ}

theorem H2wrap_A (hq : 5 ≤ Nat.card (fixedFieldE6 θ)) (hFr : ∀ c, θ c = c ^ Nat.card (fixedFieldE6 θ))
    (hk3 : 3 ≤ Nat.card k) (U1 : fixedGroup k θ) (bk : Apar θ ⟨1, by decide⟩)
    (bj : Apar θ ⟨2, by decide⟩)
    (hCk : (e6tCore hθ bad).Coord ⟨1, by decide⟩ U1 bk)
    (hCj : (e6tCore hθ bad).Coord ⟨2, by decide⟩ U1 bj) (hΦ : PhiA U1 ≠ 0) :
    ∃ B : Finset (Apar θ ⟨1, by decide⟩), B.card ≤ 2 * (1 + Nat.card (fixedFieldE6 θ)) ∧
      ∀ w ∉ B, ∀ c : Apar θ ⟨2, by decide⟩,
        (e6tCore hθ bad).Coord ⟨2, by decide⟩
          ((e6tCore hθ bad).y ⟨1, by decide⟩ (-w) * (U1 * (e6tCore hθ bad).x ⟨1, by decide⟩ (-bk)) *
            (e6tCore hθ bad).y ⟨1, by decide⟩ w) c → c ≠ 0 := by
  obtain ⟨B, hBc, hB⟩ := H2_A hθ (Nat.card (fixedFieldE6 θ)) hq hFr hk3 U1 bk (aKp θ ⟨2, by decide⟩ bj)
    (coord_unt_1 hθ hCk).1 (coord_unt_2 hθ hCj) hΦ
  refine ⟨B, hBc, fun w hw c hc => ?_⟩
  have h1 : Ecoord Tag.E6 k (nd 3) (psiAd (yy hθ ⟨1, by decide⟩ (-w) *
        (U1 * xx hθ ⟨1, by decide⟩ (-bk)) * yy hθ ⟨1, by decide⟩ w)) = aKp θ ⟨2, by decide⟩ c :=
    (coord_unt_2 hθ hc).E
  intro hc0
  apply hB w hw
  exact h1.trans (by rw [hc0]; rfl)

theorem H2wrap_B (U1 : fixedGroup k θ) (bk : Apar θ ⟨2, by decide⟩) (bj : Apar θ ⟨1, by decide⟩)
    (hCk : (e6tCore hθ bad).Coord ⟨2, by decide⟩ U1 bk)
    (hCj : (e6tCore hθ bad).Coord ⟨1, by decide⟩ U1 bj) (hΦ : PhiB U1 ≠ 0) :
    ∃ B : Finset (Apar θ ⟨2, by decide⟩), B.card ≤ 1 ∧
      ∀ w ∉ B, ∀ c : Apar θ ⟨1, by decide⟩,
        (e6tCore hθ bad).Coord ⟨1, by decide⟩
          ((e6tCore hθ bad).y ⟨2, by decide⟩ (-w) * (U1 * (e6tCore hθ bad).x ⟨2, by decide⟩ (-bk)) *
            (e6tCore hθ bad).y ⟨2, by decide⟩ w) c → c ≠ 0 := by
  obtain ⟨B, hBc, hB⟩ := H2_B hθ U1 bk bj (coord_unt_2 hθ hCk) (coord_unt_1 hθ hCj).1 hΦ
  refine ⟨B, hBc, fun w hw c hc => ?_⟩
  have h1 : Ecoord Tag.E6 k (nd 2) (psiAd (yy hθ ⟨2, by decide⟩ (-w) *
        (U1 * xx hθ ⟨2, by decide⟩ (-bk)) * yy hθ ⟨2, by decide⟩ w)) = c :=
    (coord_unt_1 hθ hc).1.E
  intro hc0
  exact hB w hw (h1.trans hc0)

theorem e6t_E12 (hdirt : DirtProp (e6tCore hθ bad)) (hq : 5 ≤ Nat.card (fixedFieldE6 θ))
    (hFr : ∀ c, θ c = c ^ Nat.card (fixedFieldE6 θ))
    (hcard : Nat.card k = Nat.card (fixedFieldE6 θ) ^ 2) :
    EdgeStep (e6tCore hθ bad) ⟨2, by decide⟩ ⟨1, by decide⟩ ∅ := by
  intro V T U hV hT hU bk hbk hC hS
  obtain ⟨N, hN, hH1⟩ := H1_A (hθ := hθ)
  have hq2 : 25 ≤ Nat.card k := by rw [hcard]; nlinarith
  have hAk : 2 * (1 + Nat.card (fixedFieldE6 θ)) + 2 +
      ∑ i ∈ (∅ : Finset (Fin (Tag.rank .F4))).erase ⟨1, by decide⟩,
        (e6tCore hθ bad).bad ⟨1, by decide⟩ i ≤ Nat.card (Apar θ ⟨1, by decide⟩) := by
    simp only [Finset.erase_empty, Finset.sum_empty, add_zero]
    change _ ≤ Nat.card k
    rw [hcard]; nlinarith
  obtain ⟨kk, -, V', T', U', he, hV', hT', hU', hk, hj, -⟩ :=
    propagate_abs_S (e6tCore hθ bad) hdirt (j := ⟨2, by decide⟩) (k := ⟨1, by decide⟩) (by decide) ∅
      (Finset.notMem_empty _) (fixedFieldE6 θ).subtype (RingHom.id k) Subtype.val_injective
      Function.injective_id (PhiA (θ := θ)) N hN
      (fun U a s b hb => hH1 U a s b (coord_unt_1 hθ hb).1)
      (2 * (1 + Nat.card (fixedFieldE6 θ)))
      (fun U1 bk bj _ hCk hCj hbk hΦ => H2wrap_A hθ hq hFr (by omega) U1 bk bj hCk hCj hΦ)
      (by change 3 ≤ Nat.card (fixedFieldE6 θ); omega) hAk
      hV hT hU hbk hC hS
  exact ⟨kk, V', T', U', he, hV', hT', hU', hk, hj, fun i hi => absurd hi (Finset.notMem_empty i)⟩

theorem e6t_E21 (hdirt : DirtProp (e6tCore hθ bad)) (hq : 5 ≤ Nat.card (fixedFieldE6 θ))
    (hcard : Nat.card k = Nat.card (fixedFieldE6 θ) ^ 2)
    (hbad : bad ⟨2, by decide⟩ ⟨3, by decide⟩ ≤ 1) :
    EdgeStep (e6tCore hθ bad) ⟨1, by decide⟩ ⟨2, by decide⟩ {⟨3, by decide⟩} := by
  intro V T U hV hT hU bk hbk hC hS
  obtain ⟨N, hN, hH1⟩ := H1_B (hθ := hθ)
  have hq2 : 25 ≤ Nat.card k := by rw [hcard]; nlinarith
  have hAk : 1 + 2 + ∑ i ∈ ({⟨3, by decide⟩} : Finset (Fin (Tag.rank .F4))).erase ⟨2, by decide⟩,
      (e6tCore hθ bad).bad ⟨2, by decide⟩ i ≤ Nat.card (Apar θ ⟨2, by decide⟩) := by
    rw [Finset.erase_eq_of_notMem (by simp [Fin.ext_iff]), Finset.sum_singleton]
    change 1 + 2 + bad ⟨2, by decide⟩ ⟨3, by decide⟩ ≤ Nat.card (fixedFieldE6 θ)
    omega
  obtain ⟨kk, -, V', T', U', he, hV', hT', hU', hk, hj, hS'⟩ :=
    propagate_abs_S (e6tCore hθ bad) hdirt (j := ⟨1, by decide⟩) (k := ⟨2, by decide⟩) (by decide)
      {⟨3, by decide⟩} (by simp [Fin.ext_iff]) (RingHom.id k) (fixedFieldE6 θ).subtype
      Function.injective_id Subtype.val_injective (PhiB (θ := θ)) N hN
      (fun U a s b hb => hH1 U a s b (coord_unt_2 hθ hb))
      1
      (fun U1 bk bj _ hCk hCj hbk hΦ => H2wrap_B hθ U1 bk bj hCk hCj hΦ)
      (by change 3 ≤ Nat.card k; omega) hAk
      hV hT hU hbk hC hS
  exact ⟨kk, V', T', U', he, hV', hT', hU', hk, hj, hS'⟩

end CFSG.LeanEval.Ore.TwistedE6Core
