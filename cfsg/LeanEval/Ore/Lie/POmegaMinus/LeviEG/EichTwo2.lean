module

public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.EichTwo
public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.Omega

/-!
# Over `𝔽₂`: `zup w, zlow w ∈ Ω` for all `w ∈ W`
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

variable {m : ℕ} {K : Type} [Field K]

theorem eich_nonsing_mem_omega [Finite K] (b c : K) (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    (hc2 : Nat.card K = 2) (e : Idx (m + 1) → K) (he : Q (m + 1) K b c e = 0)
    (hW : ∀ w, IsW w → Bf b c e w = 0) {v : Idx (m + 1) → K} (hv : IsW v)
    (hQ : Q (m + 1) K b c v = 1) :
    eichGL b c e v he (hW v hv) ∈ OmegaM (m + 1) K b c := by
  have h2 := char_two_of_card_two hc2
  have hv0 : v ≠ 0 := by
    rintro rfl
    have : Q (m + 1) K b c (0 : Idx (m + 1) → K) = 0 := by
      have := Q_smul (b := b) (c := c) (0 : K) (0 : Idx (m + 1) → K)
      simpa using this
    rw [this] at hQ; exact zero_ne_one hQ
  obtain ⟨w', hw', hB⟩ := exists_W_dual b c hbc v hv hv0
  have hB1 : Bf b c v w' = 1 := (eq_zero_or_one_of_card_two hc2 _).resolve_left hB
  set t := tvGL b c h2 v with ht
  have htI : t ∈ IsoG (Q (m + 1) K b c) := tvGL_mem b c h2 v hQ
  have hte : act t e = e := by
    rw [ht, act_tvGL]; unfold tvFun
    rw [hW v hv]; simp
  have hactw : act t w' = w' + v := by
    rw [ht, act_tvGL]; unfold tvFun
    rw [Bf_comm, hB1, one_smul]
  have hew' : Bf b c e (act t w') = 0 := by
    rw [hactw, Bf_add_right, hW w' hw', hW v hv, add_zero]
  set E' := eichGL b c e w' he (hW w' hw') with hE'
  have hE'I : E' ∈ IsoG (Q (m + 1) K b c) := eichGL_mem_iso b c _ _ _ _
  have hconj := conj_eichGL b c htI e w' he (hW w' hw') hte hew'
  have hmul : eichGL b c e v he (hW v hv) * E' =
      eichGL b c e (act t w') he hew' := by
    rw [hE', eichGL_mul b c e v w' he (hW v hv) (hW w' hw') (by rw [Bf_add_right, hW v hv, hW w' hw', add_zero])]
    have key : ∀ (a a' : Idx (m + 1) → K) (h : a = a') (h1 : Bf b c e a = 0) (h2 : Bf b c e a' = 0),
        eichGL b c e a he h1 = eichGL b c e a' he h2 := by
      intro a a' h; subst h; intros; rfl
    exact key _ _ (by rw [hactw]; exact add_comm _ _) _ _
  have hc := Subgroup.commutator_mem_commutator (iso_of_isoG' b c htI) (iso_of_isoG' b c hE'I)
  rw [commutatorElement_def, hconj, ← hmul, mul_inv_cancel_right] at hc
  rw [omega_eq]
  exact hc

end CFSG.LeanEval.Ore.OmegaMinus
