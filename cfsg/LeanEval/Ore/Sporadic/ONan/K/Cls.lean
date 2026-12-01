module

public import LeanEval.Ore.Sporadic.ONan.K.Rep

/-!
# O'Nan, class certificate of `L3(7):2`: the class-data theorem for a CertKitFast certificate
-/

public section

namespace CFSG.LeanEval.Ore.CertKitFast

open Equiv CFSG.LeanEval.Ore.Sporadic

variable {D : CertData} {Gp : Subgroup (P D.n)} {A B : P D.n}

/-- **Class data.**  Non-identity elements `τ k = W k` of `Gp`, pairwise non-conjugate, with
centraliser bounds `D.Nk k` and `|Gp| ≤ 1 + ∑ |Gp| / Nk`. -/
theorem class_data (F : GpFacts D Gp A B) (hlab : D.labInvOK = true)
    (hcov : D.coverOK = true) (hTs : D.TsOK = true) (hfx : D.fxOK = true) (W : List (List ℕ))
    (hrep : (List.range D.K).all (D.repOK' W) = true) (hsum : D.sumOK = true)
    (hcls : ∀ k < D.K, D.classOK k = true)
    (hpair : ∀ j k, j < D.K → k < D.K → j < k → D.pairOK j k = true ∨ D.pairOK k j = true)
    (hFC : D.FC = []) :
    ∃ τ : Fin D.K → Gp, (∀ k, (τ k : P D.n) = evalG A B (W.getD k [])) ∧ (∀ k, τ k ≠ 1) ∧
      (∀ k, Nat.card (Subgroup.centralizer ({τ k} : Set Gp)) ≤ D.Nk k) ∧
      (∀ j k, j ≠ k → ¬ IsConj (τ j) (τ k)) ∧
      Nat.card Gp ≤ 1 + ∑ k : Fin D.K, Nat.card Gp / D.Nk k := by
  classical
  have hex : ∀ k : Fin D.K, D.E.PR (D.repC k) (evalG A B (W.getD k [])) ∧
      (∀ e < D.pw, D.E.PR ((D.PWlit.getD k []).getD e 0) (evalG A B (W.getD k []) ^ e)) ∧
      evalG A B (W.getD k []) ≠ 1 ∧ D.ordL.getD k 1 ≤ D.pw :=
    fun k => rep_spec' F.toGenFacts W hrep k k.2
  have hG : ∀ k : Fin D.K, evalG A B (W.getD k []) ∈ Gp := fun k => evalG_mem F.toGenFacts _
  let τ : Fin D.K → Gp := fun k => ⟨evalG A B (W.getD k []), hG k⟩
  have hord : ∀ j k : Fin D.K, D.ordK j k ≤ D.pw := fun j k =>
    max_le (hex j).2.2.2 (hex k).2.2.2
  refine ⟨τ, fun k => rfl, fun k h => (hex k).2.2.1 (congrArg Subtype.val h), ?_, ?_, ?_⟩
  · intro k
    exact cent_card F hlab hcov hTs hfx k k.2 _ (hG k) (hex k).1 (hex k).2.1 (hord k k) (hcls k k.2)
  · intro j k hjk
    have key : ∀ j k : Fin D.K, j < k → ¬ IsConj (τ j) (τ k) := by
      intro j k h hc
      rcases hpair j k j.2 k.2 h with hp | hp
      · exact not_conj_noFC F hlab hcov hTs hfx hFC j k j.2 k.2 _ _ (hG j) (hG k) (hex j).1 (hex k).1
          (hex j).2.1 (hex k).2.1 (hord j k) hp hc
      · exact not_conj_noFC F hlab hcov hTs hfx hFC k j k.2 j.2 _ _ (hG k) (hG j) (hex k).1 (hex j).1
          (hex k).2.1 (hex j).2.1 (hord k j) hp hc.symm
    rcases lt_or_gt_of_ne hjk with h | h
    · exact key j k h
    · intro hc; exact key k j h hc.symm
  · haveI : Fintype Gp := Fintype.ofFinite _
    have hcard : Fintype.card Gp = D.order := by
      rw [← Nat.card_eq_fintype_card]; exact F.card
    have hsumF : Fintype.card Gp ≤ 1 + ∑ k : Fin D.K, Fintype.card Gp / D.Nk k.val := by
      rw [hcard]
      unfold CertData.sumOK at hsum
      simpa using hsum
    simpa [Nat.card_eq_fintype_card] using hsumF

end CFSG.LeanEval.Ore.CertKitFast
