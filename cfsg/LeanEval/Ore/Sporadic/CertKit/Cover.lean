module

public import LeanEval.Ore.Sporadic.CertKit.Chain

/-!
# CertKit: class-product cover certificates

Variant of `ore_of_certs` in which each class representative is a product
`(x f x⁻¹) (y f y⁻¹)` of two conjugates of a fixed element `f` (an SLP node `fN`), instead of a
commutator.  Conclusion: every element of `Gp` is such a product.  `RN` is an SLP node with
`R f R⁻¹ = f⁻¹` (to cover the identity).
-/

public section

namespace CFSG.LeanEval.Ore.CertKit

open Equiv CFSG.LeanEval.Ore.Sporadic

variable {D : CertData} {Gp : Subgroup (P D.n)} {A B : P D.n}

/-- Representative check: `c = (x f x⁻¹)(y f y⁻¹)`. -/
@[expose] def CertData.repOKf (D : CertData) (fN : ℕ) (k : ℕ) : Bool :=
  let c := (D.Eall.getD (D.repNode.getD k 0) (D.E.idC, D.E.idC)).1
  let X := D.Eall.getD (D.xNode.getD k 0) (D.E.idC, D.E.idC)
  let Y := D.Eall.getD (D.yNode.getD k 0) (D.E.idC, D.E.idC)
  let F := D.Eall.getD fN (D.E.idC, D.E.idC)
  (D.PWlit.getD k [] == powL D.E c D.pw (D.E.idC)) && ((D.PWlit.getD k []).getD 1 0 == c) &&
    ((List.range D.n).any fun y => D.E.dg c y != y) &&
    (c == D.E.mc (D.E.mc (D.E.mc X.1 F.1) X.2) (D.E.mc (D.E.mc Y.1 F.1) Y.2)) &&
    decide (D.ordL.getD k 1 ≤ D.pw) && decide (2 ≤ D.pw)

/-- `R f R⁻¹ = f⁻¹`. -/
@[expose] def CertData.realOK (D : CertData) (fN RN : ℕ) : Bool :=
  let R := D.Eall.getD RN (D.E.idC, D.E.idC)
  let F := D.Eall.getD fN (D.E.idC, D.E.idC)
  D.E.mc (D.E.mc R.1 F.1) R.2 == F.2

/-- A representative passing `repOKf fN` is a nontrivial element `τ ∈ Gp` with tabulated powers that is a product `x f x⁻¹ · y f y⁻¹` of two conjugates of the element `f` coded by `Eall[fN]`. -/
theorem rep_specf (F : GenFacts D Gp A B) (fN : ℕ)
    (hrep : (List.range D.K).all (D.repOKf fN) = true)
    (k : ℕ) (hk : k < D.K) :
    ∃ f ∈ Gp, ∃ τ ∈ Gp, D.E.PR (D.Eall.getD fN (D.E.idC, D.E.idC)).1 f ∧ D.E.PR (D.repC k) τ ∧
      (∀ e < D.pw, D.E.PR ((D.PWlit.getD k []).getD e 0) (τ ^ e)) ∧
      τ ≠ 1 ∧ D.ordL.getD k 1 ≤ D.pw ∧
      ∃ x ∈ Gp, ∃ y ∈ Gp, τ = x * f * x⁻¹ * (y * f * y⁻¹) := by
  have h := (List.all_eq_true.1 hrep) k (List.mem_range.2 hk)
  unfold CertData.repOKf at h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq,
    List.any_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hpw, h1⟩, ⟨y0, hy0, hne⟩⟩, hcomm⟩, hord⟩, -⟩ := h
  obtain ⟨τ, hτG, hτc, -⟩ := (Eall_valid F).getD (D.repNode.getD k 0)
  obtain ⟨σx, hxG, hxc, hxd⟩ := (Eall_valid F).getD (D.xNode.getD k 0)
  obtain ⟨σy, hyG, hyc, hyd⟩ := (Eall_valid F).getD (D.yNode.getD k 0)
  obtain ⟨f, hfG, hfc, hfd⟩ := (Eall_valid F).getD fN
  have hmn := F.hmn
  have hrC : D.repC k = (D.Eall.getD (D.repNode.getD k 0) (D.E.idC, D.E.idC)).1 := by
    unfold CertData.repC; exact h1
  refine ⟨f, hfG, τ, hτG, hfc, by rw [hrC]; exact hτc, ?_, ?_, hord, σx, hxG, σy, hyG, ?_⟩
  · intro e he
    have := powL_spec hτc D.pw 0 D.E.idC (by rw [pow_zero]; exact D.E.idC_pr) e he
    rw [zero_add] at this
    rw [hpw]; exact this
  · intro h1'
    subst h1'
    have := D.E.dg_pr hτc (show y0 < D.n by simpa using hy0)
    rw [app_one] at this
    exact hne (by rw [this])
  · apply D.E.pr_unique (x := (D.Eall.getD (D.repNode.getD k 0) (D.E.idC, D.E.idC)).1) hτc
    rw [hcomm]
    exact D.E.mc_pr (D.E.mc_pr (D.E.mc_pr hxc hfc) hxd) (D.E.mc_pr (D.E.mc_pr hyc hfc) hyd)

/-- **Cover end of the pipeline.** -/
theorem cover_of_certs (F : GpFacts D Gp A B) (fN RN : ℕ) (hlab : D.labInvOK = true)
    (hcov : D.coverOK = true) (hTs : D.TsOK = true) (hfx : D.fxOK = true)
    (hrep : (List.range D.K).all (D.repOKf fN) = true) (hreal : D.realOK fN RN = true)
    (hsum : D.sumOK = true)
    (hcls : ∀ k < D.K, D.classOK k = true)
    (hpair : ∀ j k, j < D.K → k < D.K → j < k → D.pairOK j k = true) :
    ∃ f ∈ Gp, D.E.PR (D.Eall.getD fN (D.E.idC, D.E.idC)).1 f ∧
      ∀ a ∈ Gp, ∃ p ∈ Gp, ∃ q ∈ Gp, a = p * f * p⁻¹ * (q * f * q⁻¹) := by
  classical
  haveI : Fintype Gp := Fintype.ofFinite _
  obtain ⟨f, hfG, hfc, hfd⟩ := (Eall_valid F.toGenFacts).getD fN
  refine ⟨f, hfG, hfc, ?_⟩
  have hex : ∀ k : Fin D.K, ∃ τ ∈ Gp, D.E.PR (D.repC k) τ ∧
      (∀ e < D.pw, D.E.PR ((D.PWlit.getD k []).getD e 0) (τ ^ e)) ∧ τ ≠ 1 ∧
      D.ordL.getD k 1 ≤ D.pw ∧ ∃ x ∈ Gp, ∃ y ∈ Gp, τ = x * f * x⁻¹ * (y * f * y⁻¹) := by
    intro k
    obtain ⟨f', hf'G, τ, hτG, hf'c, hrest⟩ := rep_specf F.toGenFacts fN hrep k k.2
    have : f' = f := D.E.pr_unique hf'c hfc
    subst this
    exact ⟨τ, hτG, hrest⟩
  choose τ hτG hτc hτP hτne hτo hτcomm using hex
  have hord : ∀ j k : Fin D.K, D.ordK j k ≤ D.pw := fun j k => max_le (hτo j) (hτo k)
  let g : Fin D.K → Gp := fun k => ⟨τ k, hτG k⟩
  have hcard : Fintype.card Gp = D.order := by
    rw [← Nat.card_eq_fintype_card]; exact F.card
  have hsumF : Fintype.card Gp ≤ 1 + ∑ k : Fin D.K, Fintype.card Gp / D.Nk k.val := by
    rw [hcard]
    unfold CertData.sumOK at hsum
    simpa using hsum
  have hnc : ∀ j k, j ≠ k → ¬ IsConj (g j) (g k) := by
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact not_conj F hlab hcov hTs hfx j k j.2 k.2 (τ j) (τ k) (hτG j) (hτG k) (hτc j)
        (hτc k) (hτP j) (hτP k) (hord j k) (hpair j k j.2 k.2 h)
    · intro hc
      exact not_conj F hlab hcov hTs hfx k j k.2 j.2 (τ k) (τ j) (hτG k) (hτG j) (hτc k)
        (hτc j) (hτP k) (hτP j) (hord k j) (hpair k j k.2 j.2 h) hc.symm
  have hcov' := class_cover g (fun k => D.Nk k.val)
    (fun k h => hτne k (congrArg Subtype.val h))
    (fun k => cent_card F hlab hcov hTs hfx k k.2 (τ k) (hτG k) (hτc k) (hτP k) (hord k k)
      (hcls k k.2))
    hnc hsumF
  -- the identity
  obtain ⟨R, hRG, hRc, -⟩ := (Eall_valid F.toGenFacts).getD RN
  have hRf : R * f * R⁻¹ = f⁻¹ := by
    unfold CertData.realOK at hreal
    simp only [beq_iff_eq] at hreal
    apply D.E.pr_unique (x := (D.Eall.getD fN (D.E.idC, D.E.idC)).2)
    · rw [← hreal]; exact D.E.mc_pr (D.E.mc_pr hRc hfc) (by
        obtain ⟨R', hR'G, hR'c, hR'd⟩ := (Eall_valid F.toGenFacts).getD RN
        have := D.E.pr_unique hR'c hRc
        subst this; exact hR'd)
    · exact hfd
  intro a ha
  rcases hcov' ⟨a, ha⟩ with h1 | ⟨k, hk⟩
  · refine ⟨1, Gp.one_mem, R, hRG, ?_⟩
    have : a = 1 := congrArg Subtype.val h1
    rw [this, hRf]; simp
  · obtain ⟨c, hc⟩ := isConj_iff.1 hk
    obtain ⟨x, hx, y, hy, hxy⟩ := hτcomm k
    have hc' := congrArg Subtype.val hc
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, g] at hc'
    refine ⟨c.1 * x, Gp.mul_mem c.2 hx, c.1 * y, Gp.mul_mem c.2 hy, ?_⟩
    rw [← hc', hxy]; group

end CFSG.LeanEval.Ore.CertKit
