module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Defs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LieOut.Main
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Catalog
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Generic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Carrier
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.CarrierC
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.CarrierU
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.CarrierO
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSTypeA
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSRest
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification

/-!
# Groups of Lie type (nodes `qs-lie-out`, `qs-lie-width`, `qs-lie-large`)

Statements on the catalogue carriers `d.Group`, `d : TauCeti.ValidLieTypeIndex`; proofs go through
the corpus models (`CFSG.RankThree.PartOne.CTP.seitzBridge`, `CFSG.Blueprint.LieModel`,
`CFSG.Open.StatedClassicalModel`). Each will be split per family in `BLUEPRINT-quasisimple.md`.
-/

public section

namespace NikolovSegal.Quasisimple

/-- (`qs-lie-out`) Over fields of bounded order, `|Out|` is bounded. (Corpus: per-family
`card_outer_dvd_*` / `*_outer_order_*`, e.g. `|Out PSL_n(p^f)| ∣ 2 f gcd(n, p^f-1)`.) -/
theorem lie_outer_index_le (K : ℕ) : ∃ N : ℕ, 0 < N ∧ ∀ d : TauCeti.ValidLieTypeIndex,
    d.fieldOrder ≤ K → (MulAut.conj (G := d.Group)).range.index ≤ N :=
  LieOut.lie_outer_index_le_main K

namespace LieWidth

open TauCeti

/-- Every catalogue carrier has some finite commutator width (it is finite and perfect). -/
theorem exists_width (d : ValidLieTypeIndex) : ∃ δ : ℕ, CommWidthLE d.Group δ := by
  obtain ⟨hfin, hsimp, hc⟩ := lie_isNonabSimple d
  haveI := hfin
  haveI := hsimp
  have hperf : commutator d.Group = ⊤ := by
    rcases (inferInstance : (commutator d.Group).Normal).eq_bot_or_eq_top with h | h
    · exfalso; apply hc
      refine ⟨⟨fun a b => ?_⟩⟩
      have : a * b * a⁻¹ * b⁻¹ ∈ commutator d.Group :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
      rw [h, Subgroup.mem_bot] at this
      exact mul_inv_eq_one.mp (by simpa [mul_assoc] using this)
    · exact h
  exact ⟨_, CommWidthLE.of_perfect hperf⟩

/-- Indices handled by finiteness: exceptional ones and `²A_r` with `r ≤ 4`. -/
def smallIdx (K : ℕ) : Set LieTypeIndex :=
  LieOut.exceptionalIdx K ∪
    (fun x : ℕ × PrimePower => LieTypeIndex.twistedA x.1 x.2) '' (Set.Iic 4 ×ˢ {q | q.card ≤ K})

theorem finite_smallIdx (K : ℕ) : (smallIdx K).Finite :=
  (LieOut.finite_exceptionalIdx K).union
    (((Set.finite_Iic 4).prod (LieOut.finite_primePower K)).image _)

theorem exists_width_small (K : ℕ) : ∃ δ : ℕ, ∀ d : ValidLieTypeIndex, d.1 ∈ smallIdx K →
    CommWidthLE d.Group δ := by
  have hfin : {d : ValidLieTypeIndex | d.1 ∈ smallIdx K}.Finite :=
    (finite_smallIdx K).preimage (Subtype.val_injective.injOn)
  choose w hw using exists_width
  obtain ⟨N, hN⟩ := (hfin.image w).bddAbove
  exact ⟨N, fun d hd => CommWidthLE.mono (hN ⟨d, hd, rfl⟩) (hw d)⟩

end LieWidth

/-- (`qs-lie-width`) Bounded commutator width of the Lie-type carriers over fields of bounded
order (unbounded rank). (Ore conjecture; any bound depending on `K` is fine.) -/
theorem lie_commWidth_smallField (K : ℕ) : ∃ δ : ℕ, ∀ d : TauCeti.ValidLieTypeIndex,
    d.fieldOrder ≤ K → CommWidthLE d.Group δ := by
  obtain ⟨δA, hδA⟩ := Width.commWidthLE_typeA K
  obtain ⟨δS, hδS⟩ := LieWidth.exists_width_small K
  refine ⟨max δA (max 43 (max 25 (max (Width.Om.omC K) δS))), fun d hd => ?_⟩
  have hmono : ∀ {e : ℕ} {d : TauCeti.ValidLieTypeIndex}, CommWidthLE d.Group e →
      e ≤ max δA (max 43 (max 25 (max (Width.Om.omC K) δS))) →
      CommWidthLE d.Group (max δA (max 43 (max 25 (max (Width.Om.omC K) δS)))) :=
    fun h hle => CommWidthLE.mono hle h
  have hsmall : ∀ d : TauCeti.ValidLieTypeIndex, d.1 ∈ LieWidth.smallIdx K →
      CommWidthLE d.Group (max δA (max 43 (max 25 (max (Width.Om.omC K) δS)))) :=
    fun d h => hmono (hδS d h) (by omega)
  have hom : ∀ d : TauCeti.ValidLieTypeIndex, d.fieldOrder ≤ K →
      CommWidthLE d.Group (Width.Om.omC d.fieldOrder) →
      CommWidthLE d.Group (max δA (max 43 (max 25 (max (Width.Om.omC K) δS)))) := by
    intro d hdK h
    refine hmono h ?_
    have : Width.Om.omC d.fieldOrder ≤ Width.Om.omC K := by
      unfold Width.Om.omC; have := Nat.pow_le_pow_left hdK 64; omega
    omega
  rcases d with ⟨idx, hv⟩
  have hr := (TauCeti.LieTypeIndex.inStandardRange_iff _).mp ((TauCeti.LieTypeIndex.valid_iff _).mp hv).1
  have hd' := hd
  simp only [TauCeti.ValidLieTypeIndex.fieldOrder] at hd'
  cases idx with
  | A r q =>
    exact hmono (hδA ⟨.A r q, hv⟩ r q rfl hd) (by omega)
  | twistedA r q =>
    by_cases h6 : 6 ≤ r + 1
    · exact hmono (Width.commWidthLE_typeTwistedA ⟨.twistedA r q, hv⟩ r q rfl h6) (by omega)
    · apply hsmall
      right
      refine ⟨(r, q), ⟨?_, ?_⟩, rfl⟩
      · show r ≤ 4; omega
      · show q.card ≤ K
        simpa [TauCeti.LieTypeIndex.fieldOrder_twistedA] using hd'
  | B r q =>
    by_cases hp : q.p = 2 ∨ r = 2
    · exact hmono (Width.commWidthLE_typeBC ⟨.B r q, hv⟩ r q (Or.inr ⟨rfl, hp⟩)) (by omega)
    · push Not at hp
      exact hom _ hd (Width.commWidthLE_typeB_odd ⟨.B r q, hv⟩ r q rfl hp.1 (by dsimp only at hr; omega))
  | C r q =>
    exact hmono (Width.commWidthLE_typeBC ⟨.C r q, hv⟩ r q (Or.inl rfl)) (by omega)
  | D r q =>
    exact hom _ hd (Width.commWidthLE_typeD ⟨.D r q, hv⟩ r q rfl)
  | twistedD r q =>
    exact hom _ hd (Width.commWidthLE_typeTwistedD ⟨.twistedD r q, hv⟩ r q rfl)
  | _ =>
    apply hsmall
    left
    exact LieOut.mem_exceptionalIdx ⟨_, hv⟩ hd (fun h => h)

/-- (`qs-lie-large`) NS2 Theorem 1.10 (`q = 1`) for groups of Lie type over large fields
(NS2 §§6–10: Liebeck–Pyber `S = (U₊U₋)^{12}U₊` and the action of automorphisms on root
subgroups). -/
theorem lie_autCover_largeField : ∃ K M : ℕ, ∀ d : TauCeti.ValidLieTypeIndex,
    K < d.fieldOrder → AutCover d.Group M := by
  obtain ⟨K₁, M₁, h₁⟩ := LargeField.qs_typeA_catalog_autCover.{0}
  obtain ⟨K₂, M₂, h₂⟩ := LargeField.qs_lie_largeField_autCover_rest.{0}
  refine ⟨max K₁ K₂, max M₁ M₂, fun d hd => ?_⟩
  obtain ⟨hfin, hsimp, hnc⟩ := lie_isNonabSimple d
  haveI := hfin
  haveI := hsimp
  have hperf : Group.IsPerfect d.Group := by
    refine ⟨?_⟩
    rcases (inferInstance : (commutator d.Group).Normal).eq_bot_or_eq_top with h | h
    · exfalso; apply hnc
      refine ⟨⟨fun a b => ?_⟩⟩
      have : a * b * a⁻¹ * b⁻¹ ∈ commutator d.Group :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
      rw [h, Subgroup.mem_bot] at this
      exact mul_inv_eq_one.mp (by simpa [mul_assoc] using this)
    · exact h
  have hcen : Subgroup.center d.Group = ⊥ := by
    rcases (inferInstance : (Subgroup.center d.Group).Normal).eq_bot_or_eq_top with h | h
    · exact h
    · exfalso; apply hnc
      exact ⟨⟨fun a b => (Subgroup.mem_center_iff.1 (h ▸ Subgroup.mem_top b) a)⟩⟩
  let e : d.Group ⧸ Subgroup.center d.Group ≃* d.Group :=
    (QuotientGroup.quotientMulEquivOfEq hcen).trans QuotientGroup.quotientBot
  by_cases hA : ∃ (r : ℕ) (q : TauCeti.PrimePower), d.1 = .A r q ∧ 2 ≤ r
  · obtain ⟨r, q, hd1, hr⟩ := hA
    exact (h₁ d r q hd1 hr (lt_of_le_of_lt (le_max_left _ _) hd) hperf e).mono (le_max_left _ _)
  · exact (h₂ d hA (lt_of_le_of_lt (le_max_right _ _) hd) hperf e).mono (le_max_right _ _)

end NikolovSegal.Quasisimple
