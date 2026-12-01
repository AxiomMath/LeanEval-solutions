module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.MinIndex
public import CFSG.Adapters.ClassicalCatalogReverse
public import CFSG.Adapters.ClassicalCatalogLinearUnitary
public import CFSG.Adapters.RankTwoModelTransports
import CFSG.Blueprint.SourceClassicalTransportOrthogonal
import CFSG.ClassicalInvolution.SmallCases.UpgradeCoverClassical
import CFSG.GH74.Exceptional.UnitaryFourTwo
import CFSG.RankThree.PartTwo.Census.Carrier.SpinBOdd
import CFSG.RankThree.PartTwo.Census.Carrier.SpinTDOdd
import CFSG.LocalAnalysis.QuasithinUnique.SQTK.TypeB2Carrier
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Index

/-!
# Forms families in small rank: stated classical models are catalogue groups of Lie type

`BLUEPRINT-MSForms.md` §5.  Supporting file for `ClassBoundSmall.lean`.
`cbs_exists_validIndex`: for `t ∈ {PSU, PSp, PΩ±, PΩ_odd}`, a stated model `G` of parameters
`(n, p, f)` is isomorphic to `d.Group` for some `d : ValidLieTypeIndex` with `p ^ f ≤ q_d²`
(`q_d = d.fieldOrder`; equality except `PSp_4(3) ≅ PSU_4(2)`).  Proof copied from the corpus'
`inCatalog_of_statedClassicalModel`, keeping the index `d`.  The per-family statements are
`cbsBridge_psu`, `_odd`, `_plus`, `_minus`, `_psp`; they allow the use of minimal degree bounds
(Landazuri–Seitz type) stated for catalogue groups.
-/

public section

noncomputable section

namespace NikolovSegal.MS.Forms

open TauCeti CFSG.Open CFSG.Assembly.LowTwoRank CFSG.ClassicalModels CFSG.Adapters.RankTwoModelTransports

/-- Transport of an isomorphism `d.Group ≃* StatedProj (H d.fixedField)` to any finite field `K` of the same order, for a family `H` of subgroups compatible with field isomorphisms. -/
theorem cbs_equiv_of_fixedField_model {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : (K : Type) → [Field K] → Subgroup (GL ι K))
    (hH : ∀ {K L : Type} [Field K] [Field L] (φ : K ≃+* L),
      (H K).map (glCongr φ).toMonoidHom = H L)
    (d : ValidLieTypeIndex) (eT : d.Group ≃* StatedProj (H ↥d.fixedField))
    {G : Type} [Group G] {K : Type} [Field K] [Finite K] (hK : Nat.card K = d.fieldOrder)
    (θ : G ≃* StatedProj (H K)) : Nonempty (G ≃* d.Group) := by
  obtain ⟨φ⟩ := nonempty_ringEquiv_validIndex_fixedField d K hK
  exact ⟨(θ.trans (statedProjCongr (glCongr φ) (hH φ) (glCongr_statedScalars φ))).trans
    eT.symm⟩

/-- The conclusion of the bridge. -/
@[expose] def CbsBridge (G : Type) [Group G] (p f : ℕ) : Prop :=
  ∃ d : ValidLieTypeIndex, Nonempty (G ≃* d.Group) ∧ p ^ f ≤ d.fieldOrder ^ 2

/-- Bridge for `PSU` stated models: they are catalogue groups of Lie type (`CbsBridge`). -/
theorem cbsBridge_psu {G : Type} [Group G] {n p f : ℕ} (h : StatedClassicalModel G .PSU n p f) :
    CbsBridge G p f := by
  obtain ⟨hadm, K, hfield, hfinite, hK, ⟨e⟩⟩ := h
  let _ := hfield
  let _ := hfinite
  have hp : p.Prime := hadm.1
  have hf : 1 ≤ f := hadm.2.1
  have hn : 3 ≤ n := hadm.2.2.1
  have hv := unitaryCatalog_index_valid n p f hadm
  let _ : Fact p.Prime := ⟨hp⟩
  let q : PrimePower := ⟨p, f, hp, by omega⟩
  let L := GaloisField p (2 * f)
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype L := Fintype.ofFinite L
  have hcard : Fintype.card K = Fintype.card L := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hK,
      GaloisField.card p (2 * f) (by omega), ← pow_mul, mul_comm]
  let φ : K ≃+* L := FiniteField.ringEquivOfCardEq hcard
  let e1 := statedProjCongr (glCongr (ι := Fin n) φ) (glCongr_statedSU φ n (p ^ f))
    (glCongr_statedScalars φ)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hv' : (LieTypeIndex.twistedA m q).Valid := by simpa using hv
  let eT := CFSG.QuasithinUnique.SQTK.typeTwistedAGroupEquivStatedProj m q hv'
  refine ⟨⟨_, hv'⟩, ⟨(e.trans e1).trans eT.symm⟩, ?_⟩
  simp only [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder, q, PrimePower.card_def]
  exact Nat.le_self_pow (by norm_num) _

/-- Bridge for `PΩ_{2n+1}` stated models (`CbsBridge`). -/
theorem cbsBridge_odd {G : Type} [Group G] {n p f : ℕ}
    (h : StatedClassicalModel G .POmegaOdd n p f) : CbsBridge G p f := by
  obtain ⟨hadm, K, hfield, hfinite, hK, ⟨θ⟩⟩ := h
  let _ := hfield
  let _ := hfinite
  obtain ⟨hp, hf, hn, hp2⟩ := hadm
  let q : PrimePower := ⟨p, f, hp, by omega⟩
  have hv : (LieTypeIndex.B n q).Valid := by
    rw [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff,
      LieTypeIndex.isDuplicateRepresentative_iff]
    exact ⟨⟨by omega, fun h => by omega⟩, fun h => by omega⟩
  refine ⟨⟨.B n q, hv⟩, cbs_equiv_of_fixedField_model (fun K _ => StatedOmega (StatedQuadOdd n K))
    (fun φ => CFSG.ClassicalInvolution.Upgrade.map_statedOmega φ
      (CFSG.ClassicalInvolution.Upgrade.statedQuadOdd_comp φ)) ⟨.B n q, hv⟩
    (CFSG.RankThree.PartTwo.Census.Carrier.SpinB.typeBGroupEquivStatedProj_odd n q hv hp2 hn) (by
      simp [ValidLieTypeIndex.fieldOrder, q, hK]) θ, ?_⟩
  simp only [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder, q, PrimePower.card_def]
  exact Nat.le_self_pow (by norm_num) _

/-- Bridge for `PΩ⁺_{2n}` stated models (`CbsBridge`). -/
theorem cbsBridge_plus {G : Type} [Group G] {n p f : ℕ}
    (h : StatedClassicalModel G .POmegaPlus n p f) : CbsBridge G p f := by
  obtain ⟨hadm, K, hfield, hfinite, hK, ⟨θ⟩⟩ := h
  let _ := hfield
  let _ := hfinite
  obtain ⟨hp, hf, hn⟩ := hadm
  let q : PrimePower := ⟨p, f, hp, by omega⟩
  have hv : (LieTypeIndex.D n q).Valid := by
    rw [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff,
      LieTypeIndex.isDuplicateRepresentative_iff]
    exact ⟨hn, not_false⟩
  refine ⟨⟨.D n q, hv⟩, cbs_equiv_of_fixedField_model (fun K _ => StatedOmega (StatedQuadPlus n K))
    (fun φ => CFSG.ClassicalInvolution.Upgrade.map_statedOmega φ
      (CFSG.ClassicalInvolution.Upgrade.statedQuadPlus_comp φ)) ⟨.D n q, hv⟩
    (CFSG.RankThree.PartTwo.Census.Carrier.SpinD.typeDGroupEquivStatedProj_of_valid n q hv) (by
      simp [ValidLieTypeIndex.fieldOrder, q, hK]) θ, ?_⟩
  simp only [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder, q, PrimePower.card_def]
  exact Nat.le_self_pow (by norm_num) _

/-- Bridge for `PΩ⁻_{2n}` stated models (`CbsBridge`). -/
theorem cbsBridge_minus {G : Type} [Group G] {n p f : ℕ}
    (h : StatedClassicalModel G .POmegaMinus n p f) : CbsBridge G p f := by
  obtain ⟨hadm, K, hfield, hfinite, hK, b, c, hirr, ⟨θ⟩⟩ := h
  let _ := hfield
  let _ := hfinite
  obtain ⟨hp, hf, hn⟩ := hadm
  let q : PrimePower := ⟨p, f, hp, by omega⟩
  have hv : (LieTypeIndex.twistedD n q).Valid := by
    rw [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff,
      LieTypeIndex.isDuplicateRepresentative_iff]
    exact ⟨hn, not_false⟩
  obtain ⟨b₀, c₀, hirr₀, ⟨eT⟩⟩ :=
    CFSG.RankThree.PartTwo.Census.Carrier.SpinD.exists_typeTwistedDGroupEquivStatedProj_of_valid
    n q hv
  obtain ⟨φ⟩ := nonempty_ringEquiv_validIndex_fixedField ⟨.twistedD n q, hv⟩ K (by
    simp [ValidLieTypeIndex.fieldOrder, q, hK])
  have _ : Finite ↥(ValidLieTypeIndex.fixedField ⟨.twistedD n q, hv⟩) :=
    CFSG.QuasithinUnique.SQTK.finite_validIndex_fixedField _
  obtain ⟨e2⟩ := CFSG.Blueprint.EvenSource.nonempty_statedOmegaMinus_equiv (n := n) (by omega)
    (CFSG.ClassicalInvolution.Upgrade.irreducible_map φ hirr) hirr₀
  let e1 := statedProjCongr (glCongr φ)
    (CFSG.ClassicalInvolution.Upgrade.map_statedOmega φ
      (CFSG.ClassicalInvolution.Upgrade.statedQuadMinus_comp (n := n) (b := b) (c := c) φ rfl
        rfl))
    (glCongr_statedScalars φ)
  refine ⟨⟨.twistedD n q, hv⟩, ⟨((θ.trans e1).trans e2).trans eT.symm⟩, ?_⟩
  simp only [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder, q, PrimePower.card_def]
  exact Nat.le_self_pow (by norm_num) _

/-- Bridge for `PSp` stated models (`CbsBridge`), including the exceptional isomorphism `PSp_4(3) ≅ PSU_4(2)`. -/
theorem cbsBridge_psp {G : Type} [Group G] {n p f : ℕ}
    (h : StatedClassicalModel G .PSp n p f) : CbsBridge G p f := by
  have h0 := h
  obtain ⟨hp, hf, hn, hq22⟩ := h.1
  obtain ⟨-, K, hfield, hfinite, hK, ⟨θ⟩⟩ := h0
  let _ := hfield
  let _ := hfinite
  let q : PrimePower := ⟨p, f, hp, by omega⟩
  have hbd : ∀ d : ValidLieTypeIndex, d.fieldOrder = p ^ f → p ^ f ≤ d.fieldOrder ^ 2 := by
    intro d hd; rw [hd]; exact Nat.le_self_pow (by norm_num) _
  have hfo : ∀ r, (LieTypeIndex.B r q).fieldOrder = p ^ f ∧ (LieTypeIndex.C r q).fieldOrder = p ^ f := by
    intro r
    simp only [LieTypeIndex.fieldOrder, q, PrimePower.card_def, and_self]
  rcases (show n = 2 ∨ 3 ≤ n by omega) with rfl | hn3
  · by_cases h3 : p ^ f = 3
    · -- `PSp_4(3) ≅ PSU_4(2)`
      obtain ⟨rfl, rfl⟩ := eq_three_one_of_pow_eq_three hp hf h3
      obtain ⟨d, hd, hle⟩ := cbsBridge_psu (statedClassicalModel_PSU_four_two_of_PSp_two_three h)
      refine ⟨d, hd, ?_⟩
      have h2 : 2 ≤ d.fieldOrder := by
        by_contra hc
        have : d.fieldOrder ≤ 1 := by omega
        have : d.fieldOrder ^ 2 ≤ 1 := by nlinarith
        omega
      calc 3 ^ 1 ≤ 2 ^ 2 := by norm_num
        _ ≤ d.fieldOrder ^ 2 := Nat.pow_le_pow_left h2 2
    · have hq2 : p ^ f ≠ 2 := fun h2 => hq22 (by rw [h2])
      have hv : (LieTypeIndex.B 2 q).Valid := by
        rw [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff,
          LieTypeIndex.isDuplicateRepresentative_iff]
        simp only [PrimePower.card_def, true_and, le_refl, q]
        exact ⟨hq2, h3⟩
      refine ⟨⟨.B 2 q, hv⟩, cbs_equiv_of_fixedField_model (fun K _ => StatedSp 2 K)
        (fun φ => CFSG.ClassicalInvolution.Upgrade.glCongr_statedSp φ 2) ⟨.B 2 q, hv⟩
        (CFSG.QuasithinUnique.SQTK.typeB2GroupEquivStatedProj q hv) (by
          simp [ValidLieTypeIndex.fieldOrder, q, hK]) θ, hbd _ (hfo 2).1⟩
  · by_cases hp2 : p = 2
    · have hv : (LieTypeIndex.B n q).Valid := by
        rw [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff,
          LieTypeIndex.isDuplicateRepresentative_iff]
        exact ⟨⟨by omega, fun h => by omega⟩, fun h => by omega⟩
      refine ⟨⟨.B n q, hv⟩, cbs_equiv_of_fixedField_model (fun K _ => StatedSp n K)
        (fun φ => CFSG.ClassicalInvolution.Upgrade.glCongr_statedSp φ n) ⟨.B n q, hv⟩
        (CFSG.RankThree.PartTwo.Census.Carrier.SpinB.typeBGroupEquivStatedProj n q hv hp2 hn3) (by
          simp [ValidLieTypeIndex.fieldOrder, q, hK]) θ, hbd _ (hfo n).1⟩
    · have hv : (LieTypeIndex.C n q).Valid := by
        rw [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff,
          LieTypeIndex.isDuplicateRepresentative_iff]
        exact ⟨⟨hn3, hp2⟩, not_false⟩
      refine ⟨⟨.C n q, hv⟩, cbs_equiv_of_fixedField_model (fun K _ => StatedSp n K)
        (fun φ => CFSG.ClassicalInvolution.Upgrade.glCongr_statedSp φ n) ⟨.C n q, hv⟩
        (CFSG.QuasithinUnique.SQTK.typeCGroupEquivStatedProj n q hv) (by
          simp [ValidLieTypeIndex.fieldOrder, q, hK]) θ, hbd _ (hfo n).2⟩

/-- A simple nonabelian group of Lie type has a minimal index `m ≥ 2` of proper subgroups with
`q ≤ m ^ 50` (weak Landazuri–Seitz). -/
theorem cbs_minIndex {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (d : ValidLieTypeIndex) (e : S ≃* d.Group) :
    ∃ m : ℕ, 2 ≤ m ∧ (∀ H : Subgroup S, H ≠ ⊤ → m ≤ H.index) ∧ d.fieldOrder ≤ m ^ 50 := by
  have hS : _root_.commutator S = ⊤ := by
    rcases _root_.IsSimpleGroup.eq_bot_or_eq_top_of_normal (_root_.commutator S) with h | h
    · exact absurd ((commutator_eq_bot_iff (G := S)).1 h) hnc
    · exact h
  have hne : {n : ℕ | ∃ H : Subgroup S, H ≠ ⊤ ∧ H.index = n}.Nonempty := by
    haveI : Nontrivial S := IsSimpleGroup.toNontrivial
    exact ⟨_, ⊥, bot_ne_top, rfl⟩
  obtain ⟨H₀, hH₀, hi⟩ := Nat.sInf_mem hne
  obtain ⟨m, hm⟩ : ∃ m, m = sInf {n : ℕ | ∃ H : Subgroup S, H ≠ ⊤ ∧ H.index = n} := ⟨_, rfl⟩
  rw [← hm] at hi
  have h2 : 2 ≤ m := by
    rw [← hi]
    have h1 : H₀.index ≠ 1 := fun h => hH₀ (Subgroup.index_eq_one.1 h)
    have h0 : H₀.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    omega
  refine ⟨m, h2, ?_, ?_⟩
  · intro H hH
    rw [hm]
    exact Nat.sInf_le ⟨H, hH, rfl⟩
  · have hw := NikolovSegal.MS.APR.minIndex_lie_weak d hS e H₀ hH₀
    rw [hi] at hw
    have hq1 : (1 : ℝ) ≤ d.fieldOrder := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 d.1.fieldOrder_pos)
    have hr : (1 : ℝ) / 10 ≤ ((NikolovSegal.T1.untwistedRank d.1 : ℝ) + 1) / 10 := by
      have : (0 : ℝ) ≤ NikolovSegal.T1.untwistedRank d.1 := Nat.cast_nonneg _
      linarith
    have h3 : (d.fieldOrder : ℝ) ^ ((1 : ℝ) / 10) ≤ 10 * m :=
      (Real.rpow_le_rpow_of_exponent_le hq1 hr).trans hw
    have h4 : (d.fieldOrder : ℝ) ≤ (10 * m) ^ 10 := by
      have h5 : ((d.fieldOrder : ℝ) ^ ((1 : ℝ) / 10)) ^ 10 = d.fieldOrder := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        norm_num
      calc (d.fieldOrder : ℝ) = ((d.fieldOrder : ℝ) ^ ((1 : ℝ) / 10)) ^ 10 := h5.symm
        _ ≤ (10 * m) ^ 10 := by
          apply pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) h3
    have h6 : d.fieldOrder ≤ (10 * m) ^ 10 := by exact_mod_cast h4
    have h7 : 10 * m ≤ m ^ 5 := by
      have : 16 ≤ m ^ 4 := by calc 16 = 2 ^ 4 := by norm_num
                                 _ ≤ m ^ 4 := Nat.pow_le_pow_left h2 4
      calc 10 * m ≤ m ^ 4 * m := Nat.mul_le_mul_right m (by omega)
        _ = m ^ 5 := by ring
    calc d.fieldOrder ≤ (10 * m) ^ 10 := h6
      _ ≤ (m ^ 5) ^ 10 := Nat.pow_le_pow_left h7 10
      _ = m ^ 50 := by ring

end NikolovSegal.MS.Forms
