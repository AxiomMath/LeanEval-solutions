module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSRest.Goal
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.ReeG2
public import CFSG.LieType.Steinberg.CentralExt.SmallReeMultiplier
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.ReeF4
public import CFSG.LieType.Steinberg.CentralExt.GriessReeF4

/-!
# Leaf `Ree`: `²G₂(3^{2m+1})` (done) and `²F₄(2^{2m+1})` (sorried; owner `ns-qs-w-sr`)

`²G₂`: `SmallReeClosed.smallRee_exists_section` plus `SR.sr_ReeG2_autCover`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.QSRest

open TauCeti CFSG.LieType.Ree

universe u

theorem qsr_leaf_ReeG2 : QSRGoal.{u} (fun d => ∃ m, d.1 = .reeG2 m) := by
  obtain ⟨K₀, M, h⟩ := SR.sr_ReeG2_autCover
  refine ⟨K₀, M, fun d hd hK S _ _ hS e => ?_⟩
  have hE := h d hd hK
  have hnab := lie_isNonabSimple d
  haveI := hnab.1
  haveI := hnab.2.1
  obtain ⟨d, hv⟩ := d
  obtain ⟨m, hm⟩ := hd
  simp only at hm
  subst hm
  have hm1 : 1 ≤ m := by
    rw [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff] at hv
    exact hv.1
  have hcard : Nat.card (GaloisField 3 (2 * m + 1)) = 3 ^ (2 * m + 1) :=
    GaloisField.card 3 (2 * m + 1) (by omega)
  haveI : CharP (GaloisField 3 (2 * m + 1)) ReeTag.G2.prime :=
    CFSG.AGLEmbedding.ReeModel.instCharPGaloisFieldG2 _
  obtain ⟨f⟩ := CFSG.AGLEmbedding.ReeModel.nonempty_reeGamma_equiv m hm1 hv
  have c0 : CenClosed.{0} (ValidLieTypeIndex.Group ⟨.reeG2 m, hv⟩) :=
    CenClosed.of_mulEquiv f (fun E _ _ π hπ hk =>
      CFSG.LieType.Steinberg.CentralExt.SmallReeClosed.smallRee_exists_section hcard hm1 E π hπ hk)
  exact qsr_autCover_of_simple_closed hnab.2.2 c0 c0.lift hE hS e

open CFSG.LieType.Steinberg.CentralExt in
/-- `²F₄(2^{2m+1})` is centrally closed (extracted from `reeF4_hopfMultiplier`). -/
theorem qsr_reeF4_cenClosed {X : Type} [Group X] {m : ℕ} (hm : 1 ≤ m)
    (hX : CFSG.Blueprint.LieModel X .twistedF4 0 2 (2 * m + 1)) : CenClosed.{0} X := by
  have hR : CFSG.Blueprint.ReeTitsModel X .twistedF4 2 (2 * m + 1) := by
    rcases hX with ⟨ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, -, hR⟩ | ⟨-, ht, -⟩
    · exact absurd ht (by decide)
    · exact absurd ht (by decide)
    · exact hR
    · exact absurd ht (by decide)
  obtain ⟨K, _, _, _, a, ha, hK, ⟨e⟩⟩ := CFSG.SectionRank.exists_mulEquiv_reeFixed_of_model hR
  set Γ := CFSG.LieType.Ree.reeFixed CFSG.LieType.Ree.ReeTag.F4 K a
  have : Finite X := Finite.of_equiv _ e.symm.toEquiv
  have : Group.IsPerfect Γ := ⟨CFSG.LieType.Simplicity.commutator_reeFixed_F4 a ha hK⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hΓ : CenClosed.{0} Γ := fun E _ _ π hπ hcen =>
    CoprimeSplit.exists_section_of_parts (p := 2) hπ hcen
      (fun E' _ _ π' hπ' hcen' hp' => FieldFour.exists_section_of_ker_eq_bot
        (fun P _ _ _ η hη hC h2 => FieldTwo.ker_eq_bot_of_injective (θ := e.symm.toMonoidHom)
          e.symm.surjective e.symm.injective
          (fun η' hη' hC' h2' =>
            GriessExceptional.reeF4_two_cover_trivial hm hX η' hη' hC' h2') η hη hC h2)
        E' π' hπ' hcen' hp')
      (fun E' _ _ π' hπ' hcen' hc' =>
        CFSG.SectionRank.LargeRee.large_ree_section_of_suzuki
          CFSG.SectionRank.LargeRee.suzukiBlockInputs ha hK hπ' hcen'
          (Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1
            ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).1 hc'))))
  exact CenClosed.of_mulEquiv e.symm hΓ

theorem qsr_leaf_ReeF4 : QSRGoal.{u} (fun d => ∃ m, d.1 = .reeF4 m) := by
  obtain ⟨K₀, M, h⟩ := SR.sr_ReeF4_autCover
  refine ⟨K₀, M, fun d hd hK S _ _ hS e => ?_⟩
  have hE := h d hd hK
  have hnab := lie_isNonabSimple d
  haveI := hnab.1
  haveI := hnab.2.1
  obtain ⟨d, hv⟩ := d
  obtain ⟨m, hm⟩ := hd
  simp only at hm
  subst hm
  have hm1 : 1 ≤ m := by
    rw [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff] at hv
    exact hv.1
  have c0 : CenClosed.{0} (ValidLieTypeIndex.Group ⟨.reeF4 m, hv⟩) :=
    qsr_reeF4_cenClosed hm1
      (CFSG.LieType.Steinberg.CentralExt.GriessExceptional.lieModel_of_reeF4 m hv
        (MulEquiv.refl _)).2
  exact qsr_autCover_of_simple_closed hnab.2.2 c0 c0.lift hE hS e

theorem qsr_leaf_Ree : QSRGoal.{u} (fun d => (∃ m, d.1 = .reeG2 m) ∨ (∃ m, d.1 = .reeF4 m)) :=
  qsr_leaf_ReeG2.or qsr_leaf_ReeF4

end NikolovSegal.Quasisimple.LargeField.QSRest
