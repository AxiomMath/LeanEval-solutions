module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Defs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.T1.UntwistedRank
public import CFSG.Milestones.CL_LIT_Griess_Schur_multipliers_Lie_type
public import CFSG.Adapters.TauCetiLieModels
public import CFSG.RankThree.PerfectCover.HopfCover
public import CFSG.RankThree.PerfectCover.HopfFormula

/-!
# T1: quasisimple covers of Lie-type groups have small centre

`card_center_le_of_lie`: if `S` is quasisimple with `S/Z(S) ≃ d.Group`, then
`|Z(S)| ≤ 128 (rank + 1)`, where `rank = NikolovSegal.T1.untwistedRank d.1`.
Route: `|Z(S)| ≤ |M(S/Z)|` (Hopf multiplier) and Griess' table of Schur multipliers
(`CFSG.Milestones.cl_lit_griess_schur_multipliers_all_models`).

## Main results

* `card_center_le_of_lie`: the bound `|Z(S)| ≤ 128 (rank + 1)` stated above.
* `card_hopfMultiplier_le_of_lie`: the bound on the Schur multiplier of `d.Group`.

## Blueprint

Supplies the factor `|Z| ≤ 128 (r+1)` (`LieFacts/CenterBound`) in the outer route for Lie type,
node `Lie-L` (`lieLargeFieldCase_of_outer`) of `BLUEPRINT.md`; also used for the central factor
`k(S) ≤ |Z| k(S/Z)` discussed in `BLUEPRINT-LSClassNumber.md`.

## References

* Griess' table of Schur multipliers of the finite simple groups of Lie type, via the corpus
  milestone cited above.
* N. Nikolov, D. Segal, arXiv 1102.3037 (Invent. Math. 190 (2012)), §4.1.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

universe u

open CFSG.Blueprint.Multiplier CFSG.Assembly.LowTwoRank

private lemma natCard_mult_zmod (k : ℕ) (hk : 0 < k) :
    Nat.card (Multiplicative (ZMod k)) = k := by
  haveI : NeZero k := ⟨hk.ne'⟩
  rw [Nat.card_congr Multiplicative.toAdd]
  exact Nat.card_zmod k

private lemma gcd_bounds (a x : ℕ) (ha : 0 < a) : 0 < Nat.gcd a x ∧ Nat.gcd a x ≤ a :=
  ⟨Nat.gcd_pos_of_pos_left _ ha, Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)⟩

private lemma genericOrders_bounds (t : StatedLieTag) (n p f : ℕ)
    (hn : (t = .PSL ∨ t = .PSU) → 0 < n) :
    0 < (genericOrders t n p f).1 ∧ (genericOrders t n p f).1 ≤ max n 4 ∧
    0 < (genericOrders t n p f).2 ∧ (genericOrders t n p f).2 ≤ 2 := by
  classical
  cases t <;> simp only [genericOrders]
  all_goals try split_ifs
  all_goals first
    | (refine ⟨?_, ?_, by norm_num, by norm_num⟩ <;> first
        | omega
        | exact (gcd_bounds _ _ (hn (by simp))).1
        | exact (gcd_bounds _ _ (hn (by simp))).2.trans (le_max_left _ _)
        | exact (gcd_bounds 2 _ (by norm_num)).1
        | exact (gcd_bounds 2 _ (by norm_num)).2.trans (by omega)
        | exact (gcd_bounds 3 _ (by norm_num)).1
        | exact (gcd_bounds 3 _ (by norm_num)).2.trans (by omega)
        | exact (gcd_bounds 4 _ (by norm_num)).1
        | exact (gcd_bounds 4 _ (by norm_num)).2.trans (le_max_right _ _))
    | (refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)

private lemma exceptionalOrders_bounds (t : StatedLieTag) (n p f : ℕ) :
    0 < (exceptionalOrders t n p f).1 ∧ (exceptionalOrders t n p f).1 ≤ 4 ∧
    0 < (exceptionalOrders t n p f).2 ∧ (exceptionalOrders t n p f).2 ≤ 4 := by
  unfold exceptionalOrders
  split <;> omega

/-- The Griess multiplier of a Lie model has bounded order. -/
theorem card_generic_exceptional_le (t : StatedLieTag) (n p f : ℕ)
    (hn : (t = .PSL ∨ t = .PSU) → 0 < n) :
    Nat.card (generic t n p f × exceptional t n p f) ≤ 32 * max n 4 ∧
      Finite (generic t n p f × exceptional t n p f) := by
  obtain ⟨a1, a2, a3, a4⟩ := genericOrders_bounds t n p f hn
  obtain ⟨b1, b2, b3, b4⟩ := exceptionalOrders_bounds t n p f
  haveI : NeZero (genericOrders t n p f).1 := ⟨a1.ne'⟩
  haveI : NeZero (genericOrders t n p f).2 := ⟨a3.ne'⟩
  haveI : NeZero (exceptionalOrders t n p f).1 := ⟨b1.ne'⟩
  haveI : NeZero (exceptionalOrders t n p f).2 := ⟨b3.ne'⟩
  refine ⟨?_, ?_⟩
  · simp only [generic, exceptional, Nat.card_prod]
    rw [natCard_mult_zmod _ a1, natCard_mult_zmod _ a3, natCard_mult_zmod _ b1,
      natCard_mult_zmod _ b3]
    calc _ ≤ (max n 4) * 2 * (4 * 4) := by gcongr
      _ = _ := by ring
  · haveI : Finite (Multiplicative (ZMod (genericOrders t n p f).1)) :=
      Finite.of_equiv (ZMod (genericOrders t n p f).1) Multiplicative.ofAdd
    infer_instance

open TauCeti CFSG.Models in
/-- Every Lie-type carrier is a Lie model with parameter `n ≤ rank + 1`. -/
theorem exists_lieModel (d : ValidLieTypeIndex) :
    ∃ (t : StatedLieTag) (n p f : ℕ), LieModel d.Group t n p f ∧
      ((t = .PSL ∨ t = .PSU) → 0 < n) ∧ n ≤ NikolovSegal.T1.untwistedRank d.1 + 1 := by
  obtain ⟨d, hv⟩ := d
  have hr := (LieTypeIndex.inStandardRange_iff _).mp ((LieTypeIndex.valid_iff _).mp hv).1
  have e : ValidLieTypeIndex.Group ⟨d, hv⟩ ≃* ValidLieTypeIndex.Group ⟨d, hv⟩ := MulEquiv.refl _
  cases d with
  | A r q => exact ⟨_, _, _, _, lieModel_A r q hv e, fun _ => by omega, by
      simp [NikolovSegal.T1.untwistedRank]⟩
  | twistedA r q => exact ⟨_, _, _, _, lieModel_twistedA r q hv e, fun _ => by omega, by
      simp [NikolovSegal.T1.untwistedRank]⟩
  | B r q =>
    rcases lieModel_B r q hv e with h | h
    · exact ⟨_, _, _, _, h, fun h' => by simp at h', by simp [NikolovSegal.T1.untwistedRank]⟩
    · exact ⟨_, _, _, _, h, fun h' => by simp at h', by simp [NikolovSegal.T1.untwistedRank]⟩
  | C r q => exact ⟨_, _, _, _, lieModel_C r q hv e, fun h' => by simp at h',
      by simp [NikolovSegal.T1.untwistedRank]⟩
  | D r q => exact ⟨_, _, _, _, lieModel_D r q hv e, fun h' => by simp at h',
      by simp [NikolovSegal.T1.untwistedRank]⟩
  | twistedD r q => exact ⟨_, _, _, _, lieModel_twistedD r q hv e, fun h' => by simp at h',
      by simp [NikolovSegal.T1.untwistedRank]⟩
  | E6 q => exact ⟨.E6, 0, q.p, q.exponent, lieModel_of_namesTag (t := .E6) (p := q.p)
      (f := q.exponent) ⟨q.prime_p, q.exponent_pos, rfl⟩ ⟨_, hv⟩ ⟨rfl, rfl⟩ e,
      fun h' => by simp at h', Nat.zero_le _⟩
  | E7 q => exact ⟨.E7, 0, q.p, q.exponent, lieModel_of_namesTag (t := .E7) (p := q.p)
      (f := q.exponent) ⟨q.prime_p, q.exponent_pos, rfl⟩ ⟨_, hv⟩ ⟨rfl, rfl⟩ e,
      fun h' => by simp at h', Nat.zero_le _⟩
  | E8 q => exact ⟨.E8, 0, q.p, q.exponent, lieModel_of_namesTag (t := .E8) (p := q.p)
      (f := q.exponent) ⟨q.prime_p, q.exponent_pos, rfl⟩ ⟨_, hv⟩ ⟨rfl, rfl⟩ e,
      fun h' => by simp at h', Nat.zero_le _⟩
  | F4 q => exact ⟨.F4, 0, q.p, q.exponent, lieModel_of_namesTag (t := .F4) (p := q.p)
      (f := q.exponent) ⟨q.prime_p, q.exponent_pos, rfl⟩ ⟨_, hv⟩ ⟨rfl, rfl⟩ e,
      fun h' => by simp at h', Nat.zero_le _⟩
  | G2 q =>
    have hq : q.card = q.p ^ q.exponent := PrimePower.card_def q
    exact ⟨.G2, 0, q.p, q.exponent, lieModel_of_namesTag (t := .G2) (p := q.p)
      (f := q.exponent) ⟨q.prime_p, q.exponent_pos, rfl, hq ▸ hr⟩ ⟨_, hv⟩ ⟨rfl, rfl⟩ e,
      fun h' => by simp at h', Nat.zero_le _⟩
  | twistedE6 q => exact ⟨.twistedE6, 0, q.p, q.exponent, lieModel_of_namesTag
      (t := .twistedE6) (p := q.p) (f := q.exponent) ⟨q.prime_p, q.exponent_pos, rfl⟩ ⟨_, hv⟩
      ⟨rfl, rfl⟩ e, fun h' => by simp at h', Nat.zero_le _⟩
  | trialityD4 q => exact ⟨.trialityD4, 0, q.p, q.exponent, lieModel_of_namesTag
      (t := .trialityD4) (p := q.p) (f := q.exponent) ⟨q.prime_p, q.exponent_pos, rfl⟩ ⟨_, hv⟩
      ⟨rfl, rfl⟩ e, fun h' => by simp at h', Nat.zero_le _⟩
  | suzuki m => exact ⟨.twistedB2, 0, 2, 2 * m + 1, lieModel_of_namesTag (t := .twistedB2)
      (p := 2) (f := 2 * m + 1) ⟨Nat.prime_two, by omega, rfl, rfl, odd_two_mul_add_one m,
      by omega⟩ ⟨_, hv⟩ ⟨rfl, rfl⟩ e, fun h' => by simp at h', Nat.zero_le _⟩
  | reeG2 m => exact ⟨.twistedG2, 0, 3, 2 * m + 1, lieModel_of_namesTag (t := .twistedG2)
      (p := 3) (f := 2 * m + 1) ⟨Nat.prime_three, by omega, rfl, rfl, odd_two_mul_add_one m,
      by omega⟩ ⟨_, hv⟩ ⟨rfl, rfl⟩ e, fun h' => by simp at h', Nat.zero_le _⟩
  | reeF4 m => exact ⟨.twistedF4, 0, 2, 2 * m + 1, lieModel_of_namesTag (t := .twistedF4)
      (p := 2) (f := 2 * m + 1) ⟨Nat.prime_two, by omega, rfl, rfl, odd_two_mul_add_one m,
      by omega⟩ ⟨_, hv⟩ ⟨rfl, rfl⟩ e, fun h' => by simp at h', Nat.zero_le _⟩
  | tits => exact ⟨.Tits, 0, 2, 1, lieModel_of_namesTag (t := .Tits) (p := 2) (f := 1)
      ⟨Nat.prime_two, le_rfl, rfl, rfl, rfl⟩ ⟨_, hv⟩ ⟨rfl, rfl⟩ e,
      fun h' => by simp at h', Nat.zero_le _⟩

/-- The Schur multiplier (Hopf multiplier) of a group of Lie type has order `≤ 128 (rank + 1)`. -/
theorem card_hopfMultiplier_le_of_lie (d : TauCeti.ValidLieTypeIndex) :
    Nat.card (CFSG.RankThree.PerfectCover.hopfMultiplier d.Group) ≤
      128 * (NikolovSegal.T1.untwistedRank d.1 + 1) := by
  classical
  obtain ⟨t, n, p, f, hm, hpos, hn⟩ := exists_lieModel d
  obtain ⟨hcomm, ⟨g⟩⟩ := CFSG.Milestones.cl_lit_griess_schur_multipliers_all_models d.Group
    t n p f hm
  obtain ⟨hcard, hfin⟩ := card_generic_exceptional_le t n p f hpos
  haveI := hfin
  haveI : Finite (CFSG.Open.griessHopfMultiplier d.Group) := Finite.of_equiv _ g.toEquiv.symm
  rw [Nat.card_congr ((CFSG.RankThree.PerfectCover.hopfMultiplierEquivGriess _).toEquiv.symm.trans
      g.toEquiv)]
  refine hcard.trans ?_
  rcases le_total n 4 with h4 | h4
  · rw [max_eq_right h4]; omega
  · rw [max_eq_left h4]; omega

/-- Quasisimple covers of groups of Lie type have small centre (Schur multipliers, Griess). -/
theorem card_center_le_of_lie : ∃ C : ℕ, ∀ (d : TauCeti.ValidLieTypeIndex) (S : Type u) [Group S]
    [Finite S], IsQuasisimple S → (S ⧸ Subgroup.center S ≃* d.Group) →
      Nat.card (Subgroup.center S) ≤ C * (NikolovSegal.T1.untwistedRank d.1 + 1) := by
  classical
  refine ⟨128, fun d S _ _ hS e => ?_⟩
  obtain ⟨t, n, p, f, hm, hpos, hn⟩ := exists_lieModel d
  obtain ⟨hcomm, ⟨g⟩⟩ := CFSG.Milestones.cl_lit_griess_schur_multipliers_all_models d.Group
    t n p f hm
  obtain ⟨hcard, hfin⟩ := card_generic_exceptional_le t n p f hpos
  haveI : Group.IsPerfect S := ⟨hS.1⟩
  haveI : Group.IsPerfect d.Group := ⟨hcomm⟩
  haveI : Finite d.Group := Finite.of_equiv _ e.toEquiv
  let q : S →* d.Group :=
    (e : S ⧸ Subgroup.center S →* _).comp (QuotientGroup.mk' _)
  have hq : Function.Surjective q := e.surjective.comp (QuotientGroup.mk_surjective)
  have hker : q.ker = Subgroup.center S := by
    ext x
    simp [q, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
  obtain ⟨_, h, -, -, -, -, e', -⟩ :=
    CFSG.RankThree.PerfectCover.perfect_central_kernel_quotient_of_hopf_multiplier
      q hq hker.le
  haveI : Finite (CFSG.RankThree.PerfectCover.hopfMultiplier d.Group) :=
    haveI := hfin
    Finite.of_equiv _ (g.toEquiv.symm.trans
      (CFSG.RankThree.PerfectCover.hopfMultiplierEquivGriess _).toEquiv)
  rw [← hker, ← Nat.card_congr e'.toEquiv]
  have h1 : Nat.card (CFSG.RankThree.PerfectCover.hopfMultiplier d.Group) ≤ 32 * max n 4 := by
    rw [Nat.card_congr ((CFSG.RankThree.PerfectCover.hopfMultiplierEquivGriess _).toEquiv.symm.trans
      g.toEquiv)]
    exact hcard
  calc _ ≤ Nat.card (CFSG.RankThree.PerfectCover.hopfMultiplier d.Group) :=
        Nat.card_le_card_of_surjective _ (QuotientGroup.mk_surjective)
    _ ≤ 32 * max n 4 := h1
    _ ≤ 128 * (NikolovSegal.T1.untwistedRank d.1 + 1) := by
        rcases le_total n 4 with h4 | h4
        · rw [max_eq_right h4]; omega
        · rw [max_eq_left h4]; omega

end NikolovSegal.KeyThm.T1
