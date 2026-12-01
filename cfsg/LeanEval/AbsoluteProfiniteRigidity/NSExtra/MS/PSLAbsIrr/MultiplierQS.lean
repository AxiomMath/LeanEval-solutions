module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.PSLAbsIrr.ClassNumber
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.PSLAbsIrr.QSEmbed
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.PSLAbsIrr.SimpleLie
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LieFacts.CenterBound
public import CFSG.Alternating.Multipliers.Main
public import CFSG.LieType.Steinberg.CentralExt.MultiplierCongr
public import CFSG.RankThree.PerfectCover.HopfFormula

/-!
# Schur multipliers of the simple factors of `L ≤ PSL_n(K)` (CFSG)

* `card_hopfMultiplier_congr`: `|M(X)|` is an isomorphism invariant;
* `card_hopfMultiplier_simple_le`: a non-abelian finite simple group has `|M(T)| ≤ C` (alternating,
  sporadic) or is of Lie type `d` with `|M(T)| ≤ 128 (rank d + 1)`;
* `multiplier_le_of_quasisimple`: if `T ≅ Q / Z(Q)` with `Q ≤ SL_m(K)` quasisimple absolutely
  irreducible then `|M(T)| ≤ |K|^{c m}`.

## Blueprint

BLUEPRINT.md node **NS** (Nikolov–Segal), in the absolutely irreducible scheme of `BLUEPRINT-AbsIrr.md` (§6: the sorry-free replacement of the leaves of `PSL.exists_reps`)

## References

* Nikolov–Segal, *On finitely generated profinite groups, I: strong completeness and uniform bounds*, Ann. of Math. 165 (2007), 171–238 (the `PSL_n(K)` absolutely irreducible case of the class-number / isomorphism-type bounds)
* Schur multipliers of simple groups: Griess, *Schur multipliers of finite simple groups of Lie type*, Trans. AMS 183 (1973), 355–421; Kleidman–Liebeck, *The subgroup structure of the finite classical groups*, LMS Lecture Notes 129 (1990), Table 5.1.D.
-/

@[expose] public section

namespace NikolovSegal.MS.APR

open CFSG.RankThree.PerfectCover

/-- The order of the Hopf multiplier is an isomorphism invariant. -/
theorem card_hopfMultiplier_congr {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) :
    Nat.card (hopfMultiplier X) = Nat.card (hopfMultiplier Y) :=
  (Nat.card_congr (hopfMultiplierEquivGriess X).symm.toEquiv).trans
    ((Nat.card_congr (CFSG.LieType.Steinberg.CentralExt.griessHopfMultiplierCongr e).toEquiv).trans
      (Nat.card_congr (hopfMultiplierEquivGriess Y).toEquiv))

/-- **Multipliers of simple groups (CFSG).**  A non-abelian finite simple group has either
`|M(T)| ≤ C` or is of Lie type `d` with `|M(T)| ≤ 128 (rank d + 1)`. -/
theorem card_hopfMultiplier_simple_le (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ C : ℕ, ∀ (T : Type) [Group T] [Finite T], IsSimpleGroup T →
      (¬ ∀ x y : T, x * y = y * x) →
      Nat.card (hopfMultiplier T) ≤ C ∨
        ∃ d : TauCeti.ValidLieTypeIndex, Nonempty (T ≃* d.Group) ∧
          Nat.card (hopfMultiplier T) ≤ 128 * (NikolovSegal.T1.untwistedRank d.1 + 1) := by
  classical
  refine ⟨(∑ m ∈ Finset.range 8, Nat.card (hopfMultiplier (alternatingGroup (Fin m)))) +
    (∑ s : TauCeti.SporadicName,
      Nat.card (hopfMultiplier (TauCeti.CFSGIndex.Group (.sporadic s)))) + 2, ?_⟩
  intro T _ _ hT hab
  obtain ⟨i, ⟨e⟩⟩ := (TauCeti.classificationStatement_iff.mp hCFSG) T
  cases i with
  | cyclic p hp =>
    exfalso; apply hab; intro x y
    exact e.injective (by simp only [map_mul]; exact mul_comm _ _)
  | alternating m hm =>
    left
    have e' : T ≃* alternatingGroup (Fin m) := e
    rw [card_hopfMultiplier_congr e']
    by_cases h8 : m < 8
    · have := Finset.single_le_sum (f := fun m => Nat.card (hopfMultiplier (alternatingGroup (Fin m))))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 h8)
      omega
    · rw [CFSG.Alternating.Multipliers.card_hopfMultiplier_alternatingGroup (by omega)]
      omega
  | lie d =>
    right
    exact ⟨d, ⟨e⟩, by
      rw [card_hopfMultiplier_congr e]
      exact NikolovSegal.KeyThm.T1.card_hopfMultiplier_le_of_lie d⟩
  | sporadic s =>
    left
    rw [card_hopfMultiplier_congr e]
    have := Finset.single_le_sum (f := fun s : TauCeti.SporadicName =>
      Nat.card (hopfMultiplier (TauCeti.CFSGIndex.Group (.sporadic s))))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
    omega

/-- **CFSG core, one tensor factor (multiplier version).** -/
theorem multiplier_le_of_quasisimple (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ c : ℕ, ∀ (m : ℕ), 2 ≤ m → ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
    ∀ Q ∈ RandomGeneration.ClassS.QS K m, ∀ (T : Type) [Group T] [Finite T], IsSimpleGroup T →
      (¬ ∀ x y : T, x * y = y * x) →
      Nonempty ((Q ⧸ Subgroup.center Q) ≃* T) →
      Nat.card (hopfMultiplier T) ≤ Fintype.card K ^ (c * m) := by
  obtain ⟨C, hC⟩ := card_hopfMultiplier_simple_le hCFSG
  refine ⟨C + 40, fun m hm K _ _ _ Q hQ T _ _ hT hab ⟨eQ⟩ => ?_⟩
  set q := Fintype.card K with hqdef
  have hq : 2 ≤ q := Fintype.one_lt_card
  rcases hC T hT hab with h | ⟨d, ⟨e⟩, h⟩
  · calc Nat.card (hopfMultiplier T) ≤ C := h
      _ ≤ 2 ^ C := Nat.lt_two_pow_self.le
      _ ≤ q ^ C := Nat.pow_le_pow_left hq _
      _ ≤ q ^ ((C + 40) * m) := Nat.pow_le_pow_right (by omega) (by nlinarith)
  · obtain ⟨φ0, hφ0⟩ := exists_injective_quotCenter_projectiveSL Q hQ.2
    let φ := φ0.comp eQ.symm.toMonoidHom
    have hφ : Function.Injective φ := hφ0.comp eQ.symm.injective
    have hl := lie_fieldOrder_pow_le d hab e φ hφ
    have hQ1 := TauCeti.LieTypeIndex.one_lt_fieldOrder d.1
    set r := NikolovSegal.T1.untwistedRank d.1
    have h1 : r + 1 ≤ q ^ (10 * (m + 4)) :=
      calc r + 1 ≤ 2 ^ (r + 1) := Nat.lt_two_pow_self.le
        _ ≤ d.fieldOrder ^ (r + 1) := Nat.pow_le_pow_left hQ1 _
        _ ≤ _ := hl
    have h128 : 128 ≤ q ^ 7 := calc 128 = 2 ^ 7 := by norm_num
      _ ≤ q ^ 7 := Nat.pow_le_pow_left hq 7
    calc Nat.card (hopfMultiplier T) ≤ 128 * (r + 1) := h
      _ ≤ q ^ 7 * q ^ (10 * (m + 4)) := Nat.mul_le_mul h128 h1
      _ = q ^ (10 * m + 47) := by rw [← pow_add]; ring_nf
      _ ≤ q ^ ((C + 40) * m) := Nat.pow_le_pow_right (by omega) (by nlinarith)

end NikolovSegal.MS.APR
