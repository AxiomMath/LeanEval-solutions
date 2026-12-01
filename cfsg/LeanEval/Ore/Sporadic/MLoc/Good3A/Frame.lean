module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Cover
public import LeanEval.Ore.Sporadic.MLoc.ThreeAConj
public import LeanEval.Ore.Sporadic.MLoc.Good3A

/-!
# `Good3A` from per-class lift data

`S3` is the (conjugation invariant) side condition on the Griess side; `good3A_of_data` derives `Good3A`
from `LiftDataCoset` for the 108 classes of `Fi24′`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Existence CFSG.Monster.Generated CFSG.Monster.Griess CFSG.YGroups
  CFSG.HardMathSupport.Dickson.I271 CFSG.HardMathSupport.Dickson.I271.TabMThreeA

/-- `OtherGoodRoot` is conjugation invariant -/
theorem otherGoodRoot_conj (x g : Gmat) (h : OtherGoodRoot g) : OtherGoodRoot (x * g * x⁻¹) := by
  obtain ⟨t, ht, h1, h2⟩ := h
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 ht
  refine ⟨x * t * x⁻¹, Subgroup.mem_zpowers_iff.2 ⟨k, ?_⟩, ?_, ?_⟩
  · rw [← hk]; simpa using (map_zpow (MulAut.conj x) g k).symm
  · intro h'
    apply h1
    have := congrArg (fun y => x⁻¹ * y * x) h'
    simpa [mul_assoc] using this
  · have hc : IsConj t (x * t * x⁻¹) := isConj_iff.2 ⟨x, rfl⟩
    rcases h2 with h | h | h | h
    · exact Or.inl (h.trans hc)
    · exact Or.inr (Or.inl (h.trans hc))
    · exact Or.inr (Or.inr (Or.inl (h.trans hc)))
    · exact Or.inr (Or.inr (Or.inr (h.trans hc)))

/-- the side condition of `Good3A`, on the Griess side -/
@[expose] def S3 (g : MGriess) : Prop :=
  ¬ NoInvolComm g ∧ (∀ c : MGriess, eG (c * g * c⁻¹) ∉ HmatG) ∧ ¬ OtherGoodRoot (eG g)

theorem S3_conj (x g : MGriess) (h : S3 g) : S3 (x * g * x⁻¹) := by
  refine ⟨fun hn => h.1 ?_, fun c => ?_, ?_⟩
  · have := noInvolComm_conj' x⁻¹ hn
    simpa [mul_assoc] using this
  · have := h.2.1 (c * x)
    simpa [mul_assoc] using this
  · intro ho
    apply h.2.2
    have := otherGoodRoot_conj (eG x)⁻¹ _ ho
    simpa [map_mul, mul_assoc] using this

/-- The class cover for any side condition. -/
theorem local3A_hcov_gen (S : MGriess → Prop) :
    ∀ g ∈ Subgroup.centralizer
          ({zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess} : Set MGriess),
        zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess ∈ Subgroup.zpowers g →
        S g → ∃ i : Fin 108, ∃ x : ↥(yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess).range,
          (x : MGriess) = g ∧ IsConj (CFSG.LeanEval.Ore.Fi24D.rep i)
            (coverHom (yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess) yJ
            (ker_yMc_le CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess) x) := by
  intro g hg _ _
  have hc := centralizer_zetaM_eq_range tabBThreeACard_thm
    CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess
  have hx : g ∈ (yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess).range := by
    rw [← hc]; exact hg
  obtain ⟨i, hi⟩ := CFSG.LeanEval.Ore.Fi24D.rep_cover_isConj
    (coverHom (yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess) yJ
      (ker_yMc_le CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess) ⟨g, hx⟩)
  exact ⟨i, ⟨g, hx⟩, rfl, hi⟩

/-- **`Good3A` from per-class lift data** for the side condition `S3`. -/
theorem good3A_of_data
    (hdata : ∀ i : Fin 108, Nonempty (LiftDataCoset CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess
      S3 (CFSG.LeanEval.Ore.Fi24D.rep i))) : Good3A := by
  have key := gmat_of_griess_3A_pred
    (fun g => ¬ NoInvolComm g ∧ (∀ c : Gmat, c * g * c⁻¹ ∉ HmatG) ∧ ¬ OtherGoodRoot g)
    (fun c g h => ⟨fun hno => h.1 (by simpa [mul_assoc] using noInvolComm_conj' c⁻¹ hno),
      fun d => by simpa [mul_assoc] using h.2.1 (d * c), fun ho => h.2.2 (by
        have := otherGoodRoot_conj c⁻¹ _ ho
        simpa [mul_assoc] using this)⟩)
    (fun g hg hroot hS => ?_)
  · intro g hg hH hroot hO
    obtain ⟨t, ht, -, hconj⟩ := hroot
    obtain ⟨c, hc⟩ := isConj_iff.1 hconj
    -- g' = c⁻¹ g c
    have hcomm : g * t = t * g := by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 ht
      rw [← hk]; exact ((Commute.refl g).zpow_right k).eq
    have hz : t3A ∈ Subgroup.zpowers (c⁻¹ * g * c⁻¹⁻¹) := by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 ht
      refine Subgroup.mem_zpowers_iff.2 ⟨k, ?_⟩
      have : (c⁻¹ * g * c⁻¹⁻¹) ^ k = c⁻¹ * g ^ k * c⁻¹⁻¹ := by
        simpa using (map_zpow (MulAut.conj c⁻¹) g k).symm
      rw [this, hk, ← hc]; group
    have hcg : c⁻¹ * g * c⁻¹⁻¹ ∈ Subgroup.centralizer ({t3A} : Set Gmat) := by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hz
      rw [Subgroup.mem_centralizer_singleton_iff, ← hk]
      exact ((Commute.refl _).zpow_left k).eq.symm
    refine mem_commutatorSet_of_conj c⁻¹ (key _ hcg hz ⟨?_, ?_, ?_⟩)
    · intro hno
      -- the involution c⁻¹ tGmat c commutes with g' ?  g commutes with tGmat
      have hgt := Subgroup.mem_centralizer_singleton_iff.1 hg
      refine hno (c⁻¹ * CFSG.Monster.Existence.tGmat * c⁻¹⁻¹) ?_ ?_
      · rw [← CFSG.Monster.Tri.orderOf_tGmat]
        simpa using MulEquiv.orderOf_eq (MulAut.conj c⁻¹) CFSG.Monster.Existence.tGmat
      · have : CFSG.Monster.Existence.tGmat * g = g * CFSG.Monster.Existence.tGmat := hgt.symm
        calc c⁻¹ * CFSG.Monster.Existence.tGmat * c⁻¹⁻¹ * (c⁻¹ * g * c⁻¹⁻¹)
            = c⁻¹ * (CFSG.Monster.Existence.tGmat * g) * c⁻¹⁻¹ := by group
          _ = c⁻¹ * (g * CFSG.Monster.Existence.tGmat) * c⁻¹⁻¹ := by rw [this]
          _ = c⁻¹ * g * c⁻¹⁻¹ * (c⁻¹ * CFSG.Monster.Existence.tGmat * c⁻¹⁻¹) := by group
    · intro d
      simpa [mul_assoc] using hH (d * c⁻¹)
    · intro ho
      apply hO
      have := otherGoodRoot_conj c _ ho
      simpa [mul_assoc] using this
  · have h1 := local3A_core' CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess
      CFSG.LeanEval.Ore.Fi24D.rep (fun _ => 0) S3 S3_conj (local3A_hcov_gen S3)
      (fun i => Or.inr (hdata i)) g hg hroot ⟨fun hno => hS.1 (fun w hw2 hwc =>
        hno (eG.symm w) (by rw [MulEquiv.orderOf_eq]; exact hw2) (by
          have := congrArg eG.symm hwc
          simpa [map_mul] using this)), fun c => by simpa using hS.2.1 (eG c), by simpa using hS.2.2⟩
    exact h1

end CFSG.LeanEval.Ore.M
