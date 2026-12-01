module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Cover
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.InvolLift
public import LeanEval.Ore.Sporadic.Fi24D.CentEq

/-!
# Lift data for the Fi24′ classes with even centraliser

If the centraliser in `J = Fi24′` of the class representative `rep i` has even order (`2 ∣ cenT i`), then every
element of `C(ζ) ≤ M` over that class commutes with an involution of `M` (`not_noInvolComm_of_even`), so the side
condition `NoInvolComm` fails and `LiftDataCoset` exists (`liftDataCoset_of_even`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Existence CFSG.Monster.Generated CFSG.Monster.Griess CFSG.YGroups
  CFSG.HardMathSupport.Dickson.I271 CFSG.HardMathSupport.Dickson.I271.TabMThreeA

/-- An element of `C(ζ)` over a class of `J` with even centraliser commutes with an involution of `M`. -/
theorem not_noInvolComm_of_even (hG : Gmat = AutO) (i : Fin 108) (heven : 2 ∣ Fi24D.cenT i)
    (x : ↥(yMc hG).range)
    (hx : IsConj (Fi24D.rep i) (coverHom (yMc hG) yJ (ker_yMc_le hG) x)) :
    ¬ NoInvolComm (x : MGriess) := by
  have hc := centralizer_zetaM_eq_range tabBThreeACard_thm hG
  have h := ker_yMc_le hG
  obtain ⟨hζ3, -, -, hker⟩ := ker_coverHom_yMc hG h
  have hfin : Finite CFSG.Sporadic.Fi24.J := inferInstance
  intro hn
  obtain ⟨w, hw2, hw⟩ := exists_invol_comm_of_cover_of_even (yMc hG).range (coverHom (yMc hG) yJ h)
    (coverHom_surjective h yJ_surjective) (zetaM hG) hζ3
    (by
      intro d
      have : (d : MGriess) ∈ Subgroup.centralizer ({zetaM hG} : Set MGriess) := by
        rw [hc]; exact d.2
      exact Subgroup.mem_centralizer_singleton_iff.1 this)
    hker x (Fi24D.rep i) hx (by rw [Fi24D.cent_eq]; exact heven)
  exact hn w hw2 hw

/-- A class with even centraliser admits coset lift data (the side condition `NoInvolComm` fails on all of it). -/
theorem liftDataCoset_of_even (hG : Gmat = AutO) (i : Fin 108) (heven : 2 ∣ Fi24D.cenT i) :
    Nonempty (LiftDataCoset hG NoInvolComm (Fi24D.rep i)) := by
  have h := ker_yMc_le hG
  obtain ⟨hζ3, -, hzr, hker⟩ := ker_coverHom_yMc hG h
  obtain ⟨y, hy⟩ := yJ_surjective (Fi24D.rep i)
  refine ⟨⟨y, by rw [hy], ?_⟩⟩
  intro k _
  right; left
  have hz1 : coverHom (yMc hG) yJ h (⟨zetaM hG, hzr⟩ : ↥(yMc hG).range) = 1 :=
    (hker _).2 (Subgroup.mem_zpowers _)
  have hθ : coverHom (yMc hG) yJ h ((yMc hG).rangeRestrict y * (⟨zetaM hG, hzr⟩ : ↥(yMc hG).range) ^ k)
      = yJ y := by
    rw [map_mul, map_pow, hz1, one_pow, mul_one, coverHom_rangeRestrict]
  exact not_noInvolComm_of_even hG i heven ((yMc hG).rangeRestrict y * (⟨zetaM hG, hzr⟩ : ↥(yMc hG).range) ^ k)
    (by rw [hθ, hy])

/-- The lift data needed for the Fi24′ class `i` (Monster model `gmat_eq_griess`): coset form, or rooted form for a
single exponent `m` prime to 3. -/
@[expose] def OddData (i : Fin 108) : Prop :=
  Nonempty (LiftDataCoset CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess NoInvolComm
      (Fi24D.rep i)) ∨
    ∃ m : ℕ, ∀ a : ℕ, (a = 1 ∨ a = 2) → Nonempty (LiftData
      CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess NoInvolComm (Fi24D.rep i) m a)

/-- The classes with odd centraliser order (`cenT i` odd). -/
@[expose] def oddClasses : List (Fin 108) :=
  [31, 54, 57, 69, 73, 74, 83, 84, 85, 87, 88, 91, 92, 93, 98, 99, 100, 101, 105, 106]

theorem even_or_mem_oddClasses : ∀ i : Fin 108, 2 ∣ Fi24D.cenT i ∨ i ∈ oddClasses := by
  decide +kernel

/-- **`M_local_3A` from the lift data of the odd-centraliser classes only.** -/
theorem local3A_of_oddData (hodd : ∀ i ∈ oddClasses, OddData i) :
    ∀ g ∈ Subgroup.centralizer ({t3A} : Set Gmat), t3A ∈ Subgroup.zpowers g →
      NoInvol g → g ∈ commutatorSet Gmat := by
  have hall : ∀ i : Fin 108, OddData i := fun i => by
    rcases even_or_mem_oddClasses i with h | h
    · exact Or.inl (liftDataCoset_of_even _ i h)
    · exact hodd i h
  have : ∀ i : Fin 108, ∃ m : ℕ,
      (∀ a : ℕ, (a = 1 ∨ a = 2) → Nonempty (LiftData CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess
        NoInvolComm (Fi24D.rep i) m a)) ∨
      Nonempty (LiftDataCoset CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess NoInvolComm
        (Fi24D.rep i)) := fun i => by
    rcases hall i with h | ⟨m, hm⟩
    · exact ⟨1, Or.inr h⟩
    · exact ⟨m, Or.inl hm⟩
  choose m hm using this
  exact local3A_of_data m hm

end CFSG.LeanEval.Ore.M
