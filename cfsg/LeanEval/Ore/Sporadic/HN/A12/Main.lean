module

public import LeanEval.Ore.Sporadic.HN.A12.Data
public import LeanEval.Ore.Sporadic.ClassPartition
public import LeanEval.Ore.Sporadic.HN.A12.Fusion

/-!
# `A₁₂`: exact class data (centraliser orders, non-conjugacy, class sizes)
-/

public section

namespace CFSG.LeanEval.Ore.HNA12

open Equiv Perm

theorem card_centralizer_repA (j : Fin 43) :
    Nat.card (Subgroup.centralizer ({repA j} : Set (alternatingGroup (Fin 12)))) = cAj j :=
  card_centralizer_alt_eq _ (cycleType_repA j)

theorem isConj_perm_of_isConj {σ τ : alternatingGroup (Fin 12)} (h : IsConj σ τ) :
    IsConj (σ : Perm (Fin 12)) (τ : Perm (Fin 12)) := by
  obtain ⟨π, hπ⟩ := isConj_iff.1 h
  exact isConj_iff.2 ⟨π, congrArg Subtype.val hπ⟩

theorem repQ_not_isConj {q q' : List ℕ × Bool} (hq : q ∈ spec) (hq' : q' ∈ spec) (hne : q ≠ q') :
    ¬ IsConj (repQ q hq) (repQ q' hq') := by
  by_cases hp : q.1 = q'.1
  · obtain ⟨p, b⟩ := q
    obtain ⟨p', b'⟩ := q'
    simp only at hp
    subst hp
    have twin : ∀ (hq : (p, false) ∈ spec) (hq' : (p, true) ∈ spec),
        ¬ IsConj (repQ (p, false) hq) (repQ (p, true) hq') := by
      intro hq hq'
      have hsp : splitP p := (spec_ok _ hq').2.2 rfl
      have hC : Subgroup.centralizer ({((baseRep p (spec_ok _ hq).1 (spec_ok _ hq).2.1 :
          alternatingGroup (Fin 12)) : Perm (Fin 12))} : Set (Perm (Fin 12))) ≤
          alternatingGroup (Fin 12) :=
        (centralizer_le_alt_iff_splitP (cycleType_baseRep _ _)).2 hsp
      have := not_isConj_conjAlt _ hC (swap 0 1) (Equiv.Perm.sign_swap (by decide))
      exact this
    cases b <;> cases b'
    · exact absurd rfl hne
    · exact twin hq hq'
    · intro h; exact twin hq' hq h.symm
    · exact absurd rfl hne
  · intro h
    have h1 := (isConj_iff_cycleType_eq).1 (isConj_perm_of_isConj h)
    rw [cycleType_repQ, cycleType_repQ] at h1
    exact pf_inj _ hq _ hq' hp h1

theorem repA_not_isConj {i j : Fin 43} (hij : i ≠ j) : ¬ IsConj (repA i) (repA j) := by
  unfold repA
  refine repQ_not_isConj _ _ ?_
  intro h
  exact hij (Fin.ext ((List.Nodup.getElem_inj_iff spec_nodup).1 h))

theorem card_alt : Nat.card (alternatingGroup (Fin 12)) = Nat.factorial 12 / 2 := by
  rw [nat_card_alternatingGroup]; simp

theorem class_card_repA (j : Fin 43) :
    Nat.card {y : alternatingGroup (Fin 12) // IsConj (repA j) y} * cAj j = Nat.factorial 12 / 2 := by
  have h := CFSG.LeanEval.Ore.card_class_mul (repA j)
  rw [card_alt] at h
  have hc : Nat.card {g : alternatingGroup (Fin 12) // g * repA j = repA j * g} =
      Nat.card (Subgroup.centralizer ({repA j} : Set (alternatingGroup (Fin 12)))) :=
    Nat.card_congr (Equiv.subtypeEquivRight (q := fun g => g ∈ Subgroup.centralizer
      ({repA j} : Set (alternatingGroup (Fin 12)))) (fun g => by
        rw [Subgroup.mem_centralizer_singleton_iff]))
  rw [hc, card_centralizer_repA j] at h
  exact h

theorem sum_class_sizes : ∑ j : Fin 43, (Nat.factorial 12 / 2) / cAj j = Nat.factorial 12 / 2 := by
  decide +kernel

/-- The explicit centraliser orders `|C_{A₁₂}(repA j)|`. -/
theorem cAj_table : (List.finRange 43).map cAj =
    [11, 10, 27, 27, 16, 16, 35, 21, 28, 420, 36, 24, 18, 144, 144, 50, 20, 45, 60, 180, 120,
     12600, 48, 128, 384, 72, 72, 192, 2880, 972, 486, 144, 6480, 576, 1440, 544320, 23040, 4608,
     161280, 239500800, 11, 27, 35] := by decide +kernel

/-- **Fusion lower bound.** If `f : A₁₂ → G` and the listed representatives `repA j` (`j ∈ J`) are all
`G`-conjugate to `g`, then `#{x ∈ A₁₂ : f x ∼ g} ≥ ∑_{j ∈ J} |A₁₂| / cAj j`. -/
theorem a12_fusion_lower_bound {G : Type*} [Group G] (f : alternatingGroup (Fin 12) →* G) (g : G)
    (J : Finset (Fin 43)) (hconj : ∀ j ∈ J, IsConj g (f (repA j))) :
    ∑ j ∈ J, (Nat.factorial 12 / 2) / cAj j ≤
      Nat.card {x : alternatingGroup (Fin 12) // IsConj g (f x)} := by
  have := sum_class_sizes_le f g J repA (fun i _ j _ hij => repA_not_isConj hij) hconj cAj
    (fun j _ => card_centralizer_repA j)
  rwa [card_alt] at this

end CFSG.LeanEval.Ore.HNA12
