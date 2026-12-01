module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Generic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Catalog
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Alternating
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Lie

/-! # Assembly (node `qs-asm`) -/

public section

namespace NikolovSegal.Quasisimple

universe u

theorem isNonabSimple_of_mulEquiv {S T : Type u} [Group S] [Group T] (e : S ≃* T)
    (h : IsNonabSimple S) : IsNonabSimple T := by
  obtain ⟨hf, hs, hc⟩ := h
  refine ⟨Finite.of_equiv S e.toEquiv, MulEquiv.isSimpleGroup e.symm, ?_⟩
  intro hc'
  apply hc
  refine ⟨⟨fun a b => ?_⟩⟩
  have := hc'.is_comm.comm (e a) (e b)
  rw [← map_mul, ← map_mul] at this
  exact e.injective this

theorem isNonabSimple_ulift {S : Type u} [Group S] (h : IsNonabSimple S) :
    IsNonabSimple (ULift.{u} S) :=
  isNonabSimple_of_mulEquiv MulEquiv.ulift.symm h

theorem commutator_eq_top_of_nonab {S : Type u} [Group S] (h : IsNonabSimple S) :
    commutator S = ⊤ := by
  obtain ⟨_, hs, hc⟩ := h
  rcases (inferInstance : (commutator S).Normal).eq_bot_or_eq_top with h | h
  · exfalso; apply hc
    refine ⟨⟨fun a b => ?_⟩⟩
    have : a * b * a⁻¹ * b⁻¹ ∈ commutator S :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    rw [h, Subgroup.mem_bot] at this
    exact mul_inv_eq_one.mp (by simpa [mul_assoc] using this)
  · exact h

theorem card_alt_le {n : ℕ} (hn : n ≤ 6) (h5 : 5 ≤ n) :
    Nat.card (ULift.{u} (alternatingGroup (Fin n))) ≤ 360 := by
  rw [Nat.card_congr Equiv.ulift, Nat.card_eq_fintype_card]
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  rw [card_alternatingGroup, Fintype.card_fin]
  interval_cases n <;> simp [Nat.factorial]

/-- NS2 Theorem 1.9 for finite simple groups. -/
theorem twistedCoverBound_of_classification (hCFSG : TauCeti.ClassificationStatement.{u}) :
    TwistedCoverBound.{u} := by
  obtain ⟨B, hB⟩ := exists_card_sporadic_le
  obtain ⟨D0, hD0⟩ := exists_twistedCover_of_card_le.{u} (max 360 B)
  obtain ⟨δa, hδa⟩ := alt_commWidth
  obtain ⟨K, M, hKM⟩ := lie_autCover_largeField
  obtain ⟨N, hN0, hN⟩ := lie_outer_index_le K
  obtain ⟨δl, hδl⟩ := lie_commWidth_smallField K
  refine ⟨max D0 (max (2 ^ 2 * δa) (max (N ^ 2 * δl) M)), ?_⟩
  have key := simple_cases hCFSG
    (fun S _ => IsNonabSimple S → TwistedCover S (max D0 (max (2 ^ 2 * δa) (max (N ^ 2 * δl) M))))
    (fun e h hT => TwistedCover.of_mulEquiv e (h (isNonabSimple_of_mulEquiv e.symm hT)))
    ?_ ?_ ?_
  · intro S _ hS
    exact key S hS hS
  · intro n hn hU
    have hA := alt_isNonabSimple hn
    by_cases h7 : 7 ≤ n
    · have h := TwistedCover.of_commWidth_outer (hδa n hn) (alt_outer_index_le h7) (by norm_num)
      exact TwistedCover.of_mulEquiv MulEquiv.ulift.symm
        (TwistedCover.mono (by omega) h)
    · exact TwistedCover.mono (le_max_left _ _)
        (hD0 _ hU ((card_alt_le (by omega) hn).trans (le_max_left _ _)))
  · intro d _
    haveI : Finite d.Group := (lie_isNonabSimple d).1
    by_cases hd : d.fieldOrder ≤ K
    · have h := TwistedCover.of_commWidth_outer (hδl d hd) (hN d hd) hN0
      exact TwistedCover.of_mulEquiv MulEquiv.ulift.symm
        (TwistedCover.mono (by omega) h)
    · have h := TwistedCover.of_autCover (hKM d (not_le.mp hd))
      exact TwistedCover.of_mulEquiv MulEquiv.ulift.symm
        (TwistedCover.mono (by omega) h)
  · intro s hU
    refine TwistedCover.mono (le_max_left _ _) (hD0 _ hU ?_)
    rw [Nat.card_congr Equiv.ulift]
    exact (hB s).trans (le_max_right _ _)

/-- Bounded commutator width of finite simple groups. -/
theorem commWidthSimple_of_classification (hCFSG : TauCeti.ClassificationStatement.{u}) :
    CommWidthSimple.{u} := by
  obtain ⟨B, hB⟩ := exists_card_sporadic_le
  obtain ⟨δa, hδa⟩ := alt_commWidth
  obtain ⟨K, M, hKM⟩ := lie_autCover_largeField
  obtain ⟨δl, hδl⟩ := lie_commWidth_smallField K
  refine ⟨max δa (max δl (max M B)), ?_⟩
  intro S _ hS
  have key := simple_cases hCFSG
    (fun S _ => IsNonabSimple S → CommWidthLE S (max δa (max δl (max M B))))
    (fun e h hT => CommWidthLE.of_mulEquiv e (h (isNonabSimple_of_mulEquiv e.symm hT)))
    ?_ ?_ ?_
  · exact key S hS hS
  · intro n hn _
    exact CommWidthLE.of_mulEquiv MulEquiv.ulift.symm
      (CommWidthLE.mono (le_max_left _ _) (hδa n hn))
  · intro d _
    by_cases hd : d.fieldOrder ≤ K
    · exact CommWidthLE.of_mulEquiv MulEquiv.ulift.symm
        (CommWidthLE.mono (by omega) (hδl d hd))
    · exact CommWidthLE.of_mulEquiv MulEquiv.ulift.symm
        (CommWidthLE.mono (by omega) (CommWidthLE.of_autCover (hKM d (not_le.mp hd))))
  · intro s hU
    haveI : Finite (ULift.{u} s.Group) := hU.1
    refine CommWidthLE.mono ?_ (CommWidthLE.of_perfect (commutator_eq_top_of_nonab hU))
    rw [Nat.card_congr Equiv.ulift]
    exact (hB s).trans (by omega)

end NikolovSegal.Quasisimple
