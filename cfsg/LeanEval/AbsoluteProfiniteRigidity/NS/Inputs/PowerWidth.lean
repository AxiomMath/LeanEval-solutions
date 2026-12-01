module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Defs
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Alt.Main
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Catalog
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Basic

/-! # Input P from the classification (sub-lead `powers`, node `pw-asm`)

Case split `Quasisimple.simple_cases`: alternating (`alt_powWidth`; degrees `< n₀` have bounded
order), Lie type (`lie_powWidth`), sporadic (`exists_card_sporadic_le`: absorbed in `B`).
-/

public section

namespace NikolovSegal

universe u

/-- **I3.** -/
theorem powerWidthSimple_of_classification (hCFSG : TauCeti.ClassificationStatement.{u}) :
    PowerWidthSimple.{u} := by
  intro q hq
  obtain ⟨n₀, hA, hAalt⟩ := PowerWidth.alt_powWidth q hq
  obtain ⟨Bl, hl, hlie⟩ := PowerWidth.lie_powWidth q hq
  obtain ⟨Bs, hBs⟩ := Quasisimple.exists_card_sporadic_le
  let Ba : ℕ := (Finset.range (n₀ + 5)).sup fun n => Nat.card (alternatingGroup (Fin n))
  refine ⟨max (max Bl Bs) Ba, max hA hl, ?_⟩
  intro S _ _ hS hnc hB s
  have key := Quasisimple.simple_cases hCFSG
    (fun (S : Type u) [Group S] => max (max Bl Bs) Ba < Nat.card S →
      PowerWidth.PowWidthLE S q (max hA hl))
    (fun {S T} _ _ e hP hT => by
      have : Nat.card S = Nat.card T := Nat.card_congr e.toEquiv
      exact (hP (by omega)).of_mulEquiv e)
    (fun n hn hc => by
      have hcard : Nat.card (ULift.{u} (alternatingGroup (Fin n))) =
          Nat.card (alternatingGroup (Fin n)) := Nat.card_congr Equiv.ulift
      rw [hcard] at hc
      have hn0 : n₀ ≤ n := by
        by_contra hlt
        push Not at hlt
        have : Nat.card (alternatingGroup (Fin n)) ≤ Ba :=
          Finset.le_sup (f := fun n => Nat.card (alternatingGroup (Fin n)))
            (Finset.mem_range.2 (by omega))
        omega
      exact ((hAalt n hn0).mono (le_max_left _ _)).of_mulEquiv MulEquiv.ulift.symm)
    (fun d hc => by
      have hcard : Nat.card (ULift.{u} d.Group) = Nat.card d.Group := Nat.card_congr Equiv.ulift
      rw [hcard] at hc
      exact ((hlie d (by omega)).mono (le_max_right _ _)).of_mulEquiv MulEquiv.ulift.symm)
    (fun s' hc => by
      have hcard : Nat.card (ULift.{u} s'.Group) = Nat.card s'.Group := Nat.card_congr Equiv.ulift
      have := hBs s'
      omega)
    S ⟨inferInstance, hS, hnc⟩ hB s
  exact key

end NikolovSegal
