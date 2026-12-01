module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Outer.Interface
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LS.TypeA
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LS.Classical
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LS.Exceptional
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LS.TwistedExceptional
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LS.Suzuki
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LS.ReeG2
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LS.ReeF4

/-!
# Weak Landazuri–Seitz: assembly over all families

`lieQuasirandomWeak` by case analysis on the Lie type index.

## Main results

* `lieQuasirandomWeak`: every quasisimple cover of a finite simple group of Lie type is
  quasirandom with a degree bound polynomial in `q` (weak Landazuri–Seitz minimal degree bound).

## Blueprint

Node `LS` of `BLUEPRINT.md` (input `LieQuasirandomWeak` of the outer route for Lie type; it also
feeds the class number bound `lieClassNumberBound_of_poly`, node `LCN`).

## References

* V. Landazuri, G. Seitz, *On the minimal degrees of projective representations of the finite
  Chevalley groups*, J. Algebra 32 (1974).
* N. Nikolov, D. Segal, Ann. Math. 165 (2007) (arXiv 1102.3037).
* P. Kleidman, M. Liebeck, *The subgroup structure of the finite classical groups*.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

universe u

open TauCeti in
/-- **Weak Landazuri–Seitz** for all families of groups of Lie type. -/
theorem lieQuasirandomWeak : LieQuasirandomWeak.{u} := by
  intro d S _ _ hS e
  obtain ⟨idx, hv⟩ := d
  cases idx with
  | A r q => exact lieQuasirandomWeak_typeA r q hv S hS e
  | twistedA r q =>
    exact lieQuasirandomWeak_classical ⟨_, hv⟩ (by trivial) (by simp) S hS e
  | B r q => exact lieQuasirandomWeak_classical ⟨_, hv⟩ (by trivial) (by simp) S hS e
  | C r q => exact lieQuasirandomWeak_classical ⟨_, hv⟩ (by trivial) (by simp) S hS e
  | D r q => exact lieQuasirandomWeak_classical ⟨_, hv⟩ (by trivial) (by simp) S hS e
  | twistedD r q => exact lieQuasirandomWeak_classical ⟨_, hv⟩ (by trivial) (by simp) S hS e
  | E6 q => exact lieQuasirandomWeak_exceptional ⟨_, hv⟩ ⟨q, by simp⟩ S hS e
  | E7 q => exact lieQuasirandomWeak_exceptional ⟨_, hv⟩ ⟨q, by simp⟩ S hS e
  | E8 q => exact lieQuasirandomWeak_exceptional ⟨_, hv⟩ ⟨q, by simp⟩ S hS e
  | F4 q => exact lieQuasirandomWeak_exceptional ⟨_, hv⟩ ⟨q, by simp⟩ S hS e
  | G2 q => exact lieQuasirandomWeak_exceptional ⟨_, hv⟩ ⟨q, by simp⟩ S hS e
  | twistedE6 q => exact lieQuasirandomWeak_twistedExceptional ⟨_, hv⟩ ⟨q, by simp⟩ S hS e
  | trialityD4 q => exact lieQuasirandomWeak_twistedExceptional ⟨_, hv⟩ ⟨q, by simp⟩ S hS e
  | suzuki m => exact lieQuasirandomWeak_suzuki (m := m) hv S hS e
  | reeG2 m => exact ReeG2.lieQuasirandomWeak_reeG2 ⟨_, hv⟩ ⟨m, rfl⟩ S hS e
  | reeF4 m => exact lieQuasirandomWeak_reeF4_tits ⟨_, hv⟩ (Or.inl ⟨m, rfl⟩) S hS e
  | tits => exact lieQuasirandomWeak_reeF4_tits ⟨_, hv⟩ (Or.inr rfl) S hS e

end NikolovSegal.KeyThm.T1
