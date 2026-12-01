module

public import LeanEval.Ore.Lie.TrialityD4.Cert2.Bridge
public import LeanEval.Ore.Sporadic.D3D42.Wrapper

/-! The class-partition certificate for `⟨permA, permB⟩ ≤ Perm (Fin 819)` (`³D₄(2)`): the CertKit
certificate `D3D42.ore_AB` (in the bridge's coordinates), with `card_closure_AB_le` as the order bound. -/

@[expose] public section

namespace CFSG.LeanEval.Ore.TrialityD4Cert2

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
open CFSG.LeanEval.Ore.CertKit.D3D42 in
theorem permA_eq : ∀ i : Fin 819, (permA i : ℕ) = AorigL.getD i 0 := by
  have h : ∀ i < 819, (permL 3).getD ((permL 2).getD i 0) 0 = AorigL.getD i 0 := by decide +kernel
  intro i
  show (permOf 3 (permOf 2 i) : ℕ) = _
  rw [permOf_val, permOf_val]; exact h i i.2

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
open CFSG.LeanEval.Ore.CertKit.D3D42 in
theorem permB_eq : ∀ i : Fin 819, (permB i : ℕ) = BorigL.getD i 0 := by
  have h : ∀ i < 819, (permL 0).getD ((permL 4).getD ((permL 1).getD ((permL 3).getD i 0) 0) 0) 0
      = BorigL.getD i 0 := by decide +kernel
  intro i
  show (permOf 0 (permOf 4 (permOf 1 (permOf 3 i))) : ℕ) = _
  rw [permOf_val, permOf_val, permOf_val, permOf_val]; exact h i i.2

theorem cert_ore_AB (q : TauCeti.PrimePower) (hq : q.card = 2)
    (hv : (TauCeti.LieTypeIndex.trialityD4 q).Valid) :
    commutatorSet (Subgroup.closure ({permA, permB} : Set (Equiv.Perm (Fin 819)))) = Set.univ :=
  CertKit.D3D42.ore_AB permA permB permA_eq permB_eq (card_closure_AB_le q hq hv)

end CFSG.LeanEval.Ore.TrialityD4Cert2
