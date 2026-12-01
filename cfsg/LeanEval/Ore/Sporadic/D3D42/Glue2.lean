module

public import LeanEval.Ore.Sporadic.D3D42.Glue

public section

namespace CFSG.LeanEval.Ore.CertKit.D3D42

open Equiv CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KS.Raw.Orb

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem okA : okPair data.CA data.CAi = true := by decide +kernel
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem okB : okPair data.CB data.CBi = true := by decide +kernel
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem ok8 : ∀ i < 8, okPair (G8code.getD i 0) (G8inv.getD i 0) = true := by decide +kernel

/-- the generators `A`, `B` of the certificate data. -/
noncomputable def permA : Perm (Fin 819) := mkPerm _ _ okA
noncomputable def permB : Perm (Fin 819) := mkPerm _ _ okB
/-- the eight generators of the permutation model. -/
noncomputable def gen8 (i : Fin 8) : Perm (Fin 819) := mkPerm _ _ (ok8 i i.2)

theorem hA : data.E.PR data.CA permA := (prep_mkPerm _ _ okA).1
theorem hAi : data.E.PR data.CAi permA⁻¹ := (prep_mkPerm _ _ okA).2
theorem hB : data.E.PR data.CB permB := (prep_mkPerm _ _ okB).1
theorem hBi : data.E.PR data.CBi permB⁻¹ := (prep_mkPerm _ _ okB).2
theorem h8 (i : Fin 8) : data.E.PR (G8code.getD i 0) (gen8 i) := (prep_mkPerm _ _ (ok8 i i.2)).1
theorem h8i (i : Fin 8) : data.E.PR (G8inv.getD i 0) (gen8 i)⁻¹ := (prep_mkPerm _ _ (ok8 i i.2)).2

end CFSG.LeanEval.Ore.CertKit.D3D42
