module

public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.CentEquiv
public import LeanEval.Ore.Sporadic.Fi23.BigWit
public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.CertKitBig.Split

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Equiv CFSG.LeanEval.Ore.CertKitBig Fi23Tables Wit

@[expose] def r5cs : List PA := [(false, 0, 0), (false, 1, 0), (false, 2, 0), (false, 3, 0), (false, 4, 83), (false, 5, 0)]

@[expose] def r5P : List PA := [(false, 0, 30579), (false, 1, 2322), (false, 2, 21012), (false, 3, 3), (false, 4, 251), (false, 5, 2)]

@[expose] def r5A : ℕ → List ℕ := fun i => ([[0, 1, 2, 3, 78, 1019, 1059, 1331, 1478, 2625, 2687, 2931, 3269, 3390, 4011, 4021, 5775, 5902, 6085, 6281, 6907, 7758, 9363, 9824, 10561, 10671, 10873, 11228, 11447, 11674, 11675, 11797, 12685, 12727, 13015, 13428, 14077, 14107, 14357, 15052, 15472, 15529, 16302, 16563, 17456, 17874, 17981, 18070, 19251, 19703, 20293, 20867, 21189, 22945, 23345, 23629, 25567, 25951, 26250, 27257, 28380, 28914, 29772], [1, 1331, 3269, 5902, 6085, 6281, 6907, 7758, 9824, 10561, 10671, 11447, 11674, 12727, 13428, 14357, 15052, 15529, 16302, 17456, 17874, 18070, 20293, 20867, 21189, 23629, 25951, 26250, 28914, 29772], [2, 1478, 2687, 3390, 5775, 9363, 11797, 14077, 14107, 15472, 17981, 22945, 23345, 25567, 27257, 28380], [3, 78, 2931, 11228, 11675, 12685, 16563, 19251], [4, 2332, 3229, 6177, 6648, 6778, 7434, 8911, 12657, 17119, 18291, 19385, 19528, 20802, 24362, 24698, 25485, 26354, 26452, 27535, 28029, 30566, 31274, 31352], [5]] : List (List ℕ)).getD i []

/-- search configuration of the conjugate `P⁻¹ · tauK 5 · P`: no forced levels, no profile pruning -/
@[expose] def r5cfg : Cfg 31671 6 (List PA) := Fi23Tab.fast.cfgF 3 0 [] (fun _ => none) r5cs r5cs

theorem r5_valid : chkValid r5cs = true ∧ chkValid r5P = true := by decide +kernel

@[expose] def r5ConjB : Bool := (List.range 6).all fun j =>
  Fi23Tab.fast.path.ev r5cs j == Fi23Tab.fast.path.ev (invPath r5P ++ cs ⟨5, by decide⟩ ++ r5P) j

theorem r5_conj : r5ConjB = true := by decide +kernel

theorem r5_nprod : Nprod r5A 0 6 = Nprod (A ⟨5, by decide⟩) 0 6 := by decide +kernel

end CFSG.LeanEval.Ore.Fi23S.Asm
