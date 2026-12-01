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

@[expose] def r48cs : List PA := [(false, 0, 0), (false, 1, 0), (false, 2, 0), (false, 3, 0), (false, 4, 988), (false, 5, 2)]

@[expose] def r48P : List PA := [(false, 0, 4988), (false, 1, 3504), (false, 2, 24143), (false, 3, 39), (false, 4, 126), (false, 5, 0)]

@[expose] def r48A : ℕ → List ℕ := fun i => ([[0, 1, 2, 3, 471, 998, 1845, 2092, 2687, 2927, 3016, 3227, 3806, 4021, 5048, 5119, 5143, 5291, 5840, 5881, 6011, 6455, 6549, 6663, 6691, 6908, 6917, 7527, 7758, 8107, 8231, 8913, 9011, 9814, 10068, 10174, 10371, 10467, 10566, 10574, 10658, 10847, 10892, 11254, 11520, 11703, 11844, 12086, 12355, 12580, 13215, 13760, 13929, 14231, 14253, 14707, 14889, 15086, 15129, 15276, 15492, 15708, 15940, 15983, 15986, 16012, 16302, 16535, 16599, 16755, 17146, 18056, 18095, 18105, 18601, 18623, 18767, 19007, 19040, 19269, 19321, 19336, 19533, 19870, 19990, 20649, 21040, 21171, 21369, 21454, 21662, 21786, 21817, 21927, 22182, 22289, 22613, 22728, 22795, 23091, 23123, 23131, 23155, 23345, 23375, 23661, 23846, 23884, 23940, 24325, 24458, 24667, 24732, 25584, 26027, 26098, 26268, 26545, 26728, 27251, 27257, 28512, 28955, 29407, 29497, 29498, 29655, 29818, 30130, 30817, 30892, 31003, 31008, 31045, 31469], [1, 471, 998, 3016, 5048, 5840, 6455, 6917, 7527, 7758, 10174, 10371, 10566, 10574, 10847, 11254, 13215, 14889, 15708, 15940, 16302, 18095, 19040, 19269, 21171, 22182, 23123, 23131, 23884, 24458, 25584, 26098, 29407, 30130, 30817, 30892], [2, 2687, 3806, 5119, 5143, 5291, 6011, 6691, 6908, 8107, 8913, 9814, 10467, 10658, 11520, 11703, 11844, 12086, 12355, 13760, 13929, 14231, 14253, 14707, 15086, 15492, 15983, 15986, 16012, 16535, 16599, 16755, 17146, 18056, 18105, 18601, 18623, 18767, 19007, 19321, 19336, 19533, 19870, 21040, 21369, 21662, 21817, 21927, 22289, 22613, 22795, 23091, 23155, 23345, 23375, 23661, 23846, 23940, 24325, 24667, 24732, 26027, 26268, 26545, 27257, 28955, 29497, 29818, 31003, 31008, 31045, 31469], [3, 6663, 8231, 9011, 20649, 21454], [4, 2052, 4064, 10245, 12919, 13397, 14285, 17613, 19062, 20885, 24686, 25164, 27008, 28164, 29081, 30209, 30639, 30670], [5]] : List (List ℕ)).getD i []

/-- search configuration of the conjugate `P⁻¹ · tauK 48 · P`: no forced levels, no profile pruning -/
@[expose] def r48cfg : Cfg 31671 6 (List PA) := Fi23Tab.fast.cfgF 3 0 [] (fun _ => none) r48cs r48cs

theorem r48_valid : chkValid r48cs = true ∧ chkValid r48P = true := by decide +kernel

@[expose] def r48ConjB : Bool := (List.range 6).all fun j =>
  Fi23Tab.fast.path.ev r48cs j == Fi23Tab.fast.path.ev (invPath r48P ++ cs ⟨48, by decide⟩ ++ r48P) j

theorem r48_conj : r48ConjB = true := by decide +kernel

theorem r48_nprod : Nprod r48A 0 6 = Nprod (A ⟨48, by decide⟩) 0 6 := by decide +kernel

end CFSG.LeanEval.Ore.Fi23S.Asm
