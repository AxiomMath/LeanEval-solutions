module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

@[expose] def C3e_Ys (i : ℕ) : List (List PA) := match i with | 0 => [[(false, 0, 194962), (false, 1, 126717), (false, 2, 34413), (false, 3, 18826), (false, 4, 232), (false, 5, 1)], [(false, 0, 41922), (false, 1, 60012), (false, 2, 60529), (false, 3, 20938), (false, 4, 76), (false, 5, 2)], [(false, 0, 9762), (false, 1, 175620), (false, 2, 178162), (false, 3, 41844), (false, 4, 163), (false, 5, 0)], [(false, 0, 244276), (false, 1, 156106), (false, 2, 72450), (false, 3, 65163), (false, 4, 222), (false, 5, 2)], [(false, 0, 63), (false, 1, 0), (false, 2, 0), (false, 3, 0), (false, 4, 8), (false, 5, 0)], [(false, 0, 64), (false, 1, 0), (false, 2, 0), (false, 3, 0), (false, 4, 8), (false, 5, 0)], [(false, 0, 156008), (false, 1, 101897), (false, 2, 132235), (false, 3, 73125), (false, 4, 114), (false, 5, 1)], [(false, 0, 269850), (false, 1, 157353), (false, 2, 52486), (false, 3, 88831), (false, 4, 123), (false, 5, 0)]] | 1 => [[(false, 0, 0), (false, 1, 4009), (false, 2, 83049), (false, 3, 85921), (false, 4, 9), (false, 5, 2)], [(false, 0, 0), (false, 1, 70778), (false, 2, 166845), (false, 3, 29088), (false, 4, 163), (false, 5, 2)], [(false, 0, 0), (false, 1, 225930), (false, 2, 128852), (false, 3, 19921), (false, 4, 176), (false, 5, 1)], [(false, 0, 0), (false, 1, 48366), (false, 2, 62689), (false, 3, 66996), (false, 4, 198), (false, 5, 1)]] | _ => []
@[expose] def C3e_D (i : ℕ) : ℕ := match i with | 0 => 10 | 1 => 8 | _ => 0
@[expose] def C3e_Rres (i : ℕ) : List ℕ := match i with | 0 => [] | 1 => [42, 831, 5435] | _ => []
@[expose] def C3e_npat (i : ℕ) : ℕ := match i with | 0 => 1 | 1 => 2 | _ => 0
@[expose] def C3e_pat (i p : ℕ) : List ℕ := match i, p with | 0, 0 => [1, 1, 1] | 1, 0 => [0, 1, 1, 0, 0, 0] | 1, 1 => [1, 1, 0, 0, 0, 1] | _, _ => []
@[expose] def C3e_N0 (i p : ℕ) : ℕ := match i, p with | 0, 0 => 324 | 1, 0 => 2139 | 1, 1 => 261 | _, _ => 0
@[expose] def C3e_hQi (i : ℕ) : List (List ℕ) := match i with | 0 => [[], [22, 2], [22, 3]] | 1 => [[], [0, 9, 0, 9, 0], [0, 4, 11, 8, 22, 2], [21, 12, 3, 18, 0], [22, 2], [22, 3]] | _ => []

end CFSG.LeanEval.Ore.Fi24S
