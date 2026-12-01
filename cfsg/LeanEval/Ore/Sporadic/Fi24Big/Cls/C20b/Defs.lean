module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- class `20b`: order 20; g'^0 = t has Fix(t) = F (0 points) -/
@[expose] def C20b_cs : List PA := [(false, 0, 131183), (false, 1, 243023), (false, 2, 152513), (false, 3, 17520), (false, 4, 216), (false, 5, 1)]
@[expose] def C20b_frc : ℕ → Option (ℕ × ℕ) := fun i => if i = 1 then some (18, 0) else if i = 2 then some (10, 0) else if i = 3 then some (8, 0) else none
@[expose] def C20b_A : ℕ → List ℕ := fun i => if i = 0 then [0, 1014, 1064, 2090, 2, 8732, 9249, 11484, 15968, 25136, 30269, 32192, 33316, 39247, 40123, 47353, 52705, 54407, 60162, 77932, 78811, 79079, 79323, 83169, 89238, 90653, 104064, 109631, 118266, 129432, 130015, 130991, 139008, 140667, 144350, 155466, 158482, 163130, 163637, 169306, 169458, 172392, 184868, 186679, 195867, 196352, 196959, 199004, 200809, 206759, 216809, 3, 222004, 222976, 223490, 227155, 231213, 238029, 238700, 243388, 247666, 247996, 249077, 262517, 267604, 270503, 271284, 271472, 271997, 273371, 276879, 277046, 286149, 288901, 289022, 289550, 291133, 291821, 303017, 1] else if i = 1 then [1] else if i = 2 then [2] else if i = 3 then [3] else if i = 4 then [4] else if i = 5 then [5] else []

@[expose] noncomputable def C20b_cfg : Cfg 306936 6 (List PA) := cfgC 20 1 [] C20b_frc C20b_cs

end CFSG.LeanEval.Ore.Fi24S
