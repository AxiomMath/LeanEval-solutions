module

public import CFSG.Sporadic.Bridge.TwoGen

public section

namespace CFSG.LeanEval.Ore.P3AG

@[expose] def gBw : List (ℕ × Bool) := [(1, false), (0, true), (1, true), (1, true), (1, true), (0, true), (1, false), (1, false), (1, false), (1, false), (1, false), (0, true), (1, false)]
@[expose] def gU3 : List (ℕ × Bool) := [(0, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, true), (1, false), (1, false), (0, true), (1, true), (1, true), (1, true), (0, true)]
@[expose] def gU4 : List (ℕ × Bool) := [(0, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true), (1, true), (1, true), (1, true), (0, true), (1, true), (1, true), (0, true), (1, true), (1, true), (1, true), (1, true), (0, true), (1, true), (1, true), (1, true), (1, true), (0, true), (1, true), (1, true), (1, true), (1, true), (0, true), (1, true), (0, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true), (1, true), (0, true), (1, true), (1, true), (1, true), (0, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true), (1, true), (0, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true), (1, true), (1, true), (0, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)]
@[expose] def gRB0 : List (ℕ × Bool) := [(0, true)]
@[expose] def gRB1 : List (ℕ × Bool) := [(1, true)]
@[expose] def gRB2 : List (ℕ × Bool) := [(0, true), (1, true)]
@[expose] def gRB3 : List (ℕ × Bool) := [(0, true), (1, true), (1, true)]
@[expose] def gRB4 : List (ℕ × Bool) := [(0, false), (1, false), (0, true), (1, true)]
@[expose] def gRB5 : List (ℕ × Bool) := [(0, false), (1, false), (1, false), (0, true), (1, true), (1, true)]
@[expose] def gRB6 : List (ℕ × Bool) := [(0, false), (1, false), (1, false), (1, false), (0, true), (1, true), (1, true), (1, true)]
@[expose] def gRB7 : List (ℕ × Bool) := [(0, false), (1, false), (1, false), (1, false), (1, false), (0, true), (1, true), (1, true), (1, true), (1, true)]
@[expose] def gRB8 : List (ℕ × Bool) := [(0, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, true), (1, true), (1, true), (1, true), (1, true), (1, true)]
@[expose] def gRB9 : List (ℕ × Bool) := [(0, false), (1, false), (1, false), (0, false), (1, false), (0, true), (1, true), (0, true), (1, true), (1, true)]
@[expose] def gRB10 : List (ℕ × Bool) := [(0, false), (1, true), (1, true), (0, false), (1, true), (0, true), (1, false), (0, true), (1, false), (1, false)]
@[expose] def gRB11 : List (ℕ × Bool) := [(0, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, false), (0, true), (1, true), (0, true), (1, true), (1, true), (1, true), (1, true), (1, true)]
@[expose] def gRB12 : List (ℕ × Bool) := [(0, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, false), (1, false), (0, true), (1, true), (1, true), (0, true), (1, true), (1, true), (1, true), (1, true), (1, true)]
@[expose] def gRel : List (List (ℕ × Bool) × ℕ) := [(gRB0, 2), (gRB1, 13), (gRB2, 11), (gRB3, 21), (gRB4, 3), (gRB5, 3), (gRB6, 3), (gRB7, 2), (gRB8, 3), (gRB9, 3), (gRB10, 2), (gRB11, 2), (gRB12, 2)]
@[expose] def gTU0 : List (ℕ × Bool) := [(1, false), (0, true), (1, false), (1, false), (1, false), (0, true), (1, true), (1, true)]
@[expose] def gTV0 : List (ℕ × Bool) := [(0, true), (1, true), (1, true), (0, true), (1, true), (1, true), (1, true)]
@[expose] def gTU1 : List (ℕ × Bool) := [(1, false), (0, true), (0, true), (1, false), (0, true), (1, true), (1, true), (0, true), (1, true), (1, true), (0, true), (1, false), (1, false)]
@[expose] def gTV1 : List (ℕ × Bool) := [(0, true), (1, true), (1, true), (1, true), (0, true), (0, true), (0, true), (1, true), (1, true), (1, true), (0, true), (1, true), (1, true), (1, true)]
@[expose] def gTU2 : List (ℕ × Bool) := [(1, false), (0, true), (1, false), (0, true), (1, true), (1, true), (0, true)]
@[expose] def gTV2 : List (ℕ × Bool) := [(1, true), (1, true), (1, true), (0, true), (1, true), (1, true), (0, true)]
@[expose] def gTU3 : List (ℕ × Bool) := [(1, false), (1, true), (0, true), (1, true), (1, false), (1, false), (0, true), (1, false), (0, true), (1, true), (0, true), (1, true)]
@[expose] def gTV3 : List (ℕ × Bool) := [(0, true), (1, true), (1, true), (1, true), (0, true), (0, true), (0, true), (1, true), (1, true), (1, true), (0, true), (1, true), (1, true), (1, true)]
@[expose] def gTU4 : List (ℕ × Bool) := [(1, true), (1, true), (1, true), (1, true), (0, true), (1, true), (0, true)]
@[expose] def gTV4 : List (ℕ × Bool) := [(1, true), (0, true), (1, false), (0, true), (1, true), (0, true), (1, true), (1, true), (0, true), (1, false), (1, true), (1, true), (0, true), (1, true)]
@[expose] def gTU5 : List (ℕ × Bool) := [(0, true), (1, false), (1, false), (1, false), (1, false), (0, true), (1, false), (1, false), (1, false)]
@[expose] def gTV5 : List (ℕ × Bool) := [(1, true), (1, true), (1, true), (0, true), (1, false), (0, true), (1, false), (0, true), (1, true), (1, true), (1, true), (1, true)]
@[expose] def gTU6 : List (ℕ × Bool) := [(1, true), (0, true), (1, true), (1, true), (1, true), (1, false), (0, true), (1, false), (1, false), (0, true), (1, true)]
@[expose] def gTV6 : List (ℕ × Bool) := [(0, true), (1, true), (1, true), (1, true), (0, true), (0, true), (0, true), (1, true), (1, true), (1, true), (0, true), (1, true), (1, true), (1, true)]
@[expose] def gTU7 : List (ℕ × Bool) := [(1, false), (0, true), (0, true), (1, false), (0, true), (0, true), (0, true), (1, false), (1, false), (1, false), (1, true), (1, false)]
@[expose] def gTV7 : List (ℕ × Bool) := [(1, true), (1, true), (0, true), (1, true), (1, true), (0, true), (1, true)]
@[expose] def gTU8 : List (ℕ × Bool) := [(1, true), (0, true), (1, true), (1, true), (1, true), (1, true), (1, true)]
@[expose] def gTV8 : List (ℕ × Bool) := [(1, false), (1, false), (1, true), (1, false), (0, true), (1, false)]
@[expose] def gTU9 : List (ℕ × Bool) := [(0, true), (1, false), (1, false), (0, true), (1, false), (0, true), (1, false)]
@[expose] def gTV9 : List (ℕ × Bool) := [(0, true), (1, false), (1, false), (0, true), (1, false), (1, false), (0, true), (1, false), (0, true), (1, false), (1, false)]
@[expose] def gTU10 : List (ℕ × Bool) := [(0, true), (1, false), (1, false), (1, true), (0, true), (0, true), (1, false), (1, false), (1, false), (0, true), (1, true), (1, true), (1, true)]
@[expose] def gTV10 : List (ℕ × Bool) := [(0, true), (1, true), (1, true), (0, true), (1, true), (0, true)]
@[expose] def gTU11 : List (ℕ × Bool) := [(1, true), (0, true), (1, true), (1, true), (0, true), (1, true), (0, true)]
@[expose] def gTV11 : List (ℕ × Bool) := [(1, false), (1, false), (0, true), (1, false), (0, true), (1, true), (1, true), (1, true), (0, true), (1, false), (1, false), (1, false)]
@[expose] def gTU12 : List (ℕ × Bool) := [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, true)]
@[expose] def gTV12 : List (ℕ × Bool) := [(0, true), (1, true), (1, true), (0, true), (1, false), (1, false), (0, true), (1, true), (1, true), (1, true), (0, true), (1, true), (1, true)]
@[expose] def gTU13 : List (ℕ × Bool) := [(1, true), (1, true), (1, true), (1, true), (0, true), (1, true), (1, true), (1, true), (1, false), (1, true), (0, true), (1, true), (1, false)]
@[expose] def gTV13 : List (ℕ × Bool) := [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, true), (1, true), (0, true), (1, true), (0, true), (1, false)]
@[expose] def gTU14 : List (ℕ × Bool) := [(0, true), (1, false), (1, false), (0, true), (1, false), (1, false), (1, false), (0, true), (1, false), (1, false), (1, true), (1, false), (0, true)]
@[expose] def gTV14 : List (ℕ × Bool) := [(1, true), (0, true), (1, true), (0, true), (0, true), (1, true)]
@[expose] def gTU15 : List (ℕ × Bool) := [(0, true), (1, false), (0, true), (1, true), (1, false), (1, true), (1, false), (1, false), (0, true), (1, false), (1, false)]
@[expose] def gTV15 : List (ℕ × Bool) := [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, true), (1, true), (0, true), (1, true), (0, true), (1, false)]
@[expose] def gTU16 : List (ℕ × Bool) := [(1, true), (1, true), (1, true), (1, true), (0, true), (1, false), (1, false), (1, false), (0, true), (1, true), (1, true), (1, true)]
@[expose] def gTV16 : List (ℕ × Bool) := [(1, false), (0, true), (1, true), (0, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true), (1, false), (1, false)]
@[expose] def gTU17 : List (ℕ × Bool) := [(1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, false), (0, true)]
@[expose] def gTV17 : List (ℕ × Bool) := [(1, false), (1, false), (1, false), (1, false), (0, true), (1, true)]
@[expose] def gTU18 : List (ℕ × Bool) := [(1, false), (1, false), (0, true), (1, false), (1, false), (1, false), (1, false), (0, true), (1, false)]
@[expose] def gTV18 : List (ℕ × Bool) := [(1, true), (1, true), (1, true), (1, true), (0, true), (1, true), (1, true), (0, true), (1, true), (1, true), (0, true), (1, true)]
@[expose] def dT : List (ℕ × Bool) × ℕ × List (ℕ × Bool) × ℕ := ([], 0, [], 0)
@[expose] def gTrees : List (List (ℕ × Bool) × ℕ × List (ℕ × Bool) × ℕ) := [(gTU0, 4, gTV0, 15), (gTU1, 2, gTV1, 5), (gTU2, 2, gTV2, 15), (gTU3, 1, gTV3, 5), (gTU4, 6, gTV4, 7), (gTU5, 4, gTV5, 3), (gTU6, 4, gTV6, 5), (gTU7, 12, gTV7, 15), (gTU8, 3, gTV8, 15), (gTU9, 6, gTV9, 15), (gTU10, 6, gTV10, 15), (gTU11, 6, gTV11, 7), (gTU12, 3, gTV12, 7), (gTU13, 4, gTV13, 3), (gTU14, 4, gTV14, 15), (gTU15, 6, gTV15, 3), (gTU16, 3, gTV16, 7), (gTU17, 6, gTV17, 15), (gTU18, 4, gTV18, 3)]

/-- the group element of a tree (same as `P3A.treeQ`) -/
@[expose] def treeQ' {G : Type*} [Group G] (C D : G)
    (t : List (ℕ × Bool) × ℕ × List (ℕ × Bool) × ℕ) : G :=
  (CFSG.Sporadic.Bridge.wordProd (CFSG.Sporadic.Bridge.TwoGen.img2 C D) t.1) ^ t.2.1 *
    (CFSG.Sporadic.Bridge.wordProd (CFSG.Sporadic.Bridge.TwoGen.img2 C D) t.2.2.1) ^ t.2.2.2

end CFSG.LeanEval.Ore.P3AG
