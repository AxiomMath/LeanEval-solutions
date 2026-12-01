module

public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.AbsIrr.OrbitsLePerfectCore
public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.AbsIrr.ComponentsOfPerfect
public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.AbsIrr.TensorSplit
public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.AbsIrr.TensorClassCount
public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.AbsIrr.QuasisimpleTwoDim
public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.AbsIrr.FactCountLe

/-!
# Absolutely irreducible subgroups: case B (nonabelian image) — nodes 7–12

`BLUEPRINT-AbsIrr.md` §2 and §4 nodes 7–12.  All statements are proved; the assembly
`caseB_orbits` was removed (superseded by `Abs3ViaPSL`).  (Node 13, the transport `Fin n` ↔ `ι`, is
built into `IsTensorOf`: the tensor factors live on `Fin (n i)` and the bijection
`ι ≃ ∏ Fin (n i)` is part of the data.)

* node 7 `orbits_le_perfectCore` (B1);
* node 8 `components_of_perfect` (B2, components and irreducibility of `[H,H]`);
* node 9 `tensor_split` (B3+B4, tensor decomposition over `F`);
* node 10 `tensor_class_count` (B4, classes of tensor products);
* node 11 `quasisimple_two_dim` (B5, `n = 2`, Dickson);
* node 12 `factCount_le` (arithmetic, uses N0 `QuasiPoly`).
-/

@[expose] public section
