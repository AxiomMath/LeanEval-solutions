module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.AbsIrrSpanTop
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.OrbitsIsoLeCard
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.CaseAStructure
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.IndexCenterLe
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.IsoTypesCentralElemAb


/-!
# Absolutely irreducible subgroups: case A (elementary abelian image) — nodes 1–5

`BLUEPRINT-AbsIrr.md` §0, §1 and §4 nodes 1–5.  All statements are proved; the
assembly `caseA_orbits` is in `AbsIrr/Assembly.lean`.

* node 1 `absIrr_span_top` (R0, Burnside);
* node 2 `orbits_iso_le_card` (A4: `≤ |Γ|` classes of abs. irreducible copies of `Γ`; includes
  the descent N2 and `#simple F̄[Γ]-modules ≤ k(Γ) ≤ |Γ|`);
* node 3 `caseA_structure` (A1/R1: centre, quotient);
* node 4 `index_center_le` (A2: `|H : Z(H)| ≤ n²`);
* node 5 `isoTypes_centralElemAb` (A3: few isomorphism types).

Literature: Burnside/Jacobson density; Schur's lemma; Isaacs, *Character Theory of Finite Groups*,
Thm 2.30 (`|H : Z(H)| ≤ n²`); Aschbacher (1984) class `C6`, Kleidman-Liebeck §4.6.
-/

@[expose] public section
