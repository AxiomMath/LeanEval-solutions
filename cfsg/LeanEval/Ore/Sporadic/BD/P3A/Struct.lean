module

public import LeanEval.Ore.Sporadic.BD.P3A.PermData
public import CFSG.Certificates.Kernel.Orders.Fi22.RelsBind
public import CFSG.Sporadic.Bridge.TwoGen

/-!
# P3A: structured forms of the relator and witness words

`relSpecs` (blocks with exponents) expand to the corpus relators; `treeSpecs` (`u`-word, exponent, `v`-word,
exponent) expand to `treeWs`.  `treeQ C D t = (u-word)^e * (v-word)^e'` is the group element.
-/

public section

namespace CFSG.LeanEval.Ore.P3A

open CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen

set_option maxRecDepth 100000

/-- expansion of a block with an exponent -/
@[expose] def expandRel (s : List (Nat × Bool) × Nat) : List (Nat × Bool) :=
  (List.replicate s.2 s.1).flatten

/-- expansion of a tree -/
@[expose] def expandTree (t : List (Nat × Bool) × Nat × List (Nat × Bool) × Nat) :
    List (Nat × Bool) :=
  (List.replicate t.2.1 t.1).flatten ++ (List.replicate t.2.2.2 t.2.2.1).flatten

/-- the default tree -/
@[expose] def dTree : List (Nat × Bool) × Nat × List (Nat × Bool) × Nat := ([], 0, [], 0)

theorem rels_expand : CFSG.KD.OrdFi22.rels = relSpecs.map expandRel := by decide +kernel

theorem treeWs_expand : ∀ i : Fin 19, treeWs.getD i [] = expandTree (treeSpecs.getD i dTree) := by
  have : ∀ i < 19, treeWs.getD i [] = expandTree (treeSpecs.getD i dTree) := by decide +kernel
  exact fun i => this i i.2

theorem wordProd_append' {G : Type*} [Group G] (x : Nat → G) (w₁ w₂ : List (Nat × Bool)) :
    wordProd x (w₁ ++ w₂) = wordProd x w₁ * wordProd x w₂ := by
  simp [wordProd, List.map_append, List.prod_append]

theorem wordProd_pow_flatten {G : Type*} [Group G] (x : Nat → G) (w : List (Nat × Bool))
    (n : Nat) : wordProd x (List.replicate n w).flatten = (wordProd x w) ^ n := by
  induction n with
  | zero => simp [wordProd]
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, wordProd_append', ih, pow_succ']

/-- the group element of a tree -/
@[expose] def treeQ {G : Type*} [Group G] (C D : G)
    (t : List (Nat × Bool) × Nat × List (Nat × Bool) × Nat) : G :=
  (wordProd (img2 C D) t.1) ^ t.2.1 * (wordProd (img2 C D) t.2.2.1) ^ t.2.2.2

theorem wordProd_expandTree {G : Type*} [Group G] (C D : G)
    (t : List (Nat × Bool) × Nat × List (Nat × Bool) × Nat) :
    wordProd (img2 C D) (expandTree t) = treeQ C D t := by
  unfold expandTree treeQ
  rw [wordProd_append', wordProd_pow_flatten, wordProd_pow_flatten]

theorem wordProd_expandRel {G : Type*} [Group G] (x y : G) (s : List (Nat × Bool) × Nat) :
    wordProd (img2 x y) (expandRel s) = (wordProd (img2 x y) s.1) ^ s.2 :=
  wordProd_pow_flatten _ _ _

end CFSG.LeanEval.Ore.P3A
