module

public import LeanEval.Ore.Sporadic.Fi24Big.BulkRow

/-!
# Fi24' bulk evaluation, (a)(3), part 1: what `condK` says for the identity prefix

For the node `[(false, i, k)]` of the level-`i` tree and `cg = cg2 = cs`: with `F = ev cs`, `z = tev i k i`,
every exponent `e < ord` and `j < i` give `lab (F^e i) j = lab (F^e z) j` and `lab (F^e j) i = lab (F^e j) z`
(the relabelled label `labC`).
-/

public section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi24 CFSG.Sporadic.Th

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem loopE_spec {n m : ℕ} {X : Type} (c : Cfg n m X) (i : ℕ) (ys : List ℕ) :
    ∀ (o : ℕ) (gk hk : List ℕ), c.loopE i ys o gk hk = true → ∀ e < o,
      c.chk i ys (gk.map fun p => (c.E.dg c.cg)^[e] p) (hk.map fun p => (c.E.dg c.cg2)^[e] p) = true := by
  intro o
  induction o with
  | zero => intro gk hk _ e he; omega
  | succ o ih =>
    intro gk hk h e he
    unfold Cfg.loopE at h
    simp only [Bool.and_eq_true] at h
    cases e with
    | zero => simpa using h.1
    | succ e =>
      have := ih _ _ h.2 e (by omega)
      simpa [List.map_map, Function.comp_def, Function.iterate_succ] using this

theorem chk_spec {n m : ℕ} {X : Type} (c : Cfg n m X) (i : ℕ) (ys gk hk : List ℕ)
    (h : c.chk i ys gk hk = true) : ∀ k ≤ i,
      c.lab (gk.getD i 0) k = c.lab (hk.getD i 0) (ys.getD k 0) ∧
      c.lab (gk.getD k 0) i = c.lab (hk.getD k 0) (ys.getD i 0) := by
  intro k hk'
  unfold Cfg.chk at h
  have := List.all_eq_true.1 h k (List.mem_range.2 (by omega))
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact this

theorem getD_range_map (f : ℕ → ℕ) {i j : ℕ} (hj : j < i + 1) :
    ((List.range (i + 1)).map f).getD j 0 = f j := by
  simp [List.getD_eq_getElem?_getD, hj]

end CFSG.LeanEval.Ore.Fi24S
