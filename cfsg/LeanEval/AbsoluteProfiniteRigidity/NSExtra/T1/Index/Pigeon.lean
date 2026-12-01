module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Defs
public import Mathlib.Combinatorics.Pigeonhole

/-!
# T1: the pigeonhole step (NS12 Prop. 4.5, `D = 1`)

In a finite group `G` of order at most `n`, any sequence of `n` elements contains a nonempty
consecutive block whose product (in the order `c_k ⋯ c₁ c₀`) is trivial.

Blueprint node: T1 (`BLUEPRINT.md`, section "NS and the T1 overlay"), node `Index`.

Reference: N. Nikolov, D. Segal, *Generators and commutators in finite groups; abstract quotients of compact groups*, Invent. Math. 190 (2012), §4.1 (arXiv:1102.3037), proof of Prop. 4.5.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

variable {G ι : Type*} [Group G]

/-- Prefix products `c_{k-1} ⋯ c₀`. -/
def prefixProd (f : ι → G) (l : List ι) (k : ℕ) : G := ((l.take k).map f).reverse.prod

/-- Prefix products of a list: the product over a block `l[i, i+d)` times the prefix product up to `i`. -/
theorem prefixProd_add (f : ι → G) (l : List ι) (i d : ℕ) :
    prefixProd f l (i + d) = (((l.drop i).take d).map f).reverse.prod * prefixProd f l i := by
  simp [prefixProd, List.take_add, List.reverse_append]

/-- Equal prefix products at `i < j` give a nonempty consecutive block with trivial product. -/
theorem exists_run_of_lt (f : ι → G) (l : List ι) {i j : ℕ} (hij : i < j) (hj : j ≤ l.length)
    (hq : prefixProd f l i = prefixProd f l j) :
    ∃ (l₁ : List ι) (c : ι) (m l₂ : List ι), l = l₁ ++ c :: m ++ l₂ ∧
      ((c :: m).map f).reverse.prod = 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
  have hd : 0 < d := by omega
  have h1 := prefixProd_add f l i d
  rw [← hq] at h1
  have h2 : (((l.drop i).take d).map f).reverse.prod = 1 := by
    simpa using h1.symm
  have hlen : ((l.drop i).take d).length = d := by simp; omega
  have hl : l = l.take i ++ (l.drop i).take d ++ l.drop (i + d) := by
    conv_lhs => rw [← List.take_append_drop (i + d) l, List.take_add]
  generalize hrun : (l.drop i).take d = run at hlen hl h2
  cases run with
  | nil => simp at hlen; omega
  | cons c m => exact ⟨l.take i, c, m, l.drop (i + d), hl, h2⟩

/-- **Pigeonhole.** A sequence of `n ≥ |G|` elements of `G` has a nonempty consecutive block with
product `c_k ⋯ c₀ = 1`. -/
theorem exists_run [Finite G] {n : ℕ} (hG : Nat.card G ≤ n) (f : ι → G) (l : List ι)
    (hl : n ≤ l.length) :
    ∃ (l₁ : List ι) (c : ι) (m l₂ : List ι), l = l₁ ++ c :: m ++ l₂ ∧
      ((c :: m).map f).reverse.prod = 1 := by
  haveI := Fintype.ofFinite G
  have hcard : Fintype.card G < Fintype.card (Fin (n + 1)) := by
    simpa [Nat.card_eq_fintype_card] using Nat.lt_succ_of_le hG
  obtain ⟨i, j, hij, hq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (n + 1) => prefixProd f l k) hcard
  have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.2
  have hj : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.2
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact exists_run_of_lt f l h (hj.trans hl) hq
  · exact exists_run_of_lt f l h (hi.trans hl) hq.symm

end NikolovSegal.KeyThm.T1
