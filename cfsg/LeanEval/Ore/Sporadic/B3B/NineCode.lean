module

public import LeanEval.Ore.Sporadic.B3B.Model
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.OfFn

/-!
# 9-layer: kernel-fast digit-list matrices over `F₃`

A matrix is `Dg = List (List Nat)` (8 rows of 8 digits `< 3`).  Products with a fixed right factor `H`
are computed with the rows of `H` packed into single naturals (base `BASE`): `x * H`-row is
`mrp x (packRows H)` (8 multiplications), reduced mod 3 digitwise by `unpackRow`.
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix
open Finset

abbrev Dg : Type := List (List Nat)

@[expose] def BASE : Nat := 65536

@[expose] def packRow : List Nat → Nat
  | [] => 0
  | a :: l => a + BASE * packRow l

@[expose] def unpackRow : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x => (x % BASE % 3) :: unpackRow n (x / BASE)

/-- `Σ x_l * r_l` -/
@[expose] def mrp : List Nat → List Nat → Nat
  | x :: xs, r :: rs => x * r + mrp xs rs
  | _, _ => 0

@[expose] def packRows (H : Dg) : List Nat := H.map packRow

/-- `A * H`, where `HR = packRows H` -/
@[expose] def mulD (A : Dg) (HR : List Nat) : Dg :=
  A.map fun xr => unpackRow 8 (mrp xr HR)

/-- `G * X * H`, where `HR = packRows H` -/
@[expose] def convD (G : Dg) (HR : List Nat) (X : Dg) : Dg :=
  (G.map fun gr => mrp gr (X.map fun xr => mrp xr HR)).map (unpackRow 8)

/-- the `F₃`-matrix of a digit list -/
@[expose] def toMat (X : Dg) : Mat8 := Matrix.of fun i j => (((X.getD i []).getD j 0 : ℕ) : ZMod 3)

/-- well formed: `8 × 8` digits `< 3` -/
@[expose] def WF (X : Dg) : Prop := X.length = 8 ∧ ∀ r ∈ X, r.length = 8 ∧ ∀ d ∈ r, d < 3

instance instDecWF (X : Dg) : Decidable (WF X) := by unfold WF; infer_instance

theorem packRow_ofFn {n : ℕ} (f : Fin n → ℕ) :
    packRow (List.ofFn f) = ∑ j : Fin n, f j * BASE ^ (j : ℕ) := by
  induction n with
  | zero => simp [packRow]
  | succ n ih =>
    rw [List.ofFn_succ, packRow, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

theorem mrp_ofFn {n : ℕ} (x r : Fin n → ℕ) :
    mrp (List.ofFn x) (List.ofFn r) = ∑ l : Fin n, x l * r l := by
  induction n with
  | zero => simp [mrp]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, mrp, ih, Fin.sum_univ_succ]

theorem unpackRow_packRow {n : ℕ} (f : Fin n → ℕ) (hf : ∀ j, f j < BASE) :
    unpackRow n (packRow (List.ofFn f)) = List.ofFn (fun j => f j % 3) := by
  induction n with
  | zero => simp [unpackRow]
  | succ n ih =>
    rw [List.ofFn_succ, packRow, unpackRow, List.ofFn_succ]
    have h0 : (f 0 + BASE * packRow (List.ofFn fun i : Fin n => f i.succ)) % BASE = f 0 := by
      rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt (hf 0)
    have h1 : (f 0 + BASE * packRow (List.ofFn fun i : Fin n => f i.succ)) / BASE =
        packRow (List.ofFn fun i : Fin n => f i.succ) := by
      rw [Nat.add_mul_div_left _ _ (by norm_num [BASE]), Nat.div_eq_of_lt (hf 0)]; simp
    rw [h0, h1, ih (fun i => f i.succ) (fun i => hf _)]

theorem row_comb (a : Fin 8 → ℕ) (h : Fin 8 → Fin 8 → ℕ) :
    mrp (List.ofFn a) (List.ofFn fun l => packRow (List.ofFn (h l))) =
      packRow (List.ofFn fun j => ∑ l : Fin 8, a l * h l j) := by
  rw [mrp_ofFn, packRow_ofFn]
  simp only [packRow_ofFn, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem sum_le8 (a : Fin 8 → ℕ) (M : ℕ) (h : ∀ l, a l ≤ M) : ∑ l : Fin 8, a l ≤ 8 * M := by
  calc ∑ l : Fin 8, a l ≤ ∑ _l : Fin 8, M := Finset.sum_le_sum fun l _ => h l
    _ = 8 * M := by simp

theorem WF_eq {X : Dg} (h : WF X) :
    X = List.ofFn fun i : Fin 8 => List.ofFn fun j : Fin 8 => (X.getD i []).getD j 0 := by
  apply List.ext_getElem
  · simp [h.1]
  · intro i h1 h2
    have hi : i < 8 := by simpa [h.1] using h1
    have hr := (h.2 X[i] (List.getElem_mem h1)).1
    simp only [List.getElem_ofFn]
    apply List.ext_getElem
    · simp [hr]
    · intro j hj1 hj2
      rw [List.getElem_ofFn]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
        List.getElem?_eq_getElem hj1]

theorem WF_bound {X : Dg} (h : WF X) (i j : Fin 8) : (X.getD i []).getD j 0 < 3 := by
  have hi : (i : ℕ) < X.length := by simp [h.1]
  have hr := h.2 X[(i : ℕ)] (List.getElem_mem hi)
  have hj : (j : ℕ) < (X[(i : ℕ)]).length := by simp [hr.1]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
    List.getElem?_eq_getElem hj]
  exact hr.2 _ (List.getElem_mem hj)

/-- digit list of a function -/
@[expose] def ofF (f : Fin 8 → Fin 8 → ℕ) : Dg := List.ofFn fun i => List.ofFn (f i)

theorem WF_ofF (f : Fin 8 → Fin 8 → ℕ) (hf : ∀ i j, f i j < 3) : WF (ofF f) := by
  refine ⟨by simp [ofF], fun r hr => ?_⟩
  simp only [ofF, List.mem_ofFn] at hr
  obtain ⟨i, rfl⟩ := hr
  refine ⟨by simp, fun d hd => ?_⟩
  simp only [List.mem_ofFn] at hd
  obtain ⟨j, rfl⟩ := hd
  exact hf i j

theorem ofF_getD (f : Fin 8 → Fin 8 → ℕ) (i j : Fin 8) :
    ((ofF f).getD i []).getD j 0 = f i j := by
  simp only [ofF, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.is_lt, dite_true, Option.getD_some,
    Fin.eta]

theorem toMat_ofF (f : Fin 8 → Fin 8 → ℕ) : toMat (ofF f) = Matrix.of fun i j => ((f i j : ℕ) : ZMod 3) := by
  ext i j; simp only [toMat, ofF_getD, Matrix.of_apply]

theorem WF_ofF_eq {X : Dg} (h : WF X) :
    ∃ f : Fin 8 → Fin 8 → ℕ, (∀ i j, f i j < 3) ∧ X = ofF f :=
  ⟨fun i j => (X.getD i []).getD j 0, WF_bound h, WF_eq h⟩

theorem rowStep_bound (a : Fin 8 → ℕ) (h : Fin 8 → Fin 8 → ℕ) (A M : ℕ) (ha : ∀ l, a l ≤ A)
    (hh : ∀ l j, h l j ≤ M) (j : Fin 8) : ∑ l : Fin 8, a l * h l j ≤ 8 * (A * M) :=
  sum_le8 _ _ fun l => Nat.mul_le_mul (ha l) (hh l j)

theorem mulD_ofF (f g : Fin 8 → Fin 8 → ℕ) (hf : ∀ i j, f i j < 3) (hg : ∀ i j, g i j < 3) :
    mulD (ofF f) (packRows (ofF g)) = ofF (fun i j => (∑ l : Fin 8, f i l * g l j) % 3) := by
  unfold mulD packRows ofF
  rw [List.map_ofFn, List.map_ofFn]
  refine congrArg List.ofFn (funext fun i => ?_)
  simp only [Function.comp_def]
  rw [row_comb, unpackRow_packRow]
  intro j
  have := rowStep_bound (f i) g 2 2 (fun l => by have := hf i l; omega) (fun l j => by have := hg l j; omega) j
  simp only [BASE]; omega

theorem convD_ofF (g x h : Fin 8 → Fin 8 → ℕ) (hg : ∀ i j, g i j < 3) (hx : ∀ i j, x i j < 3)
    (hh : ∀ i j, h i j < 3) :
    convD (ofF g) (packRows (ofF h)) (ofF x) =
      ofF (fun i j => (∑ k : Fin 8, g i k * ∑ l : Fin 8, x k l * h l j) % 3) := by
  unfold convD packRows ofF
  simp only [List.map_ofFn]
  refine congrArg List.ofFn (funext fun i => ?_)
  simp only [Function.comp_def]
  have e1 : (fun k : Fin 8 => mrp (List.ofFn (x k)) (List.ofFn fun l => packRow (List.ofFn (h l)))) =
      fun k => packRow (List.ofFn fun j => ∑ l : Fin 8, x k l * h l j) := by
    funext k; rw [row_comb]
  rw [e1]
  have e2 := row_comb (g i) (fun k j => ∑ l : Fin 8, x k l * h l j)
  rw [e2, unpackRow_packRow]
  intro j
  have hb : ∀ k j', ∑ l : Fin 8, x k l * h l j' ≤ 8 * (2 * 2) :=
    fun k j' => rowStep_bound (x k) h 2 2 (fun l => by have := hx k l; omega) (fun l j => by have := hh l j; omega) j'
  have := rowStep_bound (g i) (fun k j => ∑ l : Fin 8, x k l * h l j) 2 (8 * (2 * 2))
    (fun l => by have := hg i l; omega) (fun l j' => hb l j') j
  simp only [BASE]; omega

theorem mulD_sound {A H : Dg} (hA : WF A) (hH : WF H) :
    WF (mulD A (packRows H)) ∧ toMat (mulD A (packRows H)) = toMat A * toMat H := by
  obtain ⟨f, hf, rfl⟩ := WF_ofF_eq hA
  obtain ⟨g, hg, rfl⟩ := WF_ofF_eq hH
  rw [mulD_ofF f g hf hg]
  refine ⟨WF_ofF _ fun i j => Nat.mod_lt _ (by norm_num), ?_⟩
  ext i j
  simp [toMat_ofF, Matrix.mul_apply, ZMod.natCast_mod]

theorem convD_sound {G X H : Dg} (hG : WF G) (hX : WF X) (hH : WF H) :
    WF (convD G (packRows H) X) ∧
      toMat (convD G (packRows H) X) = toMat G * toMat X * toMat H := by
  obtain ⟨g, hg, rfl⟩ := WF_ofF_eq hG
  obtain ⟨x, hx, rfl⟩ := WF_ofF_eq hX
  obtain ⟨h, hh, rfl⟩ := WF_ofF_eq hH
  rw [convD_ofF g x h hg hx hh]
  refine ⟨WF_ofF _ fun i j => Nat.mod_lt _ (by norm_num), ?_⟩
  ext i j
  simp [toMat_ofF, Matrix.mul_apply, ZMod.natCast_mod, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

end CFSG.LeanEval.Ore.B3B
