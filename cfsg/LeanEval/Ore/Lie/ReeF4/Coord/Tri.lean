module

public import LeanEval.Ore.Lie.ReeF4.Coord.MulLaw

/-!
# Triangularity of the multiplication law `mulCoord` in a height order

`ucHt` is a height table on the 12 coordinates; `mulCoord x y k = x k + y k + f x y` where `f`
only depends on `x j, y j` with `ucHt j < ucHt k` (kernel-checked on the polynomials `mulZ`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Ree4

open CFSG.LieType.Ree CFSG.LieType.Ree.LargeReeInvolution CFSG.Blueprint.Chevalley
  CFSG.LieType.Ree.ReeTag

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

/-- Height table (a topological level of the dependency graph of `mulZ`). -/
@[expose] def htTable : List ℕ := [0, 0, 1, 1, 3, 2, 6, 2, 7, 3, 4, 5]

@[expose] def htN (v : ℕ) : ℕ := htTable.getD (v % 12) 0

/-- Height of each of the 12 coordinates. -/
@[expose] def ucHt : Fin 12 → ℕ := fun j => htN j.1

/-- Monomials of `mulZ k` other than the two linear ones `x_k`, `y_k`. -/
@[expose] def triRest (k : Fin 12) : Poly :=
  (mulZ.getD k.1 []).filter fun mo => !(mo == [k.1]) && !(mo == [k.1 + 24])

theorem tri_lin (k : Fin 12) :
    (mulZ.getD k.1 []).filter (fun mo => !(!(mo == [k.1]) && !(mo == [k.1 + 24]))) =
      [[k.1], [k.1 + 24]] := by
  revert k; decide +kernel

theorem tri_check : ∀ k : Fin 12, ∀ mo ∈ triRest k, ∀ v ∈ mo, v < 48 ∧ htN v < htN k.1 := by
  decide +kernel

theorem polyEval_filter_split {R : Type*} [CommRing R] (ξ : ℕ → R) (q : Mono → Bool) :
    ∀ p : Poly, polyEval ξ p = polyEval ξ (p.filter q) + polyEval ξ (p.filter (fun mo => !q mo))
  | [] => by simp [polyEval_nil]
  | mo :: p => by
    have ih := polyEval_filter_split ξ q p
    by_cases h : q mo = true
    · simp [List.filter_cons, h, polyEval_cons, ih, add_assoc]
    · have h' : q mo = false := by simpa using h
      simp [List.filter_cons, h', polyEval_cons, ih]
      ring

theorem monoEval_congr {R : Type*} [CommRing R] {ξ ξ' : ℕ → R} :
    ∀ {mo : Mono}, (∀ v ∈ mo, ξ v = ξ' v) → monoEval ξ mo = monoEval ξ' mo
  | [], _ => rfl
  | a :: mo, h => by
    rw [monoEval_cons, monoEval_cons, h a (by simp),
      monoEval_congr (fun v hv => h v (by simp [hv]))]

theorem polyEval_congr {R : Type*} [CommRing R] {ξ ξ' : ℕ → R} :
    ∀ {p : Poly}, (∀ mo ∈ p, ∀ v ∈ mo, ξ v = ξ' v) → polyEval ξ p = polyEval ξ' p
  | [], _ => rfl
  | mo :: p, h => by
    rw [polyEval_cons, polyEval_cons, monoEval_congr (h mo (by simp)),
      polyEval_congr (fun mo' hm => h mo' (by simp [hm]))]

theorem mulCoord_tri (m : ℕ) (k : Fin 12) :
    ∃ f : (Fin 12 → K) → (Fin 12 → K) → K,
      (∀ x x' y y' : Fin 12 → K, (∀ j, ucHt j < ucHt k → x j = x' j ∧ y j = y' j) →
        f x y = f x' y') ∧
      ∀ x y : Fin 12 → K, mulCoord m x y k = x k + y k + f x y := by
  refine ⟨fun x y => polyEval (xiOf m x y) (triRest k), ?_, ?_⟩
  · intro x x' y y' h
    refine polyEval_congr fun mo hmo v hv => ?_
    obtain ⟨hv48, hlt⟩ := tri_check k mo hmo v hv
    have hj : htN (v % 12) < htN k.1 := by simpa [htN] using hlt
    have key : ∀ j : Fin 12, j.1 = v % 12 → x j = x' j ∧ y j = y' j := fun j hj' =>
      h j (by simpa [ucHt, hj'] using hj)
    have hm12 : v % 12 < 12 := Nat.mod_lt _ (by norm_num)
    obtain ⟨hx, hy⟩ := key ⟨v % 12, hm12⟩ rfl
    unfold xiOf
    split_ifs with h1 h2 h3
    · have : (⟨v, h1⟩ : Fin 12) = ⟨v % 12, hm12⟩ := Fin.ext (by simp; omega)
      rw [this]; exact hx
    · have : (⟨v - 12, by omega⟩ : Fin 12) = ⟨v % 12, hm12⟩ := Fin.ext (by simp; omega)
      rw [this]; rw [hx]
    · have : (⟨v - 24, by omega⟩ : Fin 12) = ⟨v % 12, hm12⟩ := Fin.ext (by simp; omega)
      rw [this]; exact hy
    · have : (⟨v - 36, by omega⟩ : Fin 12) = ⟨v % 12, hm12⟩ := Fin.ext (by simp; omega)
      rw [this]; rw [hy]
  · intro x y
    unfold mulCoord
    rw [polyEval_filter_split (xiOf m x y)
      (fun mo => !(mo == [k.1]) && !(mo == [k.1 + 24])), tri_lin k]
    rw [add_comm]
    have e1 : xiOf m x y k.1 = x k := by simp [xiOf, k.2]
    have e2 : xiOf m x y (k.1 + 24) = y k := by
      have : ¬ k.1 + 24 < 24 := by omega
      have h3 : k.1 + 24 < 36 := by omega
      simp [xiOf, this, h3]
    simp only [polyEval_cons, polyEval_nil, monoEval, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, e1, e2]
    unfold triRest
    ring

end CFSG.LeanEval.Ore.Ree4
