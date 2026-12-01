module

public import LeanEval.Ore.Lie.OmMinus2.Basic

/-!
# Transvections of `O⁻_{2m+2}(2)` and words in them
-/

public section

namespace CFSG.LeanEval.Ore.OmM2

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

open Matrix TauCeti QuadraticMap
open scoped commutatorElement

/-- The polar form of `Q2`. -/
@[expose] def pol (m : ℕ) (x y : V m) : ZMod 2 := Q2 m (x + y) - Q2 m x - Q2 m y

theorem pol_comm {m : ℕ} (x y : V m) : pol m x y = pol m y x := by
  unfold pol; rw [add_comm x y]; ring

theorem pol_orth {m : ℕ} (g : Orth m) (x y : V m) : pol m (g.1 x) (g.1 y) = pol m x y := by
  unfold pol
  rw [← map_add, Q2_orth, Q2_orth, Q2_orth]

/-- `qs2 m u` is invertible when it equals `1`. -/
@[expose] noncomputable def invQ {m : ℕ} {u : V m} (hu : Q2 m u = 1) : Invertible (qs2 m u) where
  invOf := 1
  invOf_mul_self := by rw [qs2_apply, hu, mul_one]
  mul_invOf_self := by rw [qs2_apply, hu, mul_one]

/-- The transvection in a nonsingular vector `u` (`Q2 u = 1`); the identity otherwise. -/
@[expose] noncomputable def trv (m : ℕ) (u : V m) : Orth m :=
  if h : Q2 m u = 1 then
    letI := invQ h
    reflectionOrthogonal (qs2 m) u
  else 1

theorem trv_eq {m : ℕ} {u : V m} (hu : Q2 m u = 1) :
    trv m u = (letI := invQ hu; reflectionOrthogonal (qs2 m) u) := by
  unfold trv; rw [dif_pos hu]

theorem trv_apply {m : ℕ} {u : V m} (hu : Q2 m u = 1) (x : V m) :
    (trv m u).1 x = x + pol m x u • u := by
  rw [trv_eq hu]
  letI := invQ hu
  have h1 : ⅟(qs2 m u) = 1 := rfl
  rw [TauCeti.QuadraticMap.coe_reflectionOrthogonal, TauCeti.QuadraticMap.reflection_apply, h1,
    one_mul]
  have h2 : QuadraticMap.polar (⇑(qs2 m)) u x = pol m x u := by
    simp only [QuadraticMap.polar, qs2_apply, pol]
    rw [add_comm u x]; ring
  rw [h2, sub_eq_add_neg, ← neg_smul]
  have : ∀ c : ZMod 2, -c = c := by decide
  rw [this]

theorem trv_mul_self {m : ℕ} {u : V m} (hu : Q2 m u = 1) : trv m u * trv m u = 1 := by
  rw [trv_eq hu]
  letI := invQ hu
  exact TauCeti.QuadraticMap.reflectionOrthogonal_mul_self (qs2 m) u

theorem trv_inv {m : ℕ} {u : V m} (hu : Q2 m u = 1) : (trv m u)⁻¹ = trv m u :=
  inv_eq_of_mul_eq_one_right (trv_mul_self hu)

/-- Action of a word of transvections on a vector. -/
@[expose] def wordVec {m : ℕ} (w : List (V m)) (x : V m) : V m :=
  w.foldr (fun u x => x + pol m x u • u) x

theorem prod_word_apply {m : ℕ} (w : List (V m)) (hw : ∀ u ∈ w, Q2 m u = 1) (x : V m) :
    ((w.map (trv m)).prod).1 x = wordVec w x := by
  induction w with
  | nil => rfl
  | cons u w ih =>
    rw [List.map_cons, List.prod_cons]
    show (trv m u).1 (((w.map (trv m)).prod).1 x) = _
    rw [ih (fun v hv => hw v (by simp [hv])), trv_apply (hw u (by simp))]
    rfl

theorem prod_word_inv {m : ℕ} (w : List (V m)) (hw : ∀ u ∈ w, Q2 m u = 1) :
    ((w.map (trv m)).prod)⁻¹ = (w.reverse.map (trv m)).prod := by
  induction w with
  | nil => simp
  | cons u w ih =>
    rw [List.map_cons, List.prod_cons, _root_.mul_inv_rev, ih (fun v hv => hw v (by simp [hv])),
      trv_inv (hw u (by simp)), List.reverse_cons, List.map_append, List.prod_append]
    simp

end CFSG.LeanEval.Ore.OmM2
