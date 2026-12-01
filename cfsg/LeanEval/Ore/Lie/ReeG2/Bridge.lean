module

public import LeanEval.Ore.Lie.ReeG2.Eval
public import CFSG.LieType.Ree.SmallReeCollection
public import CFSG.LieType.Ree.SmallReeFixedCoordinates
public import CFSG.LieType.Ree.SmallReeTorusAction

/-!
# Word model for the `G₂` root module

Words in the generators `Letter` (Weyl elements and root elements) evaluated in the units of the
endomorphism ring of the `G₂` root module (`wordU`), with inversion (`invW`), and the decidable
check `wordCheck` reducing word equalities in characteristic `3` to computation (`wordU_eq`).
Also records the pinned data of the small Ree roots.
-/

public section
namespace CFSG.LeanEval.Ore.ReeEval

open CFSG.Blueprint.Chevalley CFSG.LieType.Ree

theorem fin2_cases (j : Fin (Tag.rank T2)) : j = I0 ∨ j = I1 := by
  have : (j : ℕ) < 2 := j.2
  rcases j with ⟨j, hj⟩
  interval_cases j
  · left; rfl
  · right; rfl

theorem not_single (α : Fin (Tag.rank T2) → ℤ) (h0 : α I0 ≠ 0) (h1 : α I1 ≠ 0) :
    (¬ ∃ j, α = Pi.single j 1) ∧ (¬ ∃ j, α = -Pi.single j 1) := by
  constructor
  · rintro ⟨j, h⟩
    rcases fin2_cases j with rfl | rfl
    · apply h1; have := congrFun h I1; simpa [Pi.single_apply, I0, I1] using this
    · apply h0; have := congrFun h I0; simpa [Pi.single_apply, I0, I1] using this
  · rintro ⟨j, h⟩
    rcases fin2_cases j with rfl | rfl
    · apply h1; have := congrFun h I1; simpa [Pi.single_apply, I0, I1] using this
    · apply h0; have := congrFun h I0; simpa [Pi.single_apply, I0, I1] using this

theorem pinnedData_root2 : pinnedData Tag.G2 (smallReeRoot 2) = (I1, [0], 1) := by
  obtain ⟨h1, h2⟩ := not_single (smallReeRoot 2) (by decide +kernel) (by decide +kernel)
  unfold pinnedData
  rw [dif_neg h1, dif_neg h2]
  decide +kernel

theorem pinnedData_root3 : pinnedData Tag.G2 (smallReeRoot 3) = (I1, [0, 1], 1) := by
  obtain ⟨h1, h2⟩ := not_single (smallReeRoot 3) (by decide +kernel) (by decide +kernel)
  unfold pinnedData
  rw [dif_neg h1, dif_neg h2]
  decide +kernel

theorem pinnedData_root4 : pinnedData Tag.G2 (smallReeRoot 4) = (I0, [1], 1) := by
  obtain ⟨h1, h2⟩ := not_single (smallReeRoot 4) (by decide +kernel) (by decide +kernel)
  unfold pinnedData
  rw [dif_neg h1, dif_neg h2]
  decide +kernel

theorem pinnedData_root5 : pinnedData Tag.G2 (smallReeRoot 5) = (I0, [1, 0], 1) := by
  obtain ⟨h1, h2⟩ := not_single (smallReeRoot 5) (by decide +kernel) (by decide +kernel)
  unfold pinnedData
  rw [dif_neg h1, dif_neg h2]
  decide +kernel

variable (R : Type) [CommRing R]

@[expose] noncomputable def letterU : Letter → (Module.End R (RootModule T2 R))ˣ
  | .n i => weylElt T2 R i 1
  | .x i pos => xUnit T2 R i ((sgn pos : ℤ) : R)

@[expose] noncomputable def wordU (w : List Letter) : (Module.End R (RootModule T2 R))ˣ :=
  (w.map (letterU R)).prod

theorem wordU_nil : wordU R [] = 1 := rfl

theorem wordU_cons (l : Letter) (w : List Letter) : wordU R (l :: w) = letterU R l * wordU R w := by
  simp [wordU]

theorem wordU_append (w₁ w₂ : List Letter) : wordU R (w₁ ++ w₂) = wordU R w₁ * wordU R w₂ := by
  simp [wordU]

theorem coe_letterU (l : Letter) : ((letterU R l : (Module.End R (RootModule T2 R))ˣ) :
    Module.End R (RootModule T2 R)) = letterOp R l := by
  cases l <;> rfl

theorem coe_wordU (w : List Letter) : ((wordU R w : (Module.End R (RootModule T2 R))ˣ) :
    Module.End R (RootModule T2 R)) = (w.map (letterOp R)).prod := by
  induction w with
  | nil => rfl
  | cons l w ih => rw [wordU_cons, Units.val_mul, coe_letterU, ih]; rfl

theorem wordU_eq (h3 : (3 : R) = 0) {w₁ w₂ : List Letter} (h : wordCheck w₁ w₂ = true) :
    wordU R w₁ = wordU R w₂ :=
  Units.ext (by rw [coe_wordU, coe_wordU]; exact eq_of_wordCheck R h3 h)

theorem n_inv (h3 : (3 : R) = 0) (i : Fin (Tag.rank T2)) :
    (weylElt T2 R i 1)⁻¹ = wordU R [.n i, .n i, .n i] := by
  have h : wordU R [.n i, .n i, .n i, .n i] = wordU R [] := by
    apply wordU_eq R h3
    rcases fin2_cases i with rfl | rfl <;> decide +kernel
  refine inv_eq_of_mul_eq_one_right ?_
  rw [wordU_nil] at h
  rw [← h]
  simp [wordU, letterU]

/-- Formal inverse of a word. -/
@[expose] def invL : Letter → List Letter
  | .n i => [.n i, .n i, .n i]
  | .x i pos => [.x i (!pos)]

@[expose] def invW (w : List Letter) : List Letter := (w.reverse).flatMap invL

theorem sgn_not (pos : Bool) : sgn (!pos) = - sgn pos := by cases pos <;> simp [sgn]

theorem wordU_invL (h3 : (3 : R) = 0) (l : Letter) : wordU R (invL l) = (letterU R l)⁻¹ := by
  cases l with
  | n i => exact (n_inv R h3 i).symm
  | x i pos =>
    simp only [invL, wordU, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      letterU, sgn_not]
    refine (inv_eq_of_mul_eq_one_right ?_).symm
    rw [← xUnit_add]
    push_cast
    rw [add_neg_cancel, xUnit_zero]

theorem wordU_invW (h3 : (3 : R) = 0) (w : List Letter) : wordU R (invW w) = (wordU R w)⁻¹ := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [invW, List.reverse_cons, List.flatMap_append, ← invW, wordU_append, ih, wordU_cons,
      mul_inv_rev]
    congr 1
    simpa using wordU_invL R h3 l

@[expose] def Xw : Fin 6 → Bool → List Letter
  | 0, s => [.x I1 s]
  | 1, s => [.x I0 s]
  | 2, s => [.n I0, .x I1 s] ++ invL (.n I0)
  | 3, s => [.n I1, .n I0, .x I1 s] ++ invW [.n I1, .n I0]
  | 4, s => [.n I1, .x I0 s] ++ invL (.n I1)
  | 5, s => [.n I0, .n I1, .x I0 s] ++ invW [.n I0, .n I1]

theorem idx0 : Tag.idx T2 0 = I0 := rfl
theorem idx1 : Tag.idx T2 1 = I1 := rfl

theorem smallReeRoot_0 : smallReeRoot 0 = Pi.single I1 1 := by
  funext j
  rcases fin2_cases j with rfl | rfl <;> simp [smallReeRoot, I0, I1, Pi.single_apply] <;> rfl
theorem smallReeRoot_1 : smallReeRoot 1 = Pi.single I0 1 := by
  funext j
  rcases fin2_cases j with rfl | rfl <;> simp [smallReeRoot, I0, I1, Pi.single_apply] <;> rfl

theorem smallReeX_eq (h3 : (3 : R) = 0) (k : Fin 6) (c : R) (s : Bool) (hc : c = ((sgn s : ℤ) : R)) :
    smallReeX R k c = wordU R (Xw k s) := by
  subst hc
  fin_cases k
  · show pinnedX T2 R (smallReeRoot 0) _ = _
    rw [smallReeRoot_0, pinnedX_single]; simp [Xw, wordU, letterU]
  · show pinnedX T2 R (smallReeRoot 1) _ = _
    rw [smallReeRoot_1, pinnedX_single]; simp [Xw, wordU, letterU]
  · show pinnedX T2 R (smallReeRoot 2) _ = _
    simp only [pinnedX, pinnedWeyl, pinnedData_root2]
    simp only [Xw, wordU_append]
    rw [wordU_invL R h3]
    simp [wordU, letterU, idx0, idx1, mul_assoc]
  · show pinnedX T2 R (smallReeRoot 3) _ = _
    simp only [pinnedX, pinnedWeyl, pinnedData_root3]
    simp only [Xw, wordU_append]
    rw [wordU_invW R h3]
    simp [wordU, letterU, idx0, idx1, mul_assoc]
  · show pinnedX T2 R (smallReeRoot 4) _ = _
    simp only [pinnedX, pinnedWeyl, pinnedData_root4]
    simp only [Xw, wordU_append]
    rw [wordU_invL R h3]
    simp [wordU, letterU, idx0, idx1, mul_assoc]
  · show pinnedX T2 R (smallReeRoot 5) _ = _
    simp only [pinnedX, pinnedWeyl, pinnedData_root5]
    simp only [Xw, wordU_append]
    rw [wordU_invW R h3]
    simp [wordU, letterU, idx0, idx1, mul_assoc]

@[expose] def sm (x : ℤ) : ℤ := (x + 1) % 3 - 1

theorem sm_cases (x : ℤ) : sm x = 0 ∨ sm x = 1 ∨ sm x = -1 := by
  unfold sm; omega

theorem sm_cast (h3 : (3 : R) = 0) (x : ℤ) : ((sm x : ℤ) : R) = (x : R) := by
  have : sm x = x - 3 * ((x + 1) / 3) := by unfold sm; omega
  rw [this]; push_cast; simp [h3]

@[expose] def Xz (k : Fin 6) (e : ℤ) : List Letter := if e = 0 then [] else Xw k (decide (0 < e))

theorem smallReeX_int (h3 : (3 : R) = 0) (k : Fin 6) (e : ℤ) (he : e = 0 ∨ e = 1 ∨ e = -1) :
    smallReeX R k (e : R) = wordU R (Xz k e) := by
  rcases he with rfl | rfl | rfl
  · simp [Xz, smallReeX_zero, wordU_nil]
  · rw [Xz, if_neg (by norm_num)]
    exact smallReeX_eq R h3 k _ true (by simp [sgn])
  · rw [Xz, if_neg (by norm_num)]
    exact smallReeX_eq R h3 k _ false (by simp [sgn])

@[expose] def Pz (e₀ e₁ e₂ e₃ e₄ e₅ : ℤ) : List Letter :=
  Xz 0 e₀ ++ Xz 1 e₁ ++ Xz 2 e₂ ++ Xz 3 e₃ ++ Xz 4 e₄ ++ Xz 5 e₅

theorem smallReeP_int (h3 : (3 : R) = 0) (e₀ e₁ e₂ e₃ e₄ e₅ : ℤ)
    (h₀ : e₀ = 0 ∨ e₀ = 1 ∨ e₀ = -1) (h₁ : e₁ = 0 ∨ e₁ = 1 ∨ e₁ = -1)
    (h₂ : e₂ = 0 ∨ e₂ = 1 ∨ e₂ = -1) (h₃ : e₃ = 0 ∨ e₃ = 1 ∨ e₃ = -1)
    (h₄ : e₄ = 0 ∨ e₄ = 1 ∨ e₄ = -1) (h₅ : e₅ = 0 ∨ e₅ = 1 ∨ e₅ = -1) :
    smallReeP R (e₀ : R) e₁ e₂ e₃ e₄ e₅ = wordU R (Pz e₀ e₁ e₂ e₃ e₄ e₅) := by
  unfold smallReeP Pz
  simp only [wordU_append]
  rw [smallReeX_int R h3 0 _ h₀, smallReeX_int R h3 1 _ h₁, smallReeX_int R h3 2 _ h₂,
    smallReeX_int R h3 3 _ h₃, smallReeX_int R h3 4 _ h₄, smallReeX_int R h3 5 _ h₅]

/-- The word of the coordinate element `smallReeCoord a K t b c` with `t b c ∈ {0, ±1}`. -/
@[expose] def cw (t b c : ℤ) : List Letter :=
  Pz (sm t) (sm t) (sm b) (sm c) (sm (b - t ^ 4)) (sm (c - t ^ 5))

theorem sigma_int (a : ℕ) (h3 : (3 : R) = 0) (e : ℤ) (he : e = 0 ∨ e = 1 ∨ e = -1) :
    smallReeSigma a (e : R) = (e : R) := by
  unfold smallReeSigma
  rcases he with rfl | rfl | rfl
  · simp
  · simp
  · simp only [Int.cast_neg, Int.cast_one]
    exact Odd.neg_one_pow (by
      have : Odd (3 ^ a) := Odd.pow (by decide)
      exact Odd.mul (by decide) this)

theorem smallReeCoord_int (a : ℕ) (h3 : (3 : R) = 0) (t b c : ℤ) (ht : t = 0 ∨ t = 1 ∨ t = -1)
    (hb : b = 0 ∨ b = 1 ∨ b = -1) (hc : c = 0 ∨ c = 1 ∨ c = -1) :
    smallReeCoord a R (t : R) (b : R) (c : R) = wordU R (cw t b c) := by
  rw [smallReeCoord_eq_smallReeP, sigma_int R a h3 t ht, sigma_int R a h3 b hb,
    sigma_int R a h3 c hc]
  have e4 : (b : R) - (t : R) ^ 3 * t = ((sm (b - t ^ 4) : ℤ) : R) := by
    rw [sm_cast R h3]; push_cast; ring
  have e5 : (c : R) - (t : R) ^ 3 * (t : R) ^ 2 = ((sm (c - t ^ 5) : ℤ) : R) := by
    rw [sm_cast R h3]; push_cast; ring
  rw [e4, e5, ← sm_cast R h3 t, ← sm_cast R h3 b, ← sm_cast R h3 c]
  exact smallReeP_int R h3 _ _ _ _ _ _ (sm_cases _) (sm_cases _) (sm_cases _) (sm_cases _)
    (sm_cases _) (sm_cases _)

/-- The longest Weyl element `(n₀ n₁)³`. -/
@[expose] def Wd : List Letter := [.n I0, .n I1, .n I0, .n I1, .n I0, .n I1]

/-- The involution `T(-1)` as a word: `n₀⁶ n₁⁶`. -/
@[expose] def iw : List Letter := List.replicate 6 (.n I0) ++ List.replicate 6 (.n I1)

theorem torusElt_neg_one (h3 : (3 : R) = 0) (i : Fin (Tag.rank T2)) :
    torusElt T2 R i (-1) = wordU R (List.replicate 6 (.n i)) := by
  have e : List.replicate 6 (Letter.n i) = [.n i, .n i, .n i] ++ [.n i, .n i, .n i] := rfl
  rw [e, wordU_append, ← n_inv R h3, torusElt, ← weylElt_inv i 1]

theorem smallReeTorusElt_neg_one (a : ℕ) (h3 : (3 : R) = 0) :
    smallReeTorusElt a R (-1) = wordU R iw := by
  have hodd : Odd (3 ^ a) := Odd.pow (by decide)
  unfold smallReeTorusElt iw
  rw [Odd.neg_one_pow hodd, wordU_append]
  exact congrArg₂ _ (torusElt_neg_one R h3 _) (torusElt_neg_one R h3 _)

end CFSG.LeanEval.Ore.ReeEval
