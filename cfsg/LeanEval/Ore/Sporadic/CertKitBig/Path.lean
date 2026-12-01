module

public import LeanEval.Ore.Sporadic.CertKitBig.Defs

/-!
# CertKitBig: signed path codes — transversal products (and inverses) evaluated pointwise

A code is a list of signed letters `(s, i, k)` standing for the product of `τ_{i,k}` (`s = false`)
and `τ_{i,k}⁻¹` (`s = true`), in list order.  Digits are computed by `foldr`, i.e. by applying the pointwise
transversal evaluator `tev` from the right; composition is list append, so no permutation
product is ever formed.  `tev i k p = τ_{i,k}(p)` is supplied by the instance (for Fi23: the
Schreier-tree path through the letter tables).
-/

public section

namespace CFSG.LeanEval.Ore.CertKitBig

open Equiv

variable {n m : ℕ}

/-- A signed path letter `(inverse?, level, node)`. -/
abbrev PA : Type := Bool × ℕ × ℕ

/-- Data of the transversals: counts, the permutations and their pointwise evaluators, for both
`τ_{i,k}` and `τ_{i,k}⁻¹`. -/
structure PathData (n m : ℕ) (Gp : Subgroup (P n)) where
  cnt : ℕ → ℕ
  τ : ℕ → ℕ → P n
  tev : ℕ → ℕ → ℕ → ℕ
  tinv : ℕ → ℕ → ℕ → ℕ
  τ_mem : ∀ i < m, ∀ k < cnt i, τ i k ∈ Gp
  tev_eq : ∀ i < m, ∀ k < cnt i, ∀ p < n, tev i k p = app (τ i k) p
  tinv_eq : ∀ i < m, ∀ k < cnt i, ∀ p < n, tinv i k p = app (τ i k)⁻¹ p

variable {Gp : Subgroup (P n)}

/-- validity of a path -/
@[expose] def PathData.Valid (D : PathData n m Gp) (x : List PA) : Prop :=
  ∀ a ∈ x, a.2.1 < m ∧ a.2.2 < D.cnt a.2.1

/-- the permutation of a letter -/
@[expose] def PathData.letter (D : PathData n m Gp) (a : PA) : P n :=
  if a.1 then (D.τ a.2.1 a.2.2)⁻¹ else D.τ a.2.1 a.2.2

/-- the permutation of a path -/
@[expose] def PathData.perm (D : PathData n m Gp) (x : List PA) : P n :=
  (x.map D.letter).prod

/-- pointwise evaluation of a letter -/
@[expose] def PathData.lev (D : PathData n m Gp) (a : PA) (q : ℕ) : ℕ :=
  if a.1 then D.tinv a.2.1 a.2.2 q else D.tev a.2.1 a.2.2 q

/-- pointwise evaluation of a path -/
@[expose] def PathData.ev (D : PathData n m Gp) (x : List PA) (p : ℕ) : ℕ :=
  x.foldr (fun a q => D.lev a q) p

/-- the inverse path -/
@[expose] def invPath (x : List PA) : List PA := (x.map fun a => (!a.1, a.2)).reverse

/-- The pointwise action of a letter agrees with the permutation `D.letter a`. -/
theorem PathData.letter_eq (D : PathData n m Gp) {a : PA} (ha : a.2.1 < m ∧ a.2.2 < D.cnt a.2.1)
    {q : ℕ} (hq : q < n) : D.lev a q = app (D.letter a) q := by
  unfold PathData.lev PathData.letter
  by_cases h : a.1
  · simp only [h, if_true]; exact D.tinv_eq _ ha.1 _ ha.2 q hq
  · simp only [h, if_false]; exact D.tev_eq _ ha.1 _ ha.2 q hq

/-- The pointwise evaluator of a valid path agrees with the permutation `D.perm x`. -/
theorem PathData.ev_eq (D : PathData n m Gp) :
    ∀ x : List PA, D.Valid x → ∀ p < n, D.ev x p = app (D.perm x) p := by
  intro x
  induction x with
  | nil => intro _ p _; simp [PathData.ev, PathData.perm, app_one]
  | cons a x ih =>
    intro hv p hp
    have hva : a.2.1 < m ∧ a.2.2 < D.cnt a.2.1 := hv a (by simp)
    have hvx : D.Valid x := fun b hb => hv b (by simp [hb])
    have h1 := ih hvx p hp
    have hq : D.ev x p < n := by rw [h1]; exact app_lt _ hp
    have e : D.ev (a :: x) p = D.lev a (D.ev x p) := rfl
    rw [e, D.letter_eq hva hq, h1]
    unfold PathData.perm
    rw [List.map_cons, List.prod_cons, app_mul]

/-- Every valid letter denotes an element of `Gp`. -/
theorem PathData.letter_mem (D : PathData n m Gp) {a : PA} (ha : a.2.1 < m ∧ a.2.2 < D.cnt a.2.1) :
    D.letter a ∈ Gp := by
  unfold PathData.letter
  have := D.τ_mem _ ha.1 _ ha.2
  by_cases h : a.1
  · simp only [h, if_true]; exact Gp.inv_mem this
  · simp only [h, if_false]; exact this

/-- Every valid path denotes an element of `Gp`. -/
theorem PathData.perm_mem (D : PathData n m Gp) :
    ∀ x : List PA, D.Valid x → D.perm x ∈ Gp := by
  intro x
  induction x with
  | nil => intro _; simp [PathData.perm]
  | cons a x ih =>
    intro hv
    have hva : a.2.1 < m ∧ a.2.2 < D.cnt a.2.1 := hv a (by simp)
    have hvx : D.Valid x := fun b hb => hv b (by simp [hb])
    unfold PathData.perm
    rw [List.map_cons, List.prod_cons]
    exact Gp.mul_mem (D.letter_mem hva) (ih hvx)

/-- Flipping the sign of a letter inverts the permutation. -/
theorem PathData.letter_flip (D : PathData n m Gp) (a : PA) :
    D.letter (!a.1, a.2) = (D.letter a)⁻¹ := by
  unfold PathData.letter
  cases h : a.1 <;> simp [h]

/-- The reversed inverted path of a valid path is valid. -/
theorem PathData.valid_inv (D : PathData n m Gp) {x : List PA} (hx : D.Valid x) :
    D.Valid (invPath x) := by
  intro a ha
  unfold invPath at ha
  rw [List.mem_reverse, List.mem_map] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  exact hx b hb

/-- `invPath x` denotes the inverse of `x`. -/
theorem PathData.perm_inv (D : PathData n m Gp) :
    ∀ x : List PA, D.perm (invPath x) = (D.perm x)⁻¹ := by
  intro x
  induction x with
  | nil => simp [invPath, PathData.perm]
  | cons a x ih =>
    have : invPath (a :: x) = invPath x ++ [(!a.1, a.2)] := by simp [invPath]
    rw [this]
    unfold PathData.perm at ih ⊢
    rw [List.map_append, List.prod_append, ih]
    simp [List.prod_cons, mul_inv_rev, D.letter_flip]

/-- The path encoding. -/
@[expose] def pathEnc (D : PathData n m Gp) : Enc n (List PA) where
  dg x p := D.ev x p
  mc x y := x ++ y
  idC := []
  PR x σ := D.Valid x ∧ σ = D.perm x
  dg_pr := by
    rintro x σ ⟨hv, rfl⟩ k hk
    exact D.ev_eq x hv k hk
  mc_pr := by
    rintro x y σ τ ⟨hx, rfl⟩ ⟨hy, rfl⟩
    refine ⟨fun a ha => ?_, ?_⟩
    · rcases List.mem_append.1 ha with h | h
      · exact hx a h
      · exact hy a h
    · simp [PathData.perm, List.map_append, List.prod_append]
  idC_pr := ⟨fun a ha => absurd ha (by simp), by simp [PathData.perm]⟩
  pr_unique := by
    rintro x σ τ ⟨_, rfl⟩ ⟨_, rfl⟩
    rfl

/-- inverse codes: `PR (invPath x) σ⁻¹` -/
theorem pathEnc_inv (D : PathData n m Gp) {x : List PA} {σ : P n} (h : (pathEnc D).PR x σ) :
    (pathEnc D).PR (invPath x) σ⁻¹ := by
  obtain ⟨hv, rfl⟩ := h
  exact ⟨D.valid_inv hv, (D.perm_inv x).symm⟩

/-- the code `x y x⁻¹ y⁻¹` of a commutator -/
@[expose] def commCode (x y : List PA) : List PA := x ++ y ++ invPath x ++ invPath y

/-- The commutator code of two path codes denotes the commutator of the permutations. -/
theorem pathEnc_comm (D : PathData n m Gp) {x y : List PA} {σ τ : P n} (hx : (pathEnc D).PR x σ)
    (hy : (pathEnc D).PR y τ) : (pathEnc D).PR (commCode x y) (σ * τ * σ⁻¹ * τ⁻¹) := by
  have h1 := (pathEnc D).mc_pr hx hy
  have h2 := (pathEnc D).mc_pr h1 (pathEnc_inv D hx)
  exact (pathEnc D).mc_pr h2 (pathEnc_inv D hy)

/-- The level-`i` transversal list: single-step paths. -/
@[expose] def pathTs (D : PathData n m Gp) (i : ℕ) : List (List PA) :=
  (List.range (D.cnt i)).map fun k => [(false, i, k)]

/-- Every transversal path code at level `i` denotes an element of `Gp`. -/
theorem pathTs_mem (D : PathData n m Gp) {i : ℕ} (hi : i < m) {t : List PA}
    (ht : t ∈ pathTs D i) : ∃ τ ∈ Gp, (pathEnc D).PR t τ := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ht
  have hk' : k < D.cnt i := List.mem_range.1 hk
  have hv : D.Valid [(false, i, k)] := by
    intro a ha
    rw [List.mem_singleton] at ha
    subst ha
    exact ⟨hi, hk'⟩
  exact ⟨D.perm [(false, i, k)], D.perm_mem _ hv, hv, rfl⟩

/-- Cover: the orbit/transversal fact (`gp_orb` + `tauP` properties) gives the `Setup.cover` field. -/
theorem pathTs_cover (D : PathData n m Gp)
    (hcov : ∀ i < m, ∀ x ∈ Gp, (∀ j < i, app x j = j) →
      ∃ k < D.cnt i, (∀ j < i, app (D.τ i k) j = j) ∧ app (D.τ i k) i = app x i) :
    ∀ i < m, ∀ x ∈ Gp, (∀ j < i, app x j = j) →
      ∃ τ ∈ Gp, ∃ t ∈ pathTs D i, (pathEnc D).PR t τ ∧ (∀ j < i, app τ j = j) ∧
        app τ i = app x i := by
  intro i hi x hx hfix
  obtain ⟨k, hk, hfk, hik⟩ := hcov i hi x hx hfix
  have hv : D.Valid [(false, i, k)] := by
    intro a ha
    rw [List.mem_singleton] at ha
    subst ha
    exact ⟨hi, hk⟩
  have hp : D.perm [(false, i, k)] = D.τ i k := by simp [PathData.perm, PathData.letter]
  refine ⟨D.τ i k, D.τ_mem i hi k hk, [(false, i, k)], ?_, ⟨hv, hp.symm⟩, hfk, hik⟩
  exact List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩

end CFSG.LeanEval.Ore.CertKitBig
