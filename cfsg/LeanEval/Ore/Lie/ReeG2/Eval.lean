module

public import CFSG.LieType.Chevalley.RootOps.All
public import CFSG.LieType.Chevalley.RootOps.Check

/-!
# Words in the `G₂` Chevalley group: syntax and semantics

A small word language (`Letter`: Weyl elements `n i` and root elements `x i ±`) over the `G₂` tag,
its validity check (`wordCheck`) and the evaluation into the root-module endomorphisms. Identities
between words are verified by computation with `decide +kernel` in `ReeG2.Ident`.
-/

public section

namespace CFSG.LeanEval.Ore.ReeEval

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps

/-- The tag `G2`. -/
abbrev T2 : Tag := Tag.G2

/-- Generators: `n i` is the Weyl element `weylElt G2 R i 1`, `x i b` is `xOp G2 R i (±1)`. -/
inductive Letter
  | n (i : Fin (Tag.rank T2))
  | x (i : Fin (Tag.rank T2)) (pos : Bool)
  deriving DecidableEq

@[expose] def I0 : Fin (Tag.rank T2) := ⟨0, by decide⟩
@[expose] def I1 : Fin (Tag.rank T2) := ⟨1, by decide⟩

@[expose] def sgn (pos : Bool) : ℤ := if pos then 1 else -1

@[expose] def xList (i : Fin (Tag.rank T2)) (pos : Bool) (v : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  v ++ (applyL (entries T2 i 1) v).map (fun y => (y.1, sgn pos * y.2)) ++
    (applyL (entries T2 i 2) v).map (fun y => (y.1, sgn pos ^ 2 * y.2)) ++
    (applyL (entries T2 i 3) v).map (fun y => (y.1, sgn pos ^ 3 * y.2))

@[expose] def stepL : Letter → List (ℕ × ℤ) → List (ℕ × ℤ)
  | .n i, v => nVecL T2 i v
  | .x i pos, v => xList i pos v

@[expose] def red3 (v : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  RootOps.normalize ((RootOps.normalize v).map fun y => (y.1, y.2 % 3))

@[expose] def evalW (w : List Letter) (v : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  w.foldr (fun l acc => red3 (stepL l acc)) v

@[expose] def wordCheck (w₁ w₂ : List Letter) : Bool :=
  (List.range 14).all fun p => evalW w₁ [(p, 1)] == evalW w₂ [(p, 1)]

/-! ### Validity -/

theorem validVec_append {v w : List (ℕ × ℤ)} (hv : ValidVec T2 v) (hw : ValidVec T2 w) :
    ValidVec T2 (v ++ w) := by
  intro x hx
  rcases List.mem_append.1 hx with h | h
  exacts [hv x h, hw x h]

theorem validVec_map {v : List (ℕ × ℤ)} (hv : ValidVec T2 v) (f : ℕ × ℤ → ℤ) :
    ValidVec T2 (v.map fun y => (y.1, f y)) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact hv y hy

theorem validVec_insertCoeff {y : ℕ × ℤ} {l : List (ℕ × ℤ)} (hy : y.1 < dim T2)
    (hl : ValidVec T2 l) : ValidVec T2 (insertCoeff y l) := by
  induction l with
  | nil => intro x hx; simp [insertCoeff] at hx; subst hx; exact hy
  | cons z l ih =>
    have hz : z.1 < dim T2 := hl z (List.mem_cons_self ..)
    have hl' : ValidVec T2 l := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    unfold insertCoeff
    split_ifs with h1 h2
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      exacts [hy, hz, hl' x hx]
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hy
      · exact hl' x hx
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hz
      · exact ih hl' x hx

theorem validVec_normalize {v : List (ℕ × ℤ)} (hv : ValidVec T2 v) : ValidVec T2 (normalize v) := by
  unfold RootOps.normalize
  have : ValidVec T2 (v.foldr insertCoeff []) := by
    induction v with
    | nil => intro x hx; simp at hx
    | cons y v ih =>
      rw [List.foldr_cons]
      exact validVec_insertCoeff (hv y (List.mem_cons_self ..))
        (ih fun x hx => hv x (List.mem_cons_of_mem _ hx))
  intro x hx
  exact this x (List.mem_filter.1 hx).1

theorem validVec_red3 {v : List (ℕ × ℤ)} (hv : ValidVec T2 v) : ValidVec T2 (red3 v) :=
  validVec_normalize (validVec_map (validVec_normalize hv) _)

theorem validVec_applyL {L : List Entry} (hL : ValidEntries T2 L) (v : List (ℕ × ℤ)) :
    ValidVec T2 (applyL L v) := by
  intro x hx
  simp only [applyL, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨z, -, y, hy, rfl⟩ := hx
  exact (hL.colOf z.1) y hy

theorem validVec_nVecL {v : List (ℕ × ℤ)} (hv : ValidVec T2 v) (i : Fin (Tag.rank T2)) :
    ValidVec T2 (nVecL T2 i v) := by
  intro x hx
  simp only [nVecL, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨z, hz, y, hy, rfl⟩ := hx
  exact validVec_nPos i (hv z hz) y hy

theorem lt_roots (i : Fin (Tag.rank T2)) : (i : ℕ) < T2.rootCertificate.roots.length := by
  have h1 : T2.rootCertificate.roots.length = 12 := by
    rw [Tag.rootCertificate_length]; rfl
  have h2 : (i : ℕ) < 2 := i.2
  omega

theorem validEntries_entries (i : Fin (Tag.rank T2)) {k : ℕ} (hk : k ∈ [1, 2, 3]) :
    ValidEntries T2 (entries T2 i k) :=
  validEntries_of_validB (validB_of_allValid (RootOps.dataChecks T2).valid
    (lt_roots i) hk)

theorem validVec_xList (i : Fin (Tag.rank T2)) (pos : Bool) {v : List (ℕ × ℤ)} (hv : ValidVec T2 v) :
    ValidVec T2 (xList i pos v) :=
  validVec_append (validVec_append (validVec_append hv
    (validVec_map (validVec_applyL (validEntries_entries i (by simp)) v) _))
    (validVec_map (validVec_applyL (validEntries_entries i (by simp)) v) _))
    (validVec_map (validVec_applyL (validEntries_entries i (by simp)) v) _)

theorem validVec_stepL (l : Letter) {v : List (ℕ × ℤ)} (hv : ValidVec T2 v) :
    ValidVec T2 (stepL l v) := by
  cases l with
  | n i => exact validVec_nVecL hv i
  | x i pos => exact validVec_xList i pos hv

/-! ### Semantics -/

variable (R : Type) [CommRing R]

/-- The endomorphism denoted by a letter. -/
@[expose] noncomputable def letterOp : Letter → Module.End R (RootModule T2 R)
  | .n i => (weylElt T2 R i 1 : Module.End R (RootModule T2 R))
  | .x i pos => xOp T2 R i ((sgn pos : ℤ) : R)

theorem xOp_vecOf (i : Fin (Tag.rank T2)) (pos : Bool) {v : List (ℕ × ℤ)} (hv : ValidVec T2 v) :
    xOp T2 R i ((sgn pos : ℤ) : R) (vecOf T2 R v) = vecOf T2 R (xList i pos v) := by
  have h := (RootOps.dataChecks T2).simple
  rw [xOp_eq_sum_xCoeff]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, LinearMap.add_apply,
    LinearMap.smul_apply, xCoeff_zero, pow_zero, one_smul, Module.End.one_apply]
  rw [← h R i 1 (by omega) (by omega), ← h R i 2 (by omega) (by omega),
    ← h R i 3 (by omega) (by omega), entriesOp_vecOf _ hv, entriesOp_vecOf _ hv,
    entriesOp_vecOf _ hv, xList]
  simp only [vecOf_append, vecOf_map_mul, pow_one, Int.cast_pow, smul_add, add_assoc]

theorem letterOp_vecOf (l : Letter) {v : List (ℕ × ℤ)} (hv : ValidVec T2 v) :
    letterOp R l (vecOf T2 R v) = vecOf T2 R (stepL l v) := by
  cases l with
  | n i => exact weylElt_vecOf i hv
  | x i pos => exact xOp_vecOf R i pos hv

theorem vecOf_mod3 (h3 : (3 : R) = 0) (v : List (ℕ × ℤ)) :
    vecOf T2 R (v.map fun y => (y.1, y.2 % 3)) = vecOf T2 R v := by
  induction v with
  | nil => rfl
  | cons y v ih =>
    simp only [List.map_cons, vecOf_cons, ih]
    congr 2
    have : (y.2 : R) = ((y.2 % 3 + 3 * (y.2 / 3) : ℤ) : R) := by rw [Int.emod_add_mul_ediv]
    rw [this]
    push_cast
    simp [h3]

theorem vecOf_red3 (h3 : (3 : R) = 0) (v : List (ℕ × ℤ)) :
    vecOf T2 R (red3 v) = vecOf T2 R v := by
  rw [red3, vecOf_normalize, vecOf_mod3 R h3, vecOf_normalize]

theorem evalW_spec (h3 : (3 : R) = 0) (w : List Letter) {v : List (ℕ × ℤ)} (hv : ValidVec T2 v) :
    ValidVec T2 (evalW w v) ∧
      (w.map (letterOp R)).prod (vecOf T2 R v) = vecOf T2 R (evalW w v) := by
  induction w with
  | nil => exact ⟨hv, rfl⟩
  | cons l w ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨validVec_red3 (validVec_stepL l ih1), ?_⟩
    have e : evalW (l :: w) v = red3 (stepL l (evalW w v)) := rfl
    rw [e, List.map_cons, List.prod_cons, Module.End.mul_apply, ih2, letterOp_vecOf R l ih1,
      vecOf_red3 R h3]

theorem eq_of_wordCheck (h3 : (3 : R) = 0) {w₁ w₂ : List Letter} (h : wordCheck w₁ w₂ = true) :
    (w₁.map (letterOp R)).prod = (w₂.map (letterOp R)).prod := by
  apply ext_posVec
  intro p hp
  have hp' : p < 14 := hp
  simp only [wordCheck, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have hv : ValidVec T2 [(p, (1 : ℤ))] := by
    intro x hx; simp at hx; subst hx; exact hp
  have e : posVec T2 R p = vecOf T2 R [(p, 1)] := by simp [vecOf]
  rw [e, (evalW_spec R h3 w₁ hv).2, (evalW_spec R h3 w₂ hv).2, h p hp']

end CFSG.LeanEval.Ore.ReeEval
