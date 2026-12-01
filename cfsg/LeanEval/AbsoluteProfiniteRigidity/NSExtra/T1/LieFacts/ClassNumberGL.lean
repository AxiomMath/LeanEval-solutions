module

public import Mathlib.Algebra.Module.PID
public import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.RingTheory.AdjoinRoot

/-!
# `k(GL_n(F_q)) ≤ (2q)^n`

Similarity classes of invertible `n × n` matrices over a finite field `F` inject into data
`(c, v)`: a composition `c` of `n` together with, for each part of size `a`, the `a` lower
coefficients of a monic polynomial of degree `a`.  The datum attached to a matrix comes from the
structure theorem for the `F[X]`-module `F^n`; two matrices with the same datum have isomorphic
modules hence are conjugate.

## Main results

* `card_conjClasses_le_card_data`: the number of similarity classes is at most `|Data F n|`.
* `card_data`: `|Data F n| = 2^(n-1) |F|^n`.
* `card_conjClasses_GL_le_two_mul`: the resulting bound `k(GL_n(F_q)) ≤ 2^(n-1) q^n ≤ (2q)^n`.

## Blueprint

Type A input for the class-number nodes `KP` (`lieClassNumberPoly`) / `LCN` of `BLUEPRINT.md`
(`BLUEPRINT-ClassNumber.md`: "type A is done via GL"); the bound is the `(2q)^n` count mentioned in
`BLUEPRINT-LSClassNumber.md`, not the sharp `O(q^n)` count.  Re-exported as
`card_conjClasses_GL_le` in `ClassNumber.lean`.

## References

Elementary (rational canonical form / structure theorem for finitely generated modules over the
PID `F[X]`); the sharp asymptotics are due to Fulman–Guralnick (J. Algebra 2012), cf. also
Liebeck–Shalev, Invent. Math. 159 (2005), and are not used here.
-/

@[expose] public section

open Polynomial Module

namespace NikolovSegal.KeyThm.T1.ClassNumberGL

variable {F : Type*} [Field F] {n : ℕ}

/-- An `F[X]`-isomorphism of the modules of two matrices gives a conjugating matrix. -/
theorem exists_unit_mul_eq_of_aeval_equiv (A A' : Matrix (Fin n) (Fin n) F)
    (e : AEval' (Matrix.toLin' A) ≃ₗ[F[X]] AEval' (Matrix.toLin' A')) :
    ∃ P : GL (Fin n) F, (P : Matrix (Fin n) (Fin n) F) * A = A' * P := by
  let f : (Fin n → F) ≃ₗ[F] (Fin n → F) :=
    ((AEval'.of (Matrix.toLin' A)).trans (e.restrictScalars F)).trans
      (AEval'.of (Matrix.toLin' A')).symm
  have hf : ∀ v, f (Matrix.toLin' A v) = Matrix.toLin' A' (f v) := by
    intro v
    have h1 : (X : F[X]) • AEval'.of (Matrix.toLin' A) v =
        AEval'.of (Matrix.toLin' A) (Matrix.toLin' A v) := AEval'.X_smul_of _ _
    have h2 := AEval'.of_symm_X_smul (Matrix.toLin' A')
      (e (AEval'.of (Matrix.toLin' A) v))
    simp only [f, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply]
    rw [← h1, e.map_smul, h2]
  have hcomp : LinearMap.toMatrix' (f : (Fin n → F) →ₗ[F] (Fin n → F)) * A =
      A' * LinearMap.toMatrix' (f : (Fin n → F) →ₗ[F] (Fin n → F)) := by
    rw [← LinearMap.toMatrix'_toLin' A, ← LinearMap.toMatrix'_toLin' A', ← LinearMap.toMatrix'_comp,
      ← LinearMap.toMatrix'_comp]
    congr 1
    exact LinearMap.ext hf
  refine ⟨⟨LinearMap.toMatrix' (f : (Fin n → F) →ₗ[F] (Fin n → F)),
    LinearMap.toMatrix' (f.symm : (Fin n → F) →ₗ[F] (Fin n → F)), ?_, ?_⟩, hcomp⟩
  · rw [← LinearMap.toMatrix'_comp]; simp
  · rw [← LinearMap.toMatrix'_comp]; simp

/-! ### Monic polynomials and the datum -/

/-- The monic polynomial of degree `a` with lower coefficients `v`. -/
noncomputable def mon {a : ℕ} (v : Fin a → F) : F[X] := X ^ a + ∑ i : Fin a, C (v i) * X ^ (i : ℕ)

/-- `mon v` is monic. -/
theorem monic_mon {a : ℕ} (v : Fin a → F) : (mon v).Monic :=
  monic_X_pow_add (degree_sum_fin_lt v)

/-- `mon v` has degree `a`. -/
theorem natDegree_mon {a : ℕ} (v : Fin a → F) : (mon v).natDegree = a := by
  unfold mon
  rw [natDegree_add_eq_left_of_degree_lt (by simpa using degree_sum_fin_lt v)]
  simp

/-- Every monic polynomial is `mon` of its lower coefficients. -/
theorem exists_mon_eq {p : F[X]} (hp : p.Monic) {a : ℕ} (ha : p.natDegree = a) :
    ∃ v : Fin a → F, mon v = p := by
  subst ha
  refine ⟨fun i => p.coeff i, ?_⟩
  rw [mon, Fin.sum_univ_eq_sum_range (fun i => C (p.coeff i) * X ^ i) p.natDegree]
  exact hp.as_sum.symm

variable (F n) in
/-- The datum attached to a similarity class: a composition of `n` and, for each part of size
`a`, the lower coefficients of a monic polynomial of degree `a`. -/
abbrev Data : Type _ := Σ c : Composition n, ∀ i : Fin c.length, Fin (c.blocksFun i) → F

/-- The `F[X]`-module `⊕ F[X] / (d_i)` attached to a datum. -/
abbrev Data.module {n : ℕ} (D : Data F n) : Type _ :=
  ∀ i : Fin D.1.length, F[X] ⧸ (F[X] ∙ mon (D.2 i))

/-- The number of data of total size `n` is `2^(n-1) |F|^n`: `2^(n-1)` compositions of `n`, each
contributing `|F|^n` choices of lower coefficients. -/
theorem card_data [Fintype F] (n : ℕ) :
    Nat.card (Data F n) = 2 ^ (n - 1) * Fintype.card F ^ n := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have : ∀ c : Composition n, Fintype.card (∀ i : Fin c.length, Fin (c.blocksFun i) → F) =
      Fintype.card F ^ n := by
    intro c
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.prod_pow_eq_pow_sum, c.sum_blocksFun]
  simp [this, composition_card]

/-! ### Module-theoretic lemmas -/

section Modules

/-- Dropping subsingleton factors from a finite product of modules. -/
noncomputable def piSubtypeEquiv {R ι : Type*} [CommRing R] (Q : ι → Type*)
    [∀ i, AddCommGroup (Q i)] [∀ i, Module R (Q i)] (P : ι → Prop)
    (h : ∀ i, ¬ P i → Subsingleton (Q i)) :
    (∀ i, Q i) ≃ₗ[R] ∀ i : {i // P i}, Q i :=
  LinearEquiv.ofBijective (LinearMap.pi fun s => LinearMap.proj s.1)
    ⟨fun x y hxy => by
      funext i
      by_cases hi : P i
      · exact congrFun hxy ⟨i, hi⟩
      · exact (h i hi).elim _ _,
     fun y => by
      classical
      exact ⟨fun i => if hi : P i then y ⟨i, hi⟩ else 0, by
        funext s; simp [s.2]⟩⟩

/-- A composition of `n` whose parts are the positive values of `d`. -/
theorem exists_composition {ι : Type*} [Fintype ι] (d : ι → ℕ) (hd : ∑ i, d i = n) :
    ∃ (c : Composition n) (σ : Fin c.length ≃ {i // 0 < d i}), ∀ j, c.blocksFun j = d (σ j) := by
  classical
  let S := {i // 0 < d i}
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let f : Fin (Fintype.card S) → ℕ := fun j => d (e.symm j)
  have hsum : (List.ofFn f).sum = n := by
    rw [List.sum_ofFn, ← hd]
    calc ∑ j, f j = ∑ s : S, d s := Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
      _ = ∑ i, d i := by
        rw [← Finset.sum_subtype (Finset.univ.filter fun i => 0 < d i) (by simp)]
        rw [Finset.sum_filter_of_ne]; intro i _ hi; exact Nat.pos_of_ne_zero hi
  let c : Composition n := ⟨List.ofFn f, by
    intro b hb
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hb
    exact (e.symm j).2, hsum⟩
  have hlen : c.length = Fintype.card S := List.length_ofFn
  refine ⟨c, (finCongr hlen).trans e.symm, fun j => ?_⟩
  simp [Composition.blocksFun, c, f]
  rfl

/-- A finite-dimensional quotient. -/
theorem finite_quot {d : F[X]} (hd : d ≠ 0) : Module.Finite F (F[X] ⧸ (F[X] ∙ d)) :=
  (AdjoinRoot.powerBasis hd).finite

/-- The quotient `F[X] / (d)` has `F`-dimension `deg d`. -/
theorem finrank_quot {d : F[X]} (hd : d ≠ 0) :
    Module.finrank F (F[X] ⧸ (F[X] ∙ d)) = d.natDegree :=
  finrank_quotient_span_eq_natDegree

/-- **Structure theorem, in the form needed.** The `F[X]`-module of a matrix is isomorphic to the
module of some datum. -/
theorem exists_data (A : Matrix (Fin n) (Fin n) F) :
    ∃ D : Data F n, Nonempty (AEval' (Matrix.toLin' A) ≃ₗ[F[X]] D.module) := by
  classical
  have hT : Module.IsTorsion F[X] (AEval' (Matrix.toLin' A)) :=
    Module.AEval.isTorsion_of_finiteDimensional F (Fin n → F) (Matrix.toLin' A)
  obtain ⟨ι, hι, p, hp, e, ⟨iso⟩⟩ := Module.equiv_directSum_of_isTorsion hT
  set d : ι → F[X] := fun i => p i ^ e i with hd
  have hd0 : ∀ i, d i ≠ 0 := fun i => pow_ne_zero _ (hp i).ne_zero
  haveI : ∀ i, Module.Finite F (F[X] ⧸ (F[X] ∙ d i)) := fun i => finite_quot (hd0 i)
  have hsum : ∑ i, (d i).natDegree = n := by
    have h1 := (iso.restrictScalars F).finrank_eq
    rw [Module.finrank_directSum] at h1
    have h2 : ∀ i, Module.finrank F (F[X] ⧸ (F[X] ∙ p i ^ e i)) = (d i).natDegree :=
      fun i => finrank_quot (hd0 i)
    simp only [h2] at h1
    rw [← h1, (AEval'.of (Matrix.toLin' A)).symm.finrank_eq, Module.finrank_fin_fun]
  obtain ⟨c, σ, hc⟩ := exists_composition (fun i => (d i).natDegree) hsum
  have hmonic : ∀ j, ∃ v : Fin (c.blocksFun j) → F, mon v = normalize (d (σ j)) := fun j =>
    exists_mon_eq (monic_normalize (hd0 _)) (by rw [natDegree_normalize, hc])
  choose v hv using hmonic
  refine ⟨⟨c, v⟩, ⟨?_⟩⟩
  have hsub : ∀ i, ¬ 0 < (d i).natDegree → Subsingleton (F[X] ⧸ (F[X] ∙ d i)) := by
    intro i hi
    have h0 : (d i).natDegree = 0 := Nat.eq_zero_of_not_pos hi
    have := finrank_quot (hd0 i)
    rw [h0] at this
    exact Module.finrank_zero_iff.1 this
  let e1 : (DirectSum ι fun i => F[X] ⧸ (F[X] ∙ d i)) ≃ₗ[F[X]] ∀ i, F[X] ⧸ (F[X] ∙ d i) :=
    DirectSum.linearEquivFunOnFintype F[X] ι _
  let e2 : (∀ i, F[X] ⧸ (F[X] ∙ d i)) ≃ₗ[F[X]]
      ∀ s : {i // 0 < (d i).natDegree}, F[X] ⧸ (F[X] ∙ d s.1) :=
    piSubtypeEquiv _ (fun i => 0 < (d i).natDegree) hsub
  let e3 : (∀ s : {i // 0 < (d i).natDegree}, F[X] ⧸ (F[X] ∙ d s.1)) ≃ₗ[F[X]]
      ∀ j : Fin c.length, F[X] ⧸ (F[X] ∙ d (σ j).1) :=
    (LinearEquiv.piCongrLeft F[X]
      (fun s : {i // 0 < (d i).natDegree} => F[X] ⧸ (F[X] ∙ d s.1)) σ).symm
  let e4 : (∀ j : Fin c.length, F[X] ⧸ (F[X] ∙ d (σ j).1)) ≃ₗ[F[X]]
      ∀ j : Fin c.length, F[X] ⧸ (F[X] ∙ mon (v j)) :=
    LinearEquiv.piCongrRight fun j => Submodule.quotEquivOfEq _ _ (by
      rw [hv j]; exact (Ideal.span_singleton_eq_span_singleton.2 (normalize_associated _)).symm)
  exact iso.trans (e1.trans (e2.trans (e3.trans e4)))

end Modules

/-! ### Assembly -/

/-- The number of conjugacy classes of `GL_n(F)` is at most the number of data. -/
theorem card_conjClasses_le_card_data [Finite F] (n : ℕ) :
    Nat.card (ConjClasses (GL (Fin n) F)) ≤ Nat.card (Data F n) := by
  classical
  have : Finite (Data F n) := by infer_instance
  choose r hr using ConjClasses.mk_surjective (α := GL (Fin n) F)
  choose D hD using fun c => exists_data (n := n) ((r c : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)
  have hcast : ∀ D D' : Data F n, D = D' → Nonempty (D.module ≃ₗ[F[X]] D'.module) :=
    fun D D' h => h ▸ ⟨LinearEquiv.refl _ _⟩
  refine Nat.card_le_card_of_injective D fun c c' h => ?_
  obtain ⟨e⟩ := hD c
  obtain ⟨e'⟩ := hD c'
  obtain ⟨e''⟩ := hcast _ _ h
  obtain ⟨P, hP⟩ := exists_unit_mul_eq_of_aeval_equiv _ _ (e.trans (e''.trans e'.symm))
  rw [← hr c, ← hr c', ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  refine ⟨P, Units.ext ?_⟩
  simp only [Units.val_mul]
  rw [hP, mul_assoc, Units.mul_inv, mul_one]

/-- **Class number of `GL_n(F_q)`**: at most `(2q)^n`. -/
theorem card_conjClasses_GL_le_two_mul (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Nat.card (ConjClasses (GL (Fin n) F)) ≤ (2 * Fintype.card F) ^ n := by
  refine (card_conjClasses_le_card_data n).trans ?_
  rw [card_data, mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (Nat.sub_le n 1))

end NikolovSegal.KeyThm.T1.ClassNumberGL
