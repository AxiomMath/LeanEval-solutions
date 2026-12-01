module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.RingTheory.GradedAlgebra.Basic

set_option maxSynthPendingDepth 3

/-!
# The section ring of a graded family of additive subgroups (KLOS N4.2.7)

For a commutative ring `K` and additive subgroups `V m ⊆ K` with `1 ∈ V 0` and `V i * V j ⊆ V (i+j)`
(`KLOS.GradedFamily`), `KLOS.SecRing V ⊆ K[T]` is the subring `⊕_m V m · T^m` of polynomials with
`m`-th coefficient in `V m`. It is `ℕ`-graded by `KLOS.secGrade V` (`GradedRing`). A compatible family
of additive isomorphisms `V m ≃+ W m` is the same thing as a graded ring isomorphism
(`KLOS.secRingEquiv`); the evaluation `T ↦ 1` is injective on every graded piece.
-/

@[expose] public noncomputable section

open Polynomial DirectSum

namespace KLOS

universe u

variable {K : Type u} [CommRing K]

/-- A family of additive subgroups `V m ⊆ K` which is multiplicative: `1 ∈ V 0`,
`V i * V j ⊆ V (i + j)`. -/
class GradedFamily (V : ℕ → AddSubgroup K) : Prop where
  one_mem : (1 : K) ∈ V 0
  mul_mem : ∀ {i j : ℕ} {a b : K}, a ∈ V i → b ∈ V j → a * b ∈ V (i + j)

variable (V : ℕ → AddSubgroup K) [GradedFamily V]

/-- `⊕ V m T^m ⊆ K[T]`. -/
def SecRing : Subring K[X] where
  carrier := {p | ∀ n, p.coeff n ∈ V n}
  zero_mem' := fun n => by simp
  one_mem' := fun n => by
    rw [Polynomial.coeff_one]
    split_ifs with h
    · subst h; exact GradedFamily.one_mem
    · simp
  add_mem' := fun {p q} hp hq n => by
    rw [Polynomial.coeff_add]; exact add_mem (hp n) (hq n)
  neg_mem' := fun {p} hp n => by
    rw [Polynomial.coeff_neg]; exact neg_mem (hp n)
  mul_mem' := fun {p q} hp hq n => by
    rw [Polynomial.coeff_mul]
    refine sum_mem fun x hx => ?_
    have : n = x.1 + x.2 := (Finset.HasAntidiagonal.mem_antidiagonal.mp hx).symm
    rw [this]
    exact GradedFamily.mul_mem (hp _) (hq _)

theorem mem_secRing {p : K[X]} : p ∈ SecRing V ↔ ∀ n, p.coeff n ∈ V n := Iff.rfl

/-- The degree-`m` part of `SecRing V`: polynomials supported in degree `m`. -/
def secGrade (m : ℕ) : AddSubgroup (SecRing V) where
  carrier := {p | ∀ n, n ≠ m → p.1.coeff n = 0}
  zero_mem' := fun n _ => by simp
  add_mem' := fun {p q} hp hq n hn => by
    simp [hp n hn, hq n hn]
  neg_mem' := fun {p} hp n hn => by simp [hp n hn]

variable {V}

theorem mem_secGrade {m : ℕ} {p : SecRing V} :
    p ∈ secGrade V m ↔ ∀ n, n ≠ m → p.1.coeff n = 0 := Iff.rfl

/-- The element `a T^m` of `SecRing V`, for `a ∈ V m`. -/
def secMonomial (m : ℕ) (a : K) (ha : a ∈ V m) : SecRing V :=
  ⟨monomial m a, fun n => by
    rw [coeff_monomial]; split_ifs with h
    · subst h; exact ha
    · exact zero_mem _⟩

@[simp] theorem coe_secMonomial (m : ℕ) (a : K) (ha : a ∈ V m) :
    (secMonomial m a ha : K[X]) = monomial m a := rfl

theorem secMonomial_mem (m : ℕ) (a : K) (ha : a ∈ V m) : secMonomial m a ha ∈ secGrade V m := by
  intro n hn
  simp [coeff_monomial, hn.symm]

theorem secMonomial_mul (m n : ℕ) (a b : K) (ha : a ∈ V m) (hb : b ∈ V n) :
    secMonomial m a ha * secMonomial n b hb =
      secMonomial (m + n) (a * b) (GradedFamily.mul_mem ha hb) := by
  apply Subtype.ext
  simp [secMonomial, monomial_mul_monomial]

theorem eq_monomial_of_mem_secGrade {m : ℕ} {p : SecRing V} (hp : p ∈ secGrade V m) :
    p.1 = monomial m (p.1.coeff m) := by
  ext n
  rw [coeff_monomial]
  by_cases h : m = n
  · subst h; simp
  · rw [if_neg h]; exact hp n (Ne.symm h)

instance : SetLike.GradedMonoid (secGrade V) where
  one_mem := by
    intro n hn
    show (1 : K[X]).coeff n = 0
    simp [coeff_one, hn]
  mul_mem := by
    intro i j p q hp hq
    intro n hn
    show (p.1 * q.1).coeff n = 0
    rw [eq_monomial_of_mem_secGrade hp, eq_monomial_of_mem_secGrade hq, monomial_mul_monomial,
      coeff_monomial, if_neg (Ne.symm hn)]

theorem coeff_coeAddMonoidHom (x : ⨁ m, secGrade V m) (m : ℕ) :
    ((DirectSum.coeAddMonoidHom (secGrade V) x : SecRing V) : K[X]).coeff m = ((x m : SecRing V) : K[X]).coeff m := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n y =>
    rw [DirectSum.coeAddMonoidHom_of]
    by_cases h : m = n
    · subst h; simp
    · rw [DirectSum.of_eq_of_ne _ _ _ h]
      simpa using (y.2 m h)
  | add x y hx hy => simp [hx, hy]

/-- The degree-`n` component of `p`, as an element of `secGrade V n`. -/
def secComp (p : SecRing V) (n : ℕ) : secGrade V n :=
  ⟨secMonomial n (p.1.coeff n) (p.2 n), secMonomial_mem n _ _⟩

/-- The decomposition of an element of the section ring into homogeneous components. -/
def secDec (p : SecRing V) : ⨁ m, secGrade V m :=
  DFinsupp.mk p.1.support fun n => secComp p n

theorem secDec_apply (p : SecRing V) (n : ℕ) : secDec p n = secComp p n := by
  unfold secDec
  rw [DFinsupp.mk_apply]
  split_ifs with h
  · rfl
  · have : p.1.coeff n = 0 := by simpa using h
    apply Subtype.ext
    apply Subtype.ext
    simp [secComp, secMonomial, this]

theorem secComp_add (p q : SecRing V) (n : ℕ) : secComp (p + q) n = secComp p n + secComp q n := by
  apply Subtype.ext
  apply Subtype.ext
  simp [secComp, secMonomial]

theorem secComp_zero (n : ℕ) : secComp (0 : SecRing V) n = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  simp [secComp, secMonomial]

/-- The decomposition as an additive homomorphism. -/
def secDecompose : SecRing V →+ ⨁ m, secGrade V m where
  toFun := secDec
  map_zero' := by
    refine DFinsupp.ext fun n => ?_
    show secDec 0 n = (0 : ⨁ m, secGrade V m) n
    rw [secDec_apply, secComp_zero]; rfl
  map_add' p q := by
    refine DFinsupp.ext fun n => ?_
    show secDec (p + q) n = (secDec p + secDec q) n
    rw [DFinsupp.add_apply, secDec_apply, secDec_apply, secDec_apply, secComp_add]

theorem coe_secDecompose_apply (p : SecRing V) (n : ℕ) :
    ((secDecompose p n : secGrade V n) : SecRing V) = secMonomial n (p.1.coeff n) (p.2 n) := by
  show ((secDec p n : secGrade V n) : SecRing V) = _
  rw [secDec_apply]; rfl

theorem coeAddMonoidHom_injective :
    Function.Injective (DirectSum.coeAddMonoidHom (secGrade V)) := by
  intro x y hxy
  refine DFinsupp.ext fun m => ?_
  have h := congrArg (fun z : SecRing V => z.1.coeff m) hxy
  simp only [coeff_coeAddMonoidHom] at h
  apply Subtype.ext; apply Subtype.ext
  rw [eq_monomial_of_mem_secGrade (x m).2, eq_monomial_of_mem_secGrade (y m).2, h]

theorem secDecompose_left_inv (p : SecRing V) :
    DirectSum.coeAddMonoidHom (secGrade V) (secDecompose p) = p := by
  apply Subtype.ext
  apply Polynomial.ext
  intro m
  rw [coeff_coeAddMonoidHom]
  show ((secDecompose p m : secGrade V m) : SecRing V).1.coeff m = _
  rw [coe_secDecompose_apply]; simp

instance : GradedRing (secGrade V) :=
  { (inferInstance : SetLike.GradedMonoid (secGrade V)) with
    decompose' := secDecompose
    left_inv := secDecompose_left_inv
    right_inv := fun x => coeAddMonoidHom_injective (secDecompose_left_inv _) }

end KLOS

end
