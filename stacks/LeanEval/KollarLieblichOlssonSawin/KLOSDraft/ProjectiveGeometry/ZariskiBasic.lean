module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Zariski topology on finite-dimensional vector spaces: basic toolkit

We use the elementary definition: a subset of a finite-dimensional vector space is Zariski closed
if it is the common zero set of polynomials in the coordinates with respect to some basis.
We show this is independent of the basis, stable under affine pullbacks, finite unions, and that
(over an infinite field) two nonempty open sets meet.
-/

@[expose] public noncomputable section

universe u v

open Module

namespace KLOS

section Zariski

variable {k : Type u} {V : Type v} [Field k] [AddCommGroup V] [Module k V]

/-- Zariski-closed subsets of a finite-dimensional vector space: the common zero sets of families of
polynomials in the coordinates with respect to some basis. -/
def IsZariskiClosed (S : Set V) : Prop :=
  ∃ (n : ℕ) (b : Basis (Fin n) k V) (T : Set (MvPolynomial (Fin n) k)),
    S = {v | ∀ p ∈ T, MvPolynomial.eval (fun i => b.repr v i) p = 0}

/-- Zariski-open subsets of a finite-dimensional vector space. -/
def IsZariskiOpen (S : Set V) : Prop := IsZariskiClosed (k := k) Sᶜ

end Zariski

variable {k : Type u} [Field k]
variable {E : Type v} [AddCommGroup E] [Module k E]
variable {E' : Type*} [AddCommGroup E'] [Module k E']

/-- Pullback of a zero set along an affine map, as a zero set in the source basis. -/
lemma zeroSet_preimage_affine {n m : ℕ} (c : Basis (Fin m) k E) (b : Basis (Fin n) k E')
    (A : E →ₗ[k] E') (c0 : E') (T : Set (MvPolynomial (Fin n) k)) :
    ∃ T' : Set (MvPolynomial (Fin m) k),
      {x : E | A x + c0 ∈ {v | ∀ p ∈ T, MvPolynomial.eval (fun i => b.repr v i) p = 0}} =
        {x | ∀ p ∈ T', MvPolynomial.eval (fun i => c.repr x i) p = 0} := by
  classical
  let s : Fin n → MvPolynomial (Fin m) k := fun i =>
    ∑ j, MvPolynomial.C (b.repr (A (c j)) i) * MvPolynomial.X j + MvPolynomial.C (b.repr c0 i)
  refine ⟨(fun p => MvPolynomial.bind₁ s p) '' T, ?_⟩
  ext x
  have hs : ∀ i, MvPolynomial.eval (fun j => c.repr x j) (s i) = b.repr (A x + c0) i := by
    intro i
    have : A x = ∑ j, c.repr x j • A (c j) := by
      conv_lhs => rw [← c.sum_repr x]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun j _ => by rw [map_smul])
    simp [s, this, map_add, map_sum, mul_comm]
  simp only [Set.mem_setOf_eq, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun p hp => ?_
  have key : MvPolynomial.eval (fun j => c.repr x j) (MvPolynomial.bind₁ s p) =
      MvPolynomial.eval (fun i => b.repr (A x + c0) i) p := by
    have key : MvPolynomial.eval (fun j => c.repr x j) (MvPolynomial.bind₁ s p) =
        MvPolynomial.eval (fun i => MvPolynomial.eval (fun j => c.repr x j) (s i)) p :=
      MvPolynomial.eval₂Hom_bind₁ _ _ _ _
    rw [show (fun i => MvPolynomial.eval (fun j => c.repr x j) (s i)) =
      fun i => b.repr (A x + c0) i from funext hs] at key
    exact key
  rw [key]

section
variable [FiniteDimensional k E] [FiniteDimensional k E']

lemma IsZariskiClosed.closedWrt {S : Set E} (h : IsZariskiClosed (k := k) S) {m : ℕ}
    (c : Basis (Fin m) k E) :
    ∃ T : Set (MvPolynomial (Fin m) k), S = {x | ∀ p ∈ T, MvPolynomial.eval (fun i => c.repr x i) p = 0} := by
  obtain ⟨n, b, T, rfl⟩ := h
  obtain ⟨T', hT'⟩ := zeroSet_preimage_affine c b LinearMap.id 0 T
  exact ⟨T', by simpa using hT'⟩

lemma IsZariskiClosed.preimage_affine {S : Set E'} (h : IsZariskiClosed (k := k) S)
    (A : E →ₗ[k] E') (c0 : E') : IsZariskiClosed (k := k) {x : E | A x + c0 ∈ S} := by
  obtain ⟨n, b, T, rfl⟩ := h
  obtain ⟨T', hT'⟩ := zeroSet_preimage_affine (Module.finBasis k E) b A c0 T
  exact ⟨_, Module.finBasis k E, T', hT'⟩

lemma IsZariskiOpen.preimage_affine {S : Set E'} (h : IsZariskiOpen (k := k) S)
    (A : E →ₗ[k] E') (c0 : E') : IsZariskiOpen (k := k) {x : E | A x + c0 ∈ S} := by
  have := IsZariskiClosed.preimage_affine h A c0
  unfold IsZariskiOpen at *
  convert this using 1
  ext; simp

lemma IsZariskiClosed.union {S S' : Set E} (h : IsZariskiClosed (k := k) S)
    (h' : IsZariskiClosed (k := k) S') : IsZariskiClosed (k := k) (S ∪ S') := by
  classical
  obtain ⟨n, b, T, rfl⟩ := h
  obtain ⟨T', hT'⟩ := h'.closedWrt b
  refine ⟨n, b, {r | ∃ p ∈ T, ∃ q ∈ T', r = p * q}, ?_⟩
  rw [hT']
  ext x
  simp only [Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro (h | h) r ⟨p, hp, q, hq, rfl⟩
    · simp [h p hp]
    · simp [h q hq]
  · intro h
    by_contra hcon
    push_neg at hcon
    obtain ⟨⟨p, hp, hp0⟩, ⟨q, hq, hq0⟩⟩ := hcon
    have := h (p * q) ⟨p, hp, q, hq, rfl⟩
    simp only [map_mul, mul_eq_zero] at this
    tauto

lemma IsZariskiOpen.inter {S S' : Set E} (h : IsZariskiOpen (k := k) S)
    (h' : IsZariskiOpen (k := k) S') : IsZariskiOpen (k := k) (S ∩ S') := by
  unfold IsZariskiOpen at *
  rw [Set.compl_inter]
  exact h.union h'

/-- Over an infinite field, two nonempty Zariski open sets meet. -/
theorem IsZariskiOpen.nonempty_inter [Infinite k] {S S' : Set E}
    (h : IsZariskiOpen (k := k) S) (h' : IsZariskiOpen (k := k) S')
    (hne : S.Nonempty) (hne' : S'.Nonempty) : (S ∩ S').Nonempty := by
  classical
  obtain ⟨n, b, T, hT⟩ := h
  obtain ⟨T', hT'⟩ := IsZariskiClosed.closedWrt h' b
  by_contra hcon
  rw [Set.not_nonempty_iff_eq_empty] at hcon
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy⟩ := hne'
  have hx' : x ∉ Sᶜ := fun h => h hx
  have hy' : y ∉ S'ᶜ := fun h => h hy
  rw [hT] at hx'
  rw [hT'] at hy'
  simp only [Set.mem_setOf_eq, not_forall] at hx' hy'
  obtain ⟨p, hp, hp0⟩ := hx'
  obtain ⟨q, hq, hq0⟩ := hy'
  have hzero : p * q = 0 := by
    apply MvPolynomial.funext
    intro z
    simp only [map_mul, map_zero]
    set v : E := ∑ i, z i • b i with hv
    have hrepr : (fun i => b.repr v i) = z := by
      funext i; rw [hv]; exact congrFun (b.repr_sum_self z) i
    have hmem : v ∈ Sᶜ ∪ S'ᶜ := by
      by_contra hn
      rw [Set.mem_union, not_or] at hn
      have : v ∈ S ∩ S' := ⟨by simpa using hn.1, by simpa using hn.2⟩
      rw [hcon] at this; exact this
    rw [← hrepr]
    rcases hmem with hm | hm
    · rw [hT] at hm
      simp [hm p hp]
    · rw [hT'] at hm
      simp [hm q hq]
  rcases mul_eq_zero.1 hzero with h0 | h0
  · simp [h0] at hp0
  · simp [h0] at hq0

end

end KLOS

end
