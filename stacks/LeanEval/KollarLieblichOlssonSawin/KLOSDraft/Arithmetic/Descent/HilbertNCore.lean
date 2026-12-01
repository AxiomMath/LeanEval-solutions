module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Hilbertian
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.HilbertMulti
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.HilbertNAux4

set_option maxSynthPendingDepth 3

/-!
# Several-variable Hilbert sets (Fried–Jarden, *Field Arithmetic*, §12.1)

`IsHilbertSetN n H`: `H ⊆ kⁿ` contains a Hilbert set
`H_k(f₁,…,f_m; g) = {a ∈ kⁿ | g(a) ≠ 0 ∧ f_i(a, X) irreducible in k[X]}` for polynomials
`f_i ∈ k[T₁,…,T_n][X]` which are irreducible and separable over `k(T₁,…,T_n)` of positive degree
in `X`, and `0 ≠ g ∈ k[T₁,…,T_n]`.

See `blueprint/B-descent-HilbertN.md` for the interface used by the Néron-over-`ℙᵐ` induction.
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.Descent

variable {k : Type*} [Field k]

/-- `H ⊆ kⁿ` contains an `n`-variable Hilbert set (Fried–Jarden §12.1). -/
def IsHilbertSetN (n : ℕ) (H : Set (Fin n → k)) : Prop :=
  ∃ (m : ℕ) (f : Fin m → (MvPolynomial (Fin n) k)[X]) (g : MvPolynomial (Fin n) k), g ≠ 0 ∧
    (∀ i, Irreducible ((f i).map (algebraMap (MvPolynomial (Fin n) k)
        (FractionRing (MvPolynomial (Fin n) k)))) ∧ 0 < (f i).natDegree ∧
      ((f i).map (algebraMap (MvPolynomial (Fin n) k)
        (FractionRing (MvPolynomial (Fin n) k)))).Separable) ∧
    {a : Fin n → k | MvPolynomial.eval a g ≠ 0 ∧
      ∀ i, Irreducible ((f i).map (MvPolynomial.eval a))} ⊆ H

theorem IsHilbertSetN.mono {n : ℕ} {H H' : Set (Fin n → k)} (h : IsHilbertSetN n H)
    (hH : H ⊆ H') : IsHilbertSetN n H' := by
  obtain ⟨m, f, g, hg, hf, hsub⟩ := h
  exact ⟨m, f, g, hg, hf, hsub.trans hH⟩

/-- The complement of a proper hypersurface is a Hilbert set (`m = 0`). -/
theorem isHilbertSetN_ne_zero {n : ℕ} {g : MvPolynomial (Fin n) k} (hg : g ≠ 0) :
    IsHilbertSetN n {a : Fin n → k | MvPolynomial.eval a g ≠ 0} :=
  ⟨0, Fin.elim0, g, hg, fun i => i.elim0, fun a ha => ha.1⟩

/-- Finite intersections of Hilbert sets contain Hilbert sets. -/
theorem IsHilbertSetN.inter {n : ℕ} {H H' : Set (Fin n → k)} (h : IsHilbertSetN n H)
    (h' : IsHilbertSetN n H') : IsHilbertSetN n (H ∩ H') := by
  classical
  obtain ⟨m, f, g, hg, hf, hsub⟩ := h
  obtain ⟨m', f', g', hg', hf', hsub'⟩ := h'
  refine ⟨m + m', Fin.append f f', g * g', mul_ne_zero hg hg', ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using hf j
    · simpa using hf' j
  · rintro a ⟨hga, ha⟩
    rw [map_mul, mul_ne_zero_iff] at hga
    refine ⟨hsub ⟨hga.1, fun i => ?_⟩, hsub' ⟨hga.2, fun i => ?_⟩⟩
    · simpa using ha (Fin.castAdd m' i)
    · simpa using ha (Fin.natAdd m i)

/-! ### One-variable multi-polynomial Hilbert sets are infinite (Fried–Jarden Lemma 12.1.2) -/

/-- For `k` Hilbertian of characteristic `0`, every one-variable Hilbert set
(`IsHilbertSet`, finitely many `f_i` and a `g`) is infinite; in fact the defining set is. -/
theorem IsHilbertSet.infinite [CharZero k] (hk : IsHilbertian k) {H : Set k}
    (h : IsHilbertSet H) : H.Infinite := by
  obtain ⟨m, f, g, hg, hf, hsub⟩ := h
  exact (exists_infinite_irreducible_multi hk f hf g hg).mono hsub

/-! ### Density -/

/-- **Fried–Jarden 12.1**: a Hilbert subset of `kⁿ` of a Hilbertian field of characteristic `0`
is Zariski dense: it meets the nonvanishing locus of every nonzero polynomial. -/
theorem IsHilbertSetN.exists_eval_ne_zero [CharZero k] (hk : IsHilbertian k) {n : ℕ}
    {H : Set (Fin n → k)} (h : IsHilbertSetN n H) {p : MvPolynomial (Fin n) k} (hp : p ≠ 0) :
    ∃ a ∈ H, MvPolynomial.eval a p ≠ 0 := by
  obtain ⟨m, f, g, hg, hf, hsub⟩ := h
  have hM : ∀ n, MultiHilbert (FracN k n) := fun n => by
    haveI : CharZero (FracN k n) :=
      charZero_of_injective_algebraMap (R := k) (algebraMap k (FracN k n)).injective
    exact fun {m} f hf g hg =>
      exists_infinite_irreducible_multi (isHilbertian_fractionRing_mvPolynomial' k hk n) f hf g hg
  obtain ⟨a, ha0, ha⟩ := exists_point k hM n m f (g * p) (mul_ne_zero hg hp)
    (fun i => ⟨(hf i).1, (hf i).2.1⟩)
  rw [map_mul, mul_ne_zero_iff] at ha0
  exact ⟨a, hsub ⟨ha0.1, ha⟩, ha0.2⟩

/-- Hilbert sets are nonempty. -/
theorem IsHilbertSetN.nonempty [CharZero k] (hk : IsHilbertian k) {n : ℕ}
    {H : Set (Fin n → k)} (h : IsHilbertSetN n H) : H.Nonempty :=
  let ⟨a, ha, _⟩ := h.exists_eval_ne_zero hk (one_ne_zero (α := MvPolynomial (Fin n) k))
  ⟨a, ha⟩

end KLOS.Descent

end
