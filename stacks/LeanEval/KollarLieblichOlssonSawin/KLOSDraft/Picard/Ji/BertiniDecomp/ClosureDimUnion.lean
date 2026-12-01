module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.LineFubiniDefs
public import Mathlib.RingTheory.Spectrum.Prime.RingHom

set_option maxSynthPendingDepth 3

/-!
# `closureDim` of a finite union

`closureDim (S ∪ S') ≤ max (closureDim S) (closureDim S')`, from the corresponding statement for
the Krull dimension of `R ⧸ (I ⊓ J)`.
-/

@[expose] public noncomputable section

open KLOS.Bertini

namespace KLOS.Ji

/-- The Krull dimension of `R ⧸ (I ⊓ J)` is the maximum of those of `R ⧸ I` and `R ⧸ J`
(a chain of primes containing `I ⊓ J` starts at a prime containing `I` or `J`). -/
theorem ringKrullDim_quotient_inf_le {R : Type*} [CommRing R] (I J : Ideal R) :
    ringKrullDim (R ⧸ (I ⊓ J)) ≤ max (ringKrullDim (R ⧸ I)) (ringKrullDim (R ⧸ J)) := by
  have key : ∀ I : Ideal R, ringKrullDim (R ⧸ I) = Order.krullDim (PrimeSpectrum.zeroLocus (R := R) I) :=
    fun I => (Order.krullDim_eq_of_orderIso I.primeSpectrumQuotientOrderIsoZeroLocus)
  rw [key (I ⊓ J), key I, key J]
  refine iSup_le fun p => ?_
  have hmem : ∀ i, (p i).1 ∈ PrimeSpectrum.zeroLocus (R := R) (I ⊓ J) := fun i => (p i).2
  have hup : ∀ i, p.head.1 ≤ (p i).1 := fun i => by
    have : p.head ≤ p i := p.monotone (Fin.zero_le i)
    exact this
  have hh : (I ⊓ J) ≤ p.head.1.asIdeal := hmem 0
  rcases (p.head.1.isPrime.inf_le).1 hh with h | h
  · refine le_max_of_le_left ?_
    have hI : ∀ i, (p i).1 ∈ PrimeSpectrum.zeroLocus (R := R) I := fun i =>
      h.trans (hup i)
    refine le_iSup_of_le
      ({ length := p.length, toFun := fun i => ⟨(p i).1, hI i⟩, step := p.step } : LTSeries _) le_rfl
  · refine le_max_of_le_right ?_
    have hJ : ∀ i, (p i).1 ∈ PrimeSpectrum.zeroLocus (R := R) J := fun i =>
      h.trans (hup i)
    refine le_iSup_of_le
      ({ length := p.length, toFun := fun i => ⟨(p i).1, hJ i⟩, step := p.step } : LTSeries _) le_rfl

section

variable {k : Type*} [Field k] {T : Type*} [AddCommGroup T] [Module k T] [FiniteDimensional k T]

/-- `closureDim` of a union is at most the maximum. -/
theorem closureDim_union_le (S S' : Set T) :
    closureDim (k := k) (S ∪ S') ≤ max (closureDim (k := k) S) (closureDim (k := k) S') := by
  unfold closureDim
  have : MvPolynomial.vanishingIdeal k (coords (k := k) '' (S ∪ S')) =
      MvPolynomial.vanishingIdeal k (coords (k := k) '' S) ⊓
        MvPolynomial.vanishingIdeal k (coords (k := k) '' S') := by
    ext p
    simp only [MvPolynomial.mem_vanishingIdeal_iff, Set.image_union, Set.mem_union, Ideal.mem_inf]
    constructor
    · exact fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩
    · rintro ⟨h1, h2⟩ x (hx | hx)
      exacts [h1 x hx, h2 x hx]
  rw [this]
  exact ringKrullDim_quotient_inf_le _ _

/-- If each of finitely many sets `B j` satisfies `closureDim (B j) + 2 ≤ N`, so does their union. -/
theorem closureDim_iUnion_fin_add_two_le {n : ℕ} (B : Fin n → Set T) (N : WithBot ℕ∞)
    (h : ∀ j, closureDim (k := k) (B j) + 2 ≤ N) :
    closureDim (k := k) {c | ∃ j, c ∈ B j} + 2 ≤ N := by
  induction n with
  | zero =>
    have : {c | ∃ j, c ∈ B j} = (∅ : Set T) := by ext c; simp
    rw [this]
    unfold closureDim
    rw [Set.image_empty, MvPolynomial.vanishingIdeal_empty]
    have : Subsingleton (MvPolynomial (Fin (Module.finrank k T)) k ⧸ (⊤ : Ideal _)) :=
      Ideal.Quotient.subsingleton_iff.2 rfl
    rw [ringKrullDim_eq_bot_of_subsingleton, WithBot.bot_add]; exact bot_le
  | succ n ih =>
    have e : {c | ∃ j, c ∈ B j} = {c | ∃ j : Fin n, c ∈ B j.succ} ∪ B 0 := by
      ext c
      simp only [Set.mem_setOf_eq, Set.mem_union]
      constructor
      · rintro ⟨j, hj⟩
        refine Fin.cases (fun hj => Or.inr hj) (fun j hj => Or.inl ⟨j, hj⟩) j hj
      · rintro (⟨j, hj⟩ | hj)
        exacts [⟨j.succ, hj⟩, ⟨0, hj⟩]
    rw [e]
    refine (add_le_add_left (closureDim_union_le _ _) 2 |>.trans ?_)
    rcases max_cases (closureDim (k := k) {c | ∃ j : Fin n, c ∈ B j.succ}) (closureDim (k := k) (B 0)) with
      ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]; exact ih (fun j => B j.succ) (fun j => h j.succ)
    · rw [h1]; exact h 0

end

end KLOS.Ji

end
