module

public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

set_option maxSynthPendingDepth 3

/-!
# Field-theoretic helpers for `GeomAlg`

Extension of an isomorphism of algebraic subfields of an algebraically closed field to an
automorphism, and the Galois fixed-point statement.
-/

@[expose] public noncomputable section

namespace KLOS.Chow.N1.GeomAlg

theorem exists_algEquiv_extend {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (K1 K2 : IntermediateField k Ω) [Algebra.IsAlgebraic k K1] [Algebra.IsAlgebraic k K2]
    (φ : K1 ≃ₐ[k] K2) :
    ∃ σ : Ω ≃ₐ[k] Ω, ∀ x : K1, σ (x : Ω) = (φ x : Ω) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k Ω
  have h1 : IsTranscendenceBasis K1 (Subtype.val : s → Ω) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff k K1).1 hs
  have h2 : IsTranscendenceBasis K2 (Subtype.val : s → Ω) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff k K2).1 hs
  haveI := IsAlgClosed.isAlgClosure_of_transcendence_basis (R := K1) (Subtype.val : s → Ω) h1
  haveI := IsAlgClosed.isAlgClosure_of_transcendence_basis (R := K2) (Subtype.val : s → Ω) h2
  let e : Algebra.adjoin K1 (Set.range (Subtype.val : s → Ω)) ≃+*
      Algebra.adjoin K2 (Set.range (Subtype.val : s → Ω)) :=
    ((h1.1.aevalEquiv.symm).toRingEquiv.trans (MvPolynomial.mapEquiv s φ.toRingEquiv)).trans
      h2.1.aevalEquiv.toRingEquiv
  have he : ∀ x : K1, e (algebraMap K1 _ x) = algebraMap K2 _ (φ x) := by
    intro x
    have : algebraMap K1 (Algebra.adjoin K1 (Set.range (Subtype.val : s → Ω))) x =
        h1.1.aevalEquiv (MvPolynomial.C x) := by
      simp
    rw [this]
    simp only [e, RingEquiv.trans_apply, AlgEquiv.toRingEquiv_eq_coe, RingEquiv.coe_ofBijective]
    simp
    exact h2.1.aevalEquiv.commutes (φ x)
  let σr := IsAlgClosure.equivOfEquiv Ω Ω e
  have hσ : ∀ x : K1, σr (x : Ω) = (φ x : Ω) := by
    intro x
    have := IsAlgClosure.equivOfEquiv_algebraMap Ω Ω e
      (algebraMap K1 (Algebra.adjoin K1 (Set.range (Subtype.val : s → Ω))) x)
    rw [he] at this
    exact this
  refine ⟨AlgEquiv.ofRingEquiv (f := σr) fun c => ?_, hσ⟩
  have := hσ (algebraMap k K1 c)
  simpa using this

theorem exists_algEquiv_of_algHom {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (B : Type*) [Field B] [Algebra k B] [Algebra.IsAlgebraic k B] (τ τ' : B →ₐ[k] Ω) :
    ∃ σ : Ω ≃ₐ[k] Ω, ∀ b, σ (τ b) = τ' b := by
  let e1 := AlgEquiv.ofInjectiveField τ
  let e2 := AlgEquiv.ofInjectiveField τ'
  haveI : Algebra.IsAlgebraic k τ.fieldRange := e1.isAlgebraic
  haveI : Algebra.IsAlgebraic k τ'.fieldRange := e2.isAlgebraic
  obtain ⟨σ, hσ⟩ := exists_algEquiv_extend τ.fieldRange τ'.fieldRange (e1.symm.trans e2)
  refine ⟨σ, fun b => ?_⟩
  have := hσ (e1 b)
  have h3 : (e1.symm.trans e2) (e1 b) = e2 b := by
    simp
  exact this.trans (congrArg Subtype.val h3)

theorem mem_of_fixed_aux {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [CharZero k]
    [IsAlgClosure k Ω] (S : IntermediateField k Ω) (x : Ω)
    (hx : ∀ σ : Ω ≃ₐ[k] Ω, (∀ s : S, σ s = s) → σ x = x) : x ∈ S := by
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed k
  haveI : Algebra.IsAlgebraic S Ω := Algebra.IsAlgebraic.tower_top (K := k) S
  haveI : Algebra.IsSeparable S Ω := inferInstance
  haveI : Normal S Ω := inferInstance
  haveI : IsGalois S Ω := ⟨⟩
  have : x ∈ (⊥ : IntermediateField S Ω) := by
    rw [InfiniteGalois.mem_bot_iff_fixed]
    intro f
    exact hx (f.restrictScalars k) fun s => f.commutes s
  obtain ⟨s, hs⟩ := IntermediateField.mem_bot.1 this
  rw [← hs]
  exact s.2

end KLOS.Chow.N1.GeomAlg

end
