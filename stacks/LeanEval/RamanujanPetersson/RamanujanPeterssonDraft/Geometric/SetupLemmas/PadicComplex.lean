module

public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Padics.PadicNumbers

set_option maxSynthPendingDepth 3

@[expose] public section

open Cardinal

universe u v

/-- An embedding into `ℂ` of a countable field `K` extends along any field extension `L / K`
of cardinality at most `𝔠`. -/
theorem RingHom.exists_comp_algebraMap_eq_of_countable {K : Type u} {L : Type v} [Field K]
    [Field L] [Algebra K L] [Countable K] (hL : #L ≤ 𝔠) (ι' : K →+* ℂ) :
    ∃ ι : L →+* ℂ, ι.comp (algebraMap K L) = ι' := by
  let _ : Algebra K ℂ := ι'.toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K L
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis K ℂ
  have hK : #K ≤ ℵ₀ := Cardinal.mk_le_aleph0
  have htc : #t = 𝔠 := by
    have := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt _ ht hK
      (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)
    simpa [Cardinal.mk_complex] using this.symm
  have hst : Cardinal.lift.{0} #s ≤ Cardinal.lift.{v} #t := by
    rw [htc, Cardinal.lift_continuum]
    calc Cardinal.lift.{0} #s ≤ Cardinal.lift.{0} #L := Cardinal.lift_le.2 (Cardinal.mk_set_le s)
      _ ≤ Cardinal.lift.{0} 𝔠 := Cardinal.lift_le.2 hL
      _ = 𝔠 := Cardinal.lift_continuum
  obtain ⟨f⟩ := Cardinal.lift_mk_le'.1 hst
  let S := Algebra.adjoin K (Set.range ((↑) : s → L))
  let φ : S →ₐ[K] ℂ :=
    (MvPolynomial.aeval (fun i => ((f i : t) : ℂ))).comp hs.1.aevalEquiv.symm.toAlgHom
  have hφ : Function.Injective φ := by
    have hti : Function.Injective (MvPolynomial.aeval (fun i => ((f i : t) : ℂ)) :
        MvPolynomial s K →ₐ[K] ℂ) := AlgebraicIndependent.comp ht.1 f f.injective
    exact hti.comp hs.1.aevalEquiv.symm.injective
  let _ : Algebra S ℂ := φ.toRingHom.toAlgebra
  have : Module.IsTorsionFree S ℂ :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hφ
  have : Algebra.IsAlgebraic S L := hs.isAlgebraic
  let g : L →ₐ[S] ℂ := IsAlgClosed.lift
  refine ⟨g.toRingHom, RingHom.ext fun k => ?_⟩
  have h1 : algebraMap K L k = algebraMap S L (algebraMap K S k) := rfl
  have h2 : g (algebraMap S L (algebraMap K S k)) = φ (algebraMap K S k) := g.commutes _
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, h1, h2, AlgHom.commutes]
  rfl

/-- The field `ℚ_[p]` of `p`-adic numbers has cardinality at most `𝔠`. -/
theorem Padic.cardinalMk_le_continuum (p : ℕ) [Fact p.Prime] : #ℚ_[p] ≤ 𝔠 := by
  calc #ℚ_[p] = #(CauSeq.Completion.Cauchy (padicNorm p)) := rfl
    _ ≤ #(CauSeq ℚ (padicNorm p)) := Cardinal.mk_quotient_le
    _ ≤ #(ℕ → ℚ) := Cardinal.mk_subtype_le _
    _ = 𝔠 := by simp [Cardinal.aleph0_power_aleph0]

