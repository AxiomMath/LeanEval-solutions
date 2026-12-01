module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import StacksFrontier.RingTheory.NoetherNormalization.Basic

set_option maxSynthPendingDepth 3

/-!
# Algebra for `exists_large_ratioTrdeg`

If a finitely generated `k`-algebra `A ⊆ K` (a domain of Krull dimension `≥ 2`) admits a ring
map from a polynomial ring whose induced map on prime spectra is injective, and the images of the
variables lie in a subfield `F`, then `trdeg_k F ≥ 2`.
-/

@[expose] public noncomputable section

open Order

universe u v

namespace KLOS.HP647.Leaf

/-- The Krull dimension of a finite-type algebra over a field is at most its transcendence degree
(Noether normalization; the proof is that of the private lemma `ringKrullDim_le_toENat_trdeg` of
`StacksDraft.AlgebraicGeometry.Morphisms.EtaleNeighbourhood.StrictHenselizationOverField`,
AxiomMath/stacks-project). -/
theorem ringKrullDim_le_toENat_trdeg (K B : Type*) [Field K] [CommRing B]
    [Nontrivial B] [Algebra K B] [Algebra.FiniteType K B] :
    ringKrullDim B ≤ (Cardinal.toENat (Algebra.trdeg K B) : WithBot ℕ∞) := by
  obtain ⟨n, f, hn, hi, hf⟩ := noether_normalization_global (k := K) (T := B)
  have h := lift_trdeg_le_of_injective f hi
  simp only [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin, Cardinal.lift_natCast,
    Cardinal.lift_id] at h
  rw [← hn]
  simpa using WithBot.coe_le_coe.mpr (Cardinal.toENat.monotone' h)

/-- **Dimension from an injective map on spectra.**  Let `A` be a `k`-algebra with an injective
`k`-algebra map `ι : A → K` into a field, `ψ : k[Y_σ] → A` (`σ` finite) with `Spec ψ` injective on
points, `F ⊆ K` an intermediate field containing the images of the variables.  If
`dim A ≥ 2` then `trdeg_k F ≥ 2`. -/
theorem two_le_trdeg_of_injective_comap {k σ : Type*} {K A : Type v} [Field k] [Field K] [Algebra k K]
    [CommRing A] [Algebra k A] [Finite σ] (ι : A →ₐ[k] K) (hι : Function.Injective ι)
    (hA : 2 ≤ ringKrullDim A) (ψ : MvPolynomial σ k →ₐ[k] A)
    (hψ : Function.Injective (PrimeSpectrum.comap (ψ : MvPolynomial σ k →+* A)))
    (F : IntermediateField k K) (hF : ∀ j, ι (ψ (MvPolynomial.X j)) ∈ F) :
    2 ≤ Algebra.trdeg k F := by
  classical
  haveI : Nontrivial A := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have := ringKrullDim_eq_bot_of_subsingleton (R := A)
    rw [this] at hA
    exact absurd hA (by simp)
  set R : Subalgebra k A := ψ.range with hR
  haveI : Algebra.FiniteType k (MvPolynomial σ k) := inferInstance
  haveI : Algebra.FiniteType k R :=
    Algebra.FiniteType.of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective
  haveI : Nontrivial R := inferInstance
  -- dim A ≤ dim R
  have hcomp : (PrimeSpectrum.comap (ψ : MvPolynomial σ k →+* A)) =
      PrimeSpectrum.comap (ψ.rangeRestrict : MvPolynomial σ k →+* R) ∘
        PrimeSpectrum.comap (R.val : R →+* A) := by
    ext1 x; rfl
  have hinj : Function.Injective (PrimeSpectrum.comap (R.val : R →+* A)) := by
    rw [hcomp] at hψ
    exact Function.Injective.of_comp hψ
  have hmono : Monotone (PrimeSpectrum.comap (R.val : R →+* A)) := fun x y hxy =>
    Ideal.comap_mono hxy
  have hdim1 : ringKrullDim A ≤ ringKrullDim R := by
    rw [ringKrullDim, ringKrullDim]
    exact Order.krullDim_le_of_strictMono _ (hmono.strictMono_of_injective hinj)
  have hdim2 := ringKrullDim_le_toENat_trdeg k R
  -- trdeg R ≤ trdeg F
  have hmem : ∀ x : R, ι (x : A) ∈ F := by
    rintro ⟨_, p, rfl⟩
    let ψF : MvPolynomial σ k →ₐ[k] F :=
      MvPolynomial.aeval (fun j => (⟨ι (ψ (MvPolynomial.X j)), hF j⟩ : F))
    have hext : (F.val : F →ₐ[k] K).comp ψF = ι.comp ψ :=
      MvPolynomial.algHom_ext (fun j => by simp [ψF])
    have := congrArg (fun φ => φ p) hext
    simp only [AlgHom.comp_apply] at this
    change ι (ψ p) ∈ F
    rw [← this]
    exact (ψF p).2
  let g : R →ₐ[k] F := ((ι.comp R.val).codRestrict F.toSubalgebra hmem)
  have hg : Function.Injective g := by
    intro x y h
    exact Subtype.ext (hι (congrArg Subtype.val h))
  have hdim3 : Algebra.trdeg k R ≤ Algebra.trdeg k F := trdeg_le_of_injective g hg
  have h4 : (2 : WithBot ℕ∞) ≤ (Cardinal.toENat (Algebra.trdeg k F) : WithBot ℕ∞) :=
    hA.trans (hdim1.trans (hdim2.trans
      (WithBot.coe_le_coe.mpr (Cardinal.toENat.monotone' hdim3))))
  have h5 : (2 : ℕ∞) ≤ Cardinal.toENat (Algebra.trdeg k F) := WithBot.coe_le_coe.mp (by simpa using h4)
  have h6 : ((2 : ℕ) : Cardinal) ≤ Algebra.trdeg k F := by
    exact Cardinal.natCast_le_toENat.mp h5
  exact_mod_cast h6

end KLOS.HP647.Leaf

end
