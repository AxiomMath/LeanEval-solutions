module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.HilbInfra
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Dimension.AffineCone
public import StacksFrontier.RingTheory.GradedAlgebra.KrullDimension
public import StacksFrontier.AlgebraicGeometry.HomogeneousQuotient.Defs

set_option maxSynthPendingDepth 3

/-!
# Hilbert's dimension theorem for `Proj K[x]/P`

`dim closure {P} = deg (Hilbert polynomial of K[x]/P)`, from Stacks 00P6
(`GradedAlgebra.irrelevant_isMaximal_and_ringKrullDim_eq_natDegree_add_one`) and
`topologicalKrullDim_projectiveSpectrum_zeroLocus_add_one`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits Filter Polynomial

universe u

namespace KLOS.Chow.N1.Calc.Emb

attribute [local instance] MvPolynomial.gradedAlgebra

variable {m : ℕ}

theorem withBot_eq_of_add_one_eq (a : WithBot ℕ∞) (n : ℕ) (hT : a + 1 = ((n + 1 : ℕ) : WithBot ℕ∞)) : a = n := by
  induction a using WithBot.recBotCoe with
  | bot =>
    exfalso
    have : (⊥ : WithBot ℕ∞) = ((n + 1 : ℕ) : WithBot ℕ∞) := by simpa using hT
    exact WithBot.bot_ne_coe this
  | coe a =>
    induction a using ENat.recTopCoe with
    | top =>
      exfalso
      have h1 : ((((⊤ : ℕ∞) + 1 : ℕ∞)) : WithBot ℕ∞) = ((n + 1 : ℕ) : WithBot ℕ∞) := by
        rw [← hT]; norm_cast
      rw [top_add] at h1
      exact ENat.top_ne_coe _ (WithBot.coe_injective h1)
    | coe a =>
      have h1 : ((a + 1 : ℕ) : WithBot ℕ∞) = ((n + 1 : ℕ) : WithBot ℕ∞) := by
        rw [← hT]; norm_cast
      have h2 : a + 1 = n + 1 := by exact_mod_cast h1
      have : a = n := by omega
      subst this; rfl

/-- **Hilbert's dimension theorem** for `Proj`: for a relevant homogeneous prime `P` of `K[x]`
whose Hilbert function is eventually the polynomial `p`, `dim closure {P} = deg p`. (Hartshorne
I.7.5 / Stacks 00P6 with `dim K[x]/P = dim closure{P} + 1`.) -/
theorem topologicalKrullDim_closure_eq_natDegree {K : Type u} [Field K] (P : PS m K)
    (p : Polynomial ℚ) (hp : ∀ᶠ n : ℕ in atTop, (hilbFn P.asHomogeneousIdeal.toIdeal n : ℚ) = p.eval (n : ℚ)) :
    topologicalKrullDim (closure ({P} : Set (PS m K))) = p.natDegree := by
  set 𝔓 := P.asHomogeneousIdeal with h𝔓
  haveI : 𝔓.toIdeal.IsPrime := P.isPrime
  haveI : Nontrivial (Poly m K ⧸ 𝔓.toIdeal) := Ideal.Quotient.nontrivial_iff.2 P.isPrime.ne_top
  let 𝒜 := Stacks.RingTheory.HomogeneousQuotient.quotientGrading
    (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K) 𝔓
  have h𝒜 : ∀ n, 𝒜 n = quotPiece 𝔓.toIdeal n := by
    intro n
    ext x
    rw [Stacks.RingTheory.HomogeneousQuotient.mem_quotientGrading_iff]
    simp [quotPiece, Submodule.mem_map, Vt]
  haveI : GradedAlgebra 𝒜 := inferInstance
  have h0 : 𝒜 0 = 1 := by
    rw [h𝒜, quotPiece, Submodule.one_eq_range]
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_range, Algebra.linearMap_apply]
    constructor
    · rintro ⟨b, hb, rfl⟩
      have hb' : b = MvPolynomial.C (b.coeff 0) := by
        rw [← MvPolynomial.totalDegree_eq_zero_iff_eq_C]
        exact Nat.le_zero.mp ((MvPolynomial.mem_homogeneousSubmodule 0 b).mp hb).totalDegree_le
      refine ⟨b.coeff 0, ?_⟩
      conv_rhs => rw [hb']
      rw [← MvPolynomial.algebraMap_eq]
      exact ((Ideal.Quotient.mkₐ K _).commutes _).symm
    · rintro ⟨c, rfl⟩
      exact ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c, rfl⟩
  haveI : Module.Finite K (𝒜 1) := by rw [h𝒜]; infer_instance
  have hgen : Algebra.adjoin K (𝒜 1 : Set (Poly m K ⧸ 𝔓.toIdeal)) = ⊤ := by
    rw [h𝒜, quotPiece, Submodule.map_coe]
    rw [show ((Ideal.Quotient.mkₐ K 𝔓.toIdeal).toLinearMap : _ → _) =
      Ideal.Quotient.mkₐ K 𝔓.toIdeal from rfl, Algebra.adjoin_image,
      show Algebra.adjoin K (Vt m 1 K : Set (Poly m K)) = ⊤ from
        eq_top_iff.2 (MvPolynomial.adjoin_range_X.ge.trans (Algebra.adjoin_mono
          (Set.range_subset_iff.2 fun i ↦ MvPolynomial.isHomogeneous_X K i))),
      Algebra.map_top, AlgHom.range_eq_top]
    exact Ideal.Quotient.mkₐ_surjective K _
  have hp0 : p ≠ 0 := by
    intro h0
    obtain ⟨n, hn⟩ := hp.exists
    have := one_le_hilbFn P n
    rw [h0] at hn
    simp only [Polynomial.eval_zero] at hn
    have : (1 : ℚ) ≤ hilbFn P.asHomogeneousIdeal.toIdeal n := by exact_mod_cast this
    linarith
  obtain ⟨hm, -, -, h3, -⟩ :=
    GradedAlgebra.irrelevant_isMaximal_and_ringKrullDim_eq_natDegree_add_one 𝒜 h0 hgen p
      (hp.mono fun n hn => by rw [h𝒜]; exact_mod_cast hn.symm)
  have hdim := h3 hp0
  have hne : (ProjectiveSpectrum.zeroLocus (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K)
      (𝔓.toIdeal : Set (Poly m K))).Nonempty := ⟨P, fun x hx => hx⟩
  have hT := Stacks.ProjectiveSpace.topologicalKrullDim_projectiveSpectrum_zeroLocus_add_one
    𝔓.toIdeal 𝔓.isHomogeneous hne
  have hcl : closure ({P} : Set (PS m K)) =
      ProjectiveSpectrum.zeroLocus (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K)
        (𝔓.toIdeal : Set (Poly m K)) := by
    have := (ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure
      (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K) ({P} : Set (ProjectiveSpectrum _)))
    have h2 : ProjectiveSpectrum.vanishingIdeal
        (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K)
        ({P} : Set (ProjectiveSpectrum _)) = P.asHomogeneousIdeal :=
      ProjectiveSpectrum.vanishingIdeal_singleton P
    rw [h2] at this
    exact this.symm
  rw [hcl]
  exact withBot_eq_of_add_one_eq _ _ (hT.trans hdim)

end KLOS.Chow.N1.Calc.Emb

end
