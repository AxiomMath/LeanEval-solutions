module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.S2.DepthGenDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.S2.DepthGenFAux

set_option maxSynthPendingDepth 3

/-!
# Leaf F: generic freeness over a Noether normalisation gives `dim (B/ζ)_Q ≤ depth B_Q` on a dense open of `V(ζ)`
-/

@[expose] public noncomputable section

namespace KLOS.Bertini.SmoothCI.S2

/-- **Leaf F** (flat over a Noether normalisation): on a dense open of `V(ζ)` the dimension of the
local ring of `V(ζ)` is at most the depth of `B`.
Proof: Noether normalisation `E = k[z₁..z_s] ↪ A = B/ζ` finite, lift `z` to `B`; `E → B` is injective on
`A`, generic freeness of the finite type `E`-algebra `B`: `B_{g'}` free over `E_{g'}` (`0 ≠ g' ∈ E`,
so `g' ∉ ζ`); for `Q ⊇ ζ` with `g' ∉ Q`: `B_Q` is flat over `E_𝔮`, `𝔮 = Q ∩ E`, a flat *local* map, so
`depth B_Q ≥ depth E_𝔮 = ht 𝔮` (a regular sequence in `E_𝔮` stays regular on `B_Q`; polynomial ring
localisations are Cohen–Macaulay); and `dim A_Q ≤ ht 𝔮` by incomparability for the integral
extension `E ⊆ A`. -/
theorem exists_dim_le_depth_generization {k B : Type*} [Field k] [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] (ζ : Ideal B) [ζ.IsPrime] :
    ∃ g : B, g ∉ ζ ∧ ∀ (Q : Ideal B) [Q.IsPrime] (hζ : ζ ≤ Q), g ∉ Q →
      ringKrullDim (locQuot ζ Q hζ) ≤ depthAt B Q := by
  classical
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  haveI : Nontrivial (B ⧸ ζ) := Ideal.Quotient.nontrivial_iff.2 (Ideal.IsPrime.ne_top inferInstance)
  haveI : Algebra.FiniteType k (B ⧸ ζ) := Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ k ζ) Ideal.Quotient.mk_surjective
  obtain ⟨s, g, ginj, gint⟩ := exists_integral_inj_algHom_of_fg k (B ⧸ ζ)
  choose lift hlift using fun i => Ideal.Quotient.mk_surjective (g (MvPolynomial.X i))
  let φ : MvPolynomial (Fin s) k →ₐ[k] B := MvPolynomial.aeval lift
  have hφ : (Ideal.Quotient.mkₐ k ζ).comp φ = g :=
    MvPolynomial.algHom_ext (fun i => by simp [φ, hlift])
  letI : Algebra (MvPolynomial (Fin s) k) B := φ.toRingHom.toAlgebra
  haveI : IsScalarTower k (MvPolynomial (Fin s) k) B :=
    IsScalarTower.of_algebraMap_eq (fun x => (φ.commutes x).symm)
  haveI : Algebra.FiniteType (MvPolynomial (Fin s) k) B :=
    Algebra.FiniteType.of_restrictScalars_finiteType k _ B
  have hmk : ∀ x : MvPolynomial (Fin s) k, Ideal.Quotient.mk ζ (algebraMap _ B x) = g x := by
    intro x
    exact congrArg (fun h : MvPolynomial (Fin s) k →ₐ[k] B ⧸ ζ => h x) hφ
  haveI : Algebra.IsIntegral (MvPolynomial (Fin s) k) (B ⧸ ζ) := by
    have : algebraMap (MvPolynomial (Fin s) k) (B ⧸ ζ) = g.toRingHom := by
      exact RingHom.ext fun x => hmk x
    have hr : (algebraMap (MvPolynomial (Fin s) k) (B ⧸ ζ)).IsIntegral := by
      rw [this]
      exact gint
    exact ⟨hr⟩
  obtain ⟨f, hf0, hfree⟩ := Module.exists_ne_zero_free_localizedModule_away
    (R := MvPolynomial (Fin s) k) (S := B) (M := B)
  refine ⟨algebraMap _ B f, fun h => hf0 (ginj ?_), fun Q _ hζ hg => ?_⟩
  · rw [← hmk, Ideal.Quotient.eq_zero_iff_mem.2 h, map_zero]
  · haveI : Module.Flat (MvPolynomial (Fin s) k) (Localization.AtPrime Q) :=
      DepthGenF.flat_atPrime_of_free' f (fun Rf _ _ _ Mf _ _ _ _ g _ => hfree Rf Mf g)
        ⟨Q, inferInstance⟩ hg
    exact DepthGenF.ringKrullDim_locQuot_le_depthAt ζ Q hζ
      (fun q _ => DepthGenF.height_le_depth_localization_mvPolynomial (ι := Fin s) (k := k) q)


end KLOS.Bertini.SmoothCI.S2

end
